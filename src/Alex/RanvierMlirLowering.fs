module Fidelity.PHG.Mlir.RanvierMlirLowering

open Fidelity.PHG.Mlir.MlirByteWriter

/// Emit the full, Rocq-verified Ranvier reactive computation engine (`RanvierReactivePlan.v`)
/// in 100% portable MLIR 22.1.8 (`memref` + `scf` + `arith` + `func`; 0 `llvm.*` ops, 0 heap allocs, 0 `@memcpy`).
///
/// Engineered directly for zero-LLVM-optimization codegen (`LLVMCodeGenLevelNone = 0`, zero `opt` passes):
/// - Bit-packed `i32` node state (`@__rv_state`): Kind(0..1) | Fresh(2..3) | Unann(4) | Disp(5) | Queued(6) | InCl(7) | Init(8) | SubKind(9..11) | Status(12..13)
/// - Eliminated `@__rv_untracked` global by saving/zeroing `@__rv_current` during untracked regions
/// - 1D flat-indexed SoA edge tables (`@__rv_obs` stride 64, `@__rv_src`/`@__rv_src_ver` stride 32) -- single address computation per access
/// - Iterative single-observer spine walk (`@__rv_mark_check_spine`, Theorem B3) -- zero recursion on chains
/// - Split tiny plain-node fast paths (`@__rv_update_memo`, `@__rv_exec_effect`) from cold extended helpers (`@__rv_update_memo_ext`, `@__rv_exec_effect_on`, `@__rv_check_sources_multi`)
/// - Direct key-cutoff early return for `Memo.createOn`, single-observer & single-effect inline flush fast paths, and `cnt == 0/1` edge fast paths
/// - O(1) open-addressed power-of-2 `MemoTable` (`key & 63`) with bounded Dormant Ring (`maxDormant = 48`) + probe-0 Resident/Evicted fast paths
let emitRanvierPortableMlirEngine (w: MlirByteWriter) (hasExtended: bool) : unit =
    let emit (s: string) = w.WriteAscii(s)
    // --- 1. Packed SoA Node Table & Free-List ---
    // @__rv_state bit layout (i32):
    //   bits  0..1  (mask 3):     Kind      (0=Signal, 1=Memo, 2=Effect)
    //   bits  2..3  (mask 12):    Freshness (0=Clean, 4=Check, 8=Dirty)
    //   bit   4     (16):         Unannounced
    //   bit   5     (32):         Disposed
    //   bit   6     (64):         Queued
    //   bit   7     (128):        InCleanup
    //   bit   8     (256):        Initialized
    //   bits  9..11 (mask 3584):  SubKind   (0=Plain, 512=Async, 1024=Boundary, 1536=MemoOn, 2048=EffectOn, 2560=MemoTable)
    //   bits 12..13 (mask 12288): Status    (0=Ready, 4096=Pending, 8192=Failed)
    emit "  memref.global \"private\" @__rv_top : memref<1xi64> = dense<1>\n"
    emit "  memref.global \"private\" @__rv_node_free : memref<1024xi64> = dense<0>\n"
    emit "  memref.global \"private\" @__rv_node_free_top : memref<1xi64> = dense<0>\n"
    emit "  memref.global \"private\" @__rv_state : memref<1024xi32> = dense<0>\n"
    emit "  memref.global \"private\" @__rv_val : memref<1024xi64> = dense<0>\n"
    emit "  memref.global \"private\" @__rv_fn : memref<1024xi64> = dense<0>\n"
    emit "  memref.global \"private\" @__rv_ver : memref<1024xi64> = dense<1>\n"
    emit "  memref.global \"private\" @__rv_stamp : memref<1024xi64> = dense<0>\n"
    emit "  memref.global \"private\" @__rv_scope : memref<1024xi64> = dense<0>\n"
    // --- 2. Bidirectional 1D Flat EdgeWorld (ObserverSet stride 64, SourceList stride 32) ---
    emit "  memref.global \"private\" @__rv_obs : memref<65536xi64> = dense<0>\n"
    emit "  memref.global \"private\" @__rv_obs_cnt : memref<1024xi64> = dense<0>\n"
    emit "  memref.global \"private\" @__rv_src : memref<32768xi64> = dense<0>\n"
    emit "  memref.global \"private\" @__rv_src_ver : memref<32768xi64> = dense<0>\n"
    emit "  memref.global \"private\" @__rv_src_cnt : memref<1024xi64> = dense<0>\n"
    emit "  memref.global \"private\" @__rv_src_cur : memref<1024xi64> = dense<0>\n"
    // --- 3. Ownership Tree & LIFO Teardown ---
    emit "  memref.global \"private\" @__rv_owner_top : memref<1xi64> = dense<1>\n"
    emit "  memref.global \"private\" @__rv_owner_free : memref<256xi64> = dense<0>\n"
    emit "  memref.global \"private\" @__rv_owner_free_top : memref<1xi64> = dense<0>\n"
    emit "  memref.global \"private\" @__rv_owner_hmark : memref<256xi64> = dense<0>\n"
    emit "  memref.global \"private\" @__rv_live_roots : memref<1xi64> = dense<0>\n"
    emit "  memref.global \"private\" @__rv_base_hmark : memref<1xi64> = dense<0>\n"
    emit "  memref.global \"private\" @__rv_base_heap_mark : memref<1xi64> = dense<0>\n"
    emit "  memref.global \"private\" @__rv_owner_children : memref<256x32xi64> = dense<0>\n"
    emit "  memref.global \"private\" @__rv_owner_child_acq : memref<256x32xi64> = dense<0>\n"
    emit "  memref.global \"private\" @__rv_owner_child_cnt : memref<256xi64> = dense<0>\n"
    emit "  memref.global \"private\" @__rv_owner_cleanups : memref<256x32xi64> = dense<0>\n"
    emit "  memref.global \"private\" @__rv_owner_cleanup_acq : memref<256x32xi64> = dense<0>\n"
    emit "  memref.global \"private\" @__rv_owner_cleanup_cnt : memref<256xi64> = dense<0>\n"
    emit "  memref.global \"private\" @__rv_owner_acq_seq : memref<256xi64> = dense<0>\n"
    // --- 4. Global Scheduler & Saturated-Write Epoch State ---
    emit "  memref.global \"private\" @__rv_epoch : memref<1xi64> = dense<1>\n"
    emit "  memref.global \"private\" @__rv_current : memref<1xi64> = dense<0>\n"
    emit "  memref.global \"private\" @__rv_cur_owner : memref<1xi64> = dense<0>\n"
    emit "  memref.global \"private\" @__rv_batch_depth : memref<1xi64> = dense<0>\n"
    emit "  memref.global \"private\" @__rv_flushing : memref<1xi8> = dense<0>\n"
    emit "  memref.global \"private\" @__rv_queue : memref<1024xi64> = dense<0>\n"
    emit "  memref.global \"private\" @__rv_q_head : memref<1xi64> = dense<0>\n"
    emit "  memref.global \"private\" @__rv_q_tail : memref<1xi64> = dense<0>\n"

    // --- 5. Extended SoA Globals (AsyncSource, Boundary, MemoOn/EffectOn, 1D Flat MemoTable + Dormant Ring) ---
    if hasExtended then
        emit "  memref.global \"private\" @__rv_err : memref<1024xi64> = dense<0>\n"
        emit "  memref.global \"private\" @__rv_fn2 : memref<1024xi64> = dense<0>\n"
        emit "  memref.global \"private\" @__rv_fn3 : memref<1024xi64> = dense<0>\n"
        emit "  memref.global \"private\" @__rv_has_key : memref<1024xi8> = dense<0>\n"
        emit "  memref.global \"private\" @__rv_last_key : memref<1024xi64> = dense<0>\n"
        emit "  memref.global \"private\" @__rv_p2_val : memref<1024xi64> = dense<0>\n"
        emit "  memref.global \"private\" @__rv_cur_status : memref<1xi32> = dense<0>\n"
        emit "  memref.global \"private\" @__rv_cur_err : memref<1xi64> = dense<0>\n"
        // MemoTable SoA (32 tables x 64 open-addressed slots = 2048 flat slots + O(1) intrusive LRU)
        emit "  memref.global \"private\" @__rv_mt_top : memref<1xi64> = dense<1>\n"
        emit "  memref.global \"private\" @__rv_mt_cap : memref<32xi64> = dense<0>\n"
        emit "  memref.global \"private\" @__rv_mt_fn : memref<32xi64> = dense<0>\n"
        emit "  memref.global \"private\" @__rv_mt_disposed : memref<32xi8> = dense<0>\n"
        emit "  memref.global \"private\" @__rv_mt_slot_used : memref<2048xi8> = dense<0>\n"
        emit "  memref.global \"private\" @__rv_mt_slot_key : memref<2048xi64> = dense<0>\n"
        emit "  memref.global \"private\" @__rv_mt_slot_node : memref<2048xi64> = dense<0>\n"
        emit "  memref.global \"private\" @__rv_mt_prev : memref<2048xi64> = dense<-1>\n"
        emit "  memref.global \"private\" @__rv_mt_next : memref<2048xi64> = dense<-1>\n"
        emit "  memref.global \"private\" @__rv_mt_head : memref<32xi64> = dense<-1>\n"
        emit "  memref.global \"private\" @__rv_mt_tail : memref<32xi64> = dense<-1>\n"
        emit "  memref.global \"private\" @__rv_mt_slot_cnt : memref<32xi64> = dense<0>\n"
        emit "  memref.global \"private\" @__rv_mt_res_cnt : memref<32xi64> = dense<0>\n"

    if hasExtended then
        // @__rv_absorb_status(%nid: i64) -- Left-to-right monadic status_join (B19) into pre-shifted @__rv_cur_status
        emit """  func.func private @__rv_absorb_status(%nid: i64) {
    %c0 = arith.constant 0 : index
    %z32 = arith.constant 0 : i32
    %stMask = arith.constant 12288 : i32
    %csRef = memref.get_global @__rv_cur_status : memref<1xi32>
    %cs = memref.load %csRef[%c0] : memref<1xi32>
    %wasReady = arith.cmpi eq, %cs, %z32 : i32
    scf.if %wasReady {
      %idx = arith.index_cast %nid : i64 to index
      %stArr = memref.get_global @__rv_state : memref<1024xi32>
      %ns = memref.load %stArr[%idx] : memref<1024xi32>
      %sBits = arith.andi %ns, %stMask : i32
      memref.store %sBits, %csRef[%c0] : memref<1xi32>
      %errArr = memref.get_global @__rv_err : memref<1024xi64>
      %e = memref.load %errArr[%idx] : memref<1024xi64>
      %ceRef = memref.get_global @__rv_cur_err : memref<1xi64>
      memref.store %e, %ceRef[%c0] : memref<1xi64>
    }
    func.return
  }
"""

    // @__rv_alloc_owner() -> i64
    emit """  func.func private @__rv_alloc_owner() -> i64 {
    %c0 = arith.constant 0 : index
    %z64 = arith.constant 0 : i64
    %c1 = arith.constant 1 : i64
    %neg1 = arith.constant -1 : i64
    %c256 = arith.constant 256 : i64
    %ftRef = memref.get_global @__rv_owner_free_top : memref<1xi64>
    %ft = memref.atomic_rmw addi %z64, %ftRef[%c0] : (i64, memref<1xi64>) -> i64
    %hasFree = arith.cmpi sgt, %ft, %z64 : i64
    %oid = scf.if %hasFree -> (i64) {
      %prevFt = memref.atomic_rmw addi %neg1, %ftRef[%c0] : (i64, memref<1xi64>) -> i64
      %ft1 = arith.subi %prevFt, %c1 : i64
      %fIdx = arith.index_cast %ft1 : i64 to index
      %fArr = memref.get_global @__rv_owner_free : memref<256xi64>
      %recycled = memref.load %fArr[%fIdx] : memref<256xi64>
      scf.yield %recycled : i64
    } else {
      %topRef = memref.get_global @__rv_owner_top : memref<1xi64>
      %id = memref.atomic_rmw addi %c1, %topRef[%c0] : (i64, memref<1xi64>) -> i64
      %inBnd = arith.cmpi slt, %id, %c256 : i64
      cf.assert %inBnd, "Ranvier owner table exhausted (256 slots)"
      scf.yield %id : i64
    }
    %oIdx = arith.index_cast %oid : i64 to index
    %cc = memref.get_global @__rv_owner_child_cnt : memref<256xi64>
    memref.store %z64, %cc[%oIdx] : memref<256xi64>
    %kc = memref.get_global @__rv_owner_cleanup_cnt : memref<256xi64>
    memref.store %z64, %kc[%oIdx] : memref<256xi64>
    %seq = memref.get_global @__rv_owner_acq_seq : memref<256xi64>
    memref.store %z64, %seq[%oIdx] : memref<256xi64>
    %hm = memref.get_global @__rv_owner_hmark : memref<256xi64>
    memref.store %z64, %hm[%oIdx] : memref<256xi64>
    func.return %oid : i64
  }
"""

    // @__rv_ensure_cur_owner() -> i64 -- Materializes lazy owner scope (`cur_owner = -nid`) only on demand
    emit """  func.func private @__rv_ensure_cur_owner() -> i64 {
    %c0 = arith.constant 0 : index
    %z64 = arith.constant 0 : i64
    %coRef = memref.get_global @__rv_cur_owner : memref<1xi64>
    %co = memref.load %coRef[%c0] : memref<1xi64>
    %isLazy = arith.cmpi slt, %co, %z64 : i64
    %oid = scf.if %isLazy -> (i64) {
      %nid = arith.subi %z64, %co : i64
      %nIdx = arith.index_cast %nid : i64 to index
      %newOid = func.call @__rv_alloc_owner() : () -> i64
      %scopes = memref.get_global @__rv_scope : memref<1024xi64>
      memref.store %newOid, %scopes[%nIdx] : memref<1024xi64>
      memref.store %newOid, %coRef[%c0] : memref<1xi64>
      scf.yield %newOid : i64
    } else {
      scf.yield %co : i64
    }
    func.return %oid : i64
  }
"""

    // @__rv_free_owner(%oid: i64)
    emit """  func.func private @__rv_free_owner(%oid: i64) {
    %c0 = arith.constant 0 : index
    %z64 = arith.constant 0 : i64
    %c1 = arith.constant 1 : i64
    %c255 = arith.constant 255 : i64
    %valid = arith.cmpi sgt, %oid, %z64 : i64
    scf.if %valid {
      %ftRef = memref.get_global @__rv_owner_free_top : memref<1xi64>
      %ft = memref.atomic_rmw addi %z64, %ftRef[%c0] : (i64, memref<1xi64>) -> i64
      %hasRoom = arith.cmpi slt, %ft, %c255 : i64
      scf.if %hasRoom {
        %slot = memref.atomic_rmw addi %c1, %ftRef[%c0] : (i64, memref<1xi64>) -> i64
        %okSlot = arith.cmpi slt, %slot, %c255 : i64
        scf.if %okSlot {
          %fIdx = arith.index_cast %slot : i64 to index
          %fArr = memref.get_global @__rv_owner_free : memref<256xi64>
          memref.store %oid, %fArr[%fIdx] : memref<256xi64>
        }
      }
    }
    func.return
  }
"""

    // @__rv_owner_add_child(%oid: i64, %nid: i64)
    emit """  func.func private @__rv_owner_add_child(%oid: i64, %nid: i64) {
    %z64 = arith.constant 0 : i64
    %c1 = arith.constant 1 : i64
    %c32 = arith.constant 32 : i64
    %hasOwner = arith.cmpi sgt, %oid, %z64 : i64
    scf.if %hasOwner {
      %oIdx = arith.index_cast %oid : i64 to index
      %ccRef = memref.get_global @__rv_owner_child_cnt : memref<256xi64>
      %cnt = memref.load %ccRef[%oIdx] : memref<256xi64>
      %hasRoom = arith.cmpi slt, %cnt, %c32 : i64
      scf.if %hasRoom {
        %seqRef = memref.get_global @__rv_owner_acq_seq : memref<256xi64>
        %s0 = memref.load %seqRef[%oIdx] : memref<256xi64>
        %s1 = arith.addi %s0, %c1 : i64
        memref.store %s1, %seqRef[%oIdx] : memref<256xi64>
        %cIdx = arith.index_cast %cnt : i64 to index
        %ch = memref.get_global @__rv_owner_children : memref<256x32xi64>
        %ac = memref.get_global @__rv_owner_child_acq : memref<256x32xi64>
        memref.store %nid, %ch[%oIdx, %cIdx] : memref<256x32xi64>
        memref.store %s1, %ac[%oIdx, %cIdx] : memref<256x32xi64>
        %cnt1 = arith.addi %cnt, %c1 : i64
        memref.store %cnt1, %ccRef[%oIdx] : memref<256xi64>
      }
    }
    func.return
  }
"""

    // @__on_cleanup(%fid: i64) -> i32
    emit """  func.func private @__on_cleanup(%fid: i64) -> i32 {
    %z64 = arith.constant 0 : i64
    %c1 = arith.constant 1 : i64
    %c32 = arith.constant 32 : i64
    %oid = func.call @__rv_ensure_cur_owner() : () -> i64
    %hasOwner = arith.cmpi sgt, %oid, %z64 : i64
    scf.if %hasOwner {
      %oIdx = arith.index_cast %oid : i64 to index
      %kcRef = memref.get_global @__rv_owner_cleanup_cnt : memref<256xi64>
      %cnt = memref.load %kcRef[%oIdx] : memref<256xi64>
      %hasRoom = arith.cmpi slt, %cnt, %c32 : i64
      scf.if %hasRoom {
        %seqRef = memref.get_global @__rv_owner_acq_seq : memref<256xi64>
        %s0 = memref.load %seqRef[%oIdx] : memref<256xi64>
        %s1 = arith.addi %s0, %c1 : i64
        memref.store %s1, %seqRef[%oIdx] : memref<256xi64>
        %kIdx = arith.index_cast %cnt : i64 to index
        %cl = memref.get_global @__rv_owner_cleanups : memref<256x32xi64>
        %ac = memref.get_global @__rv_owner_cleanup_acq : memref<256x32xi64>
        memref.store %fid, %cl[%oIdx, %kIdx] : memref<256x32xi64>
        memref.store %s1, %ac[%oIdx, %kIdx] : memref<256x32xi64>
        %cnt1 = arith.addi %cnt, %c1 : i64
        memref.store %cnt1, %kcRef[%oIdx] : memref<256xi64>
      }
    }
    %z32 = arith.constant 0 : i32
    func.return %z32 : i32
  }
"""

    // @__rv_alloc_node(%initState: i32, %initVal: i64, %fnId: i64) -> i64
    emit """  func.func private @__rv_alloc_node(%initState: i32, %initVal: i64, %fnId: i64) -> i64 {
    %c0 = arith.constant 0 : index
    %z8 = arith.constant 0 : i8
    %z64 = arith.constant 0 : i64
    %c1 = arith.constant 1 : i64
    %neg1 = arith.constant -1 : i64
    %c1020 = arith.constant 1020 : i64
    %c1024 = arith.constant 1024 : i64
    %topRef = memref.get_global @__rv_top : memref<1xi64>
    %ftRef = memref.get_global @__rv_node_free_top : memref<1xi64>
    %ft = memref.atomic_rmw addi %z64, %ftRef[%c0] : (i64, memref<1xi64>) -> i64
    %hasFree = arith.cmpi sgt, %ft, %z64 : i64
    %curTop = memref.atomic_rmw addi %z64, %topRef[%c0] : (i64, memref<1xi64>) -> i64
    %atLimit = arith.cmpi sge, %curTop, %c1020 : i64
    %doRecycle = arith.andi %atLimit, %hasFree : i1
    %nid = scf.if %doRecycle -> (i64) {
      %prevFt = memref.atomic_rmw addi %neg1, %ftRef[%c0] : (i64, memref<1xi64>) -> i64
      %ft1 = arith.subi %prevFt, %c1 : i64
      %fIdx = arith.index_cast %ft1 : i64 to index
      %fArr = memref.get_global @__rv_node_free : memref<1024xi64>
      %rec = memref.load %fArr[%fIdx] : memref<1024xi64>
      scf.yield %rec : i64
    } else {
      %allocId = memref.atomic_rmw addi %c1, %topRef[%c0] : (i64, memref<1xi64>) -> i64
      %inBnd = arith.cmpi slt, %allocId, %c1024 : i64
      cf.assert %inBnd, "Ranvier node table exhausted (1024 slots)"
      scf.yield %allocId : i64
    }
    %idx = arith.index_cast %nid : i64 to index
    %stArr = memref.get_global @__rv_state : memref<1024xi32>
    memref.store %initState, %stArr[%idx] : memref<1024xi32>
    %vals = memref.get_global @__rv_val : memref<1024xi64>
    memref.store %initVal, %vals[%idx] : memref<1024xi64>
    %fns = memref.get_global @__rv_fn : memref<1024xi64>
    memref.store %fnId, %fns[%idx] : memref<1024xi64>
    %vers = memref.get_global @__rv_ver : memref<1024xi64>
    memref.store %c1, %vers[%idx] : memref<1024xi64>
    %stamps = memref.get_global @__rv_stamp : memref<1024xi64>
    memref.store %z64, %stamps[%idx] : memref<1024xi64>
    %scopes = memref.get_global @__rv_scope : memref<1024xi64>
    memref.store %z64, %scopes[%idx] : memref<1024xi64>
    %oc = memref.get_global @__rv_obs_cnt : memref<1024xi64>
    memref.store %z64, %oc[%idx] : memref<1024xi64>
    %sc = memref.get_global @__rv_src_cnt : memref<1024xi64>
    memref.store %z64, %sc[%idx] : memref<1024xi64>
    %sr = memref.get_global @__rv_src_cur : memref<1024xi64>
    memref.store %z64, %sr[%idx] : memref<1024xi64>
"""
    if hasExtended then
        emit """    %erArr = memref.get_global @__rv_err : memref<1024xi64>
    memref.store %z64, %erArr[%idx] : memref<1024xi64>
    %hkArr = memref.get_global @__rv_has_key : memref<1024xi8>
    memref.store %z8, %hkArr[%idx] : memref<1024xi8>
"""
    emit """    func.return %nid : i64
  }
"""

    // @__rv_obs_add(%src: i64, %obs: i64) -- O(1) cnt==0/1 fast paths (0 loops on W4!) + flat stride-64 array
    emit """  func.func private @__rv_obs_add(%src: i64, %obs: i64) {
    %c0 = arith.constant 0 : index
    %c1i = arith.constant 1 : index
    %c1 = arith.constant 1 : i64
    %c2 = arith.constant 2 : i64
    %c6 = arith.constant 6 : i64
    %z64 = arith.constant 0 : i64
    %c64 = arith.constant 64 : i64
    %sIdx = arith.index_cast %src : i64 to index
    %ocRef = memref.get_global @__rv_obs_cnt : memref<1024xi64>
    %cnt = memref.load %ocRef[%sIdx] : memref<1024xi64>
    %base = arith.shli %src, %c6 : i64
    %obsArr = memref.get_global @__rv_obs : memref<65536xi64>
    %isZero = arith.cmpi eq, %cnt, %z64 : i64
    scf.if %isZero {
      %bIdx = arith.index_cast %base : i64 to index
      memref.store %obs, %obsArr[%bIdx] : memref<65536xi64>
      memref.store %c1, %ocRef[%sIdx] : memref<1024xi64>
      %stamps = memref.get_global @__rv_stamp : memref<1024xi64>
      memref.store %z64, %stamps[%sIdx] : memref<1024xi64>
    } else {
      %isOne = arith.cmpi eq, %cnt, %c1 : i64
      scf.if %isOne {
        %bIdx = arith.index_cast %base : i64 to index
        %ex0 = memref.load %obsArr[%bIdx] : memref<65536xi64>
        %diff = arith.cmpi ne, %ex0, %obs : i64
        scf.if %diff {
          %b1 = arith.addi %base, %c1 : i64
          %b1Idx = arith.index_cast %b1 : i64 to index
          memref.store %obs, %obsArr[%b1Idx] : memref<65536xi64>
          memref.store %c2, %ocRef[%sIdx] : memref<1024xi64>
          %stamps = memref.get_global @__rv_stamp : memref<1024xi64>
          memref.store %z64, %stamps[%sIdx] : memref<1024xi64>
        }
      } else {
        %bIdx = arith.index_cast %base : i64 to index
        %cntIdx = arith.index_cast %cnt : i64 to index
        %f0 = arith.constant false
        %found = scf.for %j = %c0 to %cntIdx step %c1i iter_args(%acc = %f0) -> (i1) {
          %fj = arith.addi %bIdx, %j : index
          %ex = memref.load %obsArr[%fj] : memref<65536xi64>
          %eq = arith.cmpi eq, %ex, %obs : i64
          %or = arith.ori %acc, %eq : i1
          scf.yield %or : i1
        }
        %t1 = arith.constant true
        %notFound = arith.xori %found, %t1 : i1
        %hasRoom = arith.cmpi slt, %cnt, %c64 : i64
        %doAdd = arith.andi %notFound, %hasRoom : i1
        scf.if %doAdd {
          %dst = arith.addi %bIdx, %cntIdx : index
          memref.store %obs, %obsArr[%dst] : memref<65536xi64>
          %cnt1 = arith.addi %cnt, %c1 : i64
          memref.store %cnt1, %ocRef[%sIdx] : memref<1024xi64>
          %stamps = memref.get_global @__rv_stamp : memref<1024xi64>
          memref.store %z64, %stamps[%sIdx] : memref<1024xi64>
        }
      }
    }
    func.return
  }
"""

    // @__rv_obs_remove(%src: i64, %obs: i64) -- O(1) cnt==1 fast path (0 loops on W4!) + early-exit swap-remove
    emit """  func.func private @__rv_obs_remove(%src: i64, %obs: i64) {
    %c1 = arith.constant 1 : i64
    %c6 = arith.constant 6 : i64
    %z64 = arith.constant 0 : i64
    %valid = arith.cmpi sgt, %src, %z64 : i64
    scf.if %valid {
      %sIdx = arith.index_cast %src : i64 to index
      %ocRef = memref.get_global @__rv_obs_cnt : memref<1024xi64>
      %cnt = memref.load %ocRef[%sIdx] : memref<1024xi64>
      %hasAny = arith.cmpi sgt, %cnt, %z64 : i64
      scf.if %hasAny {
        %base = arith.shli %src, %c6 : i64
        %obsArr = memref.get_global @__rv_obs : memref<65536xi64>
        %isOne = arith.cmpi eq, %cnt, %c1 : i64
        scf.if %isOne {
          %bIdx = arith.index_cast %base : i64 to index
          %ex0 = memref.load %obsArr[%bIdx] : memref<65536xi64>
          %eq0 = arith.cmpi eq, %ex0, %obs : i64
          scf.if %eq0 {
            memref.store %z64, %ocRef[%sIdx] : memref<1024xi64>
          }
        } else {
          %done = scf.while (%j = %z64) : (i64) -> (i64) {
            %inR = arith.cmpi slt, %j, %cnt : i64
            scf.condition(%inR) %j : i64
          } do {
          ^bb0(%curJ: i64):
            %fj = arith.addi %base, %curJ : i64
            %fjIdx = arith.index_cast %fj : i64 to index
            %ex = memref.load %obsArr[%fjIdx] : memref<65536xi64>
            %eq = arith.cmpi eq, %ex, %obs : i64
            %nextJ = scf.if %eq -> (i64) {
              %last = arith.subi %cnt, %c1 : i64
              %flast = arith.addi %base, %last : i64
              %flIdx = arith.index_cast %flast : i64 to index
              %lastObs = memref.load %obsArr[%flIdx] : memref<65536xi64>
              memref.store %lastObs, %obsArr[%fjIdx] : memref<65536xi64>
              memref.store %last, %ocRef[%sIdx] : memref<1024xi64>
              scf.yield %cnt : i64
            } else {
              %j1 = arith.addi %curJ, %c1 : i64
              scf.yield %j1 : i64
            }
            scf.yield %nextJ : i64
          }
        }
      }
    }
    func.return
  }
"""

    // @__rv_trim_sources(%obs: i64, %from: i64) -- O(1) single-tail fast path (W4!) + flat stride-32 array
    emit """  func.func private @__rv_trim_sources(%obs: i64, %from: i64) {
    %c1i = arith.constant 1 : index
    %c1 = arith.constant 1 : i64
    %c5 = arith.constant 5 : i64
    %oIdx = arith.index_cast %obs : i64 to index
    %scRef = memref.get_global @__rv_src_cnt : memref<1024xi64>
    %cnt = memref.load %scRef[%oIdx] : memref<1024xi64>
    %needTrim = arith.cmpi slt, %from, %cnt : i64
    scf.if %needTrim {
      %base = arith.shli %obs, %c5 : i64
      %srcArr = memref.get_global @__rv_src : memref<32768xi64>
      %from1 = arith.addi %from, %c1 : i64
      %isSingle = arith.cmpi eq, %from1, %cnt : i64
      scf.if %isSingle {
        %fSlot = arith.addi %base, %from : i64
        %fIdx = arith.index_cast %fSlot : i64 to index
        %oldSrc = memref.load %srcArr[%fIdx] : memref<32768xi64>
        func.call @__rv_obs_remove(%oldSrc, %obs) : (i64, i64) -> ()
      } else {
        %bIdx = arith.index_cast %base : i64 to index
        %fromIdx = arith.index_cast %from : i64 to index
        %cntIdx = arith.index_cast %cnt : i64 to index
        scf.for %j = %fromIdx to %cntIdx step %c1i {
          %fj = arith.addi %bIdx, %j : index
          %oldSrc = memref.load %srcArr[%fj] : memref<32768xi64>
          func.call @__rv_obs_remove(%oldSrc, %obs) : (i64, i64) -> ()
        }
      }
      memref.store %from, %scRef[%oIdx] : memref<1024xi64>
    }
    func.return
  }
"""

    // @__rv_track_slow(%cur: i64, %src: i64, %pos: i64) -- O(1) pos==0/1 prefix checks (W4!)
    emit """  func.func private @__rv_track_slow(%cur: i64, %src: i64, %pos: i64) {
    %c0 = arith.constant 0 : index
    %c1i = arith.constant 1 : index
    %z64 = arith.constant 0 : i64
    %c1 = arith.constant 1 : i64
    %c5 = arith.constant 5 : i64
    %c32 = arith.constant 32 : i64
    %oIdx = arith.index_cast %cur : i64 to index
    %sIdx = arith.index_cast %src : i64 to index
    %base = arith.shli %cur, %c5 : i64
    %srcArr = memref.get_global @__rv_src : memref<32768xi64>
    %isZero = arith.cmpi eq, %pos, %z64 : i64
    %inPrefix = scf.if %isZero -> (i1) {
      %f0 = arith.constant false
      scf.yield %f0 : i1
    } else {
      %isOne = arith.cmpi eq, %pos, %c1 : i64
      %r1 = scf.if %isOne -> (i1) {
        %bIdx = arith.index_cast %base : i64 to index
        %ex0 = memref.load %srcArr[%bIdx] : memref<32768xi64>
        %eq0 = arith.cmpi eq, %ex0, %src : i64
        scf.yield %eq0 : i1
      } else {
        %bIdx = arith.index_cast %base : i64 to index
        %posIdx = arith.index_cast %pos : i64 to index
        %f0 = arith.constant false
        %lp = scf.for %j = %c0 to %posIdx step %c1i iter_args(%acc = %f0) -> (i1) {
          %fj = arith.addi %bIdx, %j : index
          %ex = memref.load %srcArr[%fj] : memref<32768xi64>
          %eq = arith.cmpi eq, %ex, %src : i64
          %or = arith.ori %acc, %eq : i1
          scf.yield %or : i1
        }
        scf.yield %lp : i1
      }
      scf.yield %r1 : i1
    }
    %t1 = arith.constant true
    %notDup = arith.xori %inPrefix, %t1 : i1
    %hasRoom = arith.cmpi slt, %pos, %c32 : i64
    %doAppend = arith.andi %notDup, %hasRoom : i1
    scf.if %doAppend {
      func.call @__rv_trim_sources(%cur, %pos) : (i64, i64) -> ()
      %vers = memref.get_global @__rv_ver : memref<1024xi64>
      %sver = memref.load %vers[%sIdx] : memref<1024xi64>
      %verArr = memref.get_global @__rv_src_ver : memref<32768xi64>
      %fSlot = arith.addi %base, %pos : i64
      %fIdx = arith.index_cast %fSlot : i64 to index
      memref.store %src, %srcArr[%fIdx] : memref<32768xi64>
      memref.store %sver, %verArr[%fIdx] : memref<32768xi64>
      %pos1 = arith.addi %pos, %c1 : i64
      %scRef = memref.get_global @__rv_src_cnt : memref<1024xi64>
      %curPosRef = memref.get_global @__rv_src_cur : memref<1024xi64>
      memref.store %pos1, %scRef[%oIdx] : memref<1024xi64>
      memref.store %pos1, %curPosRef[%oIdx] : memref<1024xi64>
      func.call @__rv_obs_add(%src, %cur) : (i64, i64) -> ()
    }
    func.return
  }
"""

    // Flattened O(1) inline positional-cursor tracker (zero @__rv_untracked, zero nested scf.if->i1 spills, 1 flat index!)
    let emitInlineTrack (srcVar: string) (sIdxVar: string) (skipSelfCheck: bool) =
        let condBlock =
            if skipSelfCheck then
                """    %tr_curRef = memref.get_global @__rv_current : memref<1xi64>
    %tr_cur = memref.load %tr_curRef[%c0] : memref<1xi64>
    %tr_do = arith.cmpi sgt, %tr_cur, %z64 : i64
"""
            else
                """    %tr_curRef = memref.get_global @__rv_current : memref<1xi64>
    %tr_cur = memref.load %tr_curRef[%c0] : memref<1xi64>
    %tr_hasCur = arith.cmpi sgt, %tr_cur, %z64 : i64
    %tr_notSelf = arith.cmpi ne, %tr_cur, __SRC__ : i64
    %tr_do = arith.andi %tr_hasCur, %tr_notSelf : i1
"""
        let body = """    scf.if %tr_do {
      %tr_oIdx = arith.index_cast %tr_cur : i64 to index
      %tr_posRef = memref.get_global @__rv_src_cur : memref<1024xi64>
      %tr_pos = memref.load %tr_posRef[%tr_oIdx] : memref<1024xi64>
      %tr_scRef = memref.get_global @__rv_src_cnt : memref<1024xi64>
      %tr_cnt = memref.load %tr_scRef[%tr_oIdx] : memref<1024xi64>
      %tr_inR = arith.cmpi slt, %tr_pos, %tr_cnt : i64
      scf.if %tr_inR {
        %tr_c5 = arith.constant 5 : i64
        %tr_base = arith.shli %tr_cur, %tr_c5 : i64
        %tr_flat = arith.addi %tr_base, %tr_pos : i64
        %tr_fIdx = arith.index_cast %tr_flat : i64 to index
        %tr_srcArr = memref.get_global @__rv_src : memref<32768xi64>
        %tr_ex = memref.load %tr_srcArr[%tr_fIdx] : memref<32768xi64>
        %tr_eq = arith.cmpi eq, %tr_ex, __SRC__ : i64
        scf.if %tr_eq {
          %tr_vers = memref.get_global @__rv_ver : memref<1024xi64>
          %tr_sv = memref.load %tr_vers[__SIDX__] : memref<1024xi64>
          %tr_vArr = memref.get_global @__rv_src_ver : memref<32768xi64>
          memref.store %tr_sv, %tr_vArr[%tr_fIdx] : memref<32768xi64>
          %tr_p1 = arith.addi %tr_pos, %c1 : i64
          memref.store %tr_p1, %tr_posRef[%tr_oIdx] : memref<1024xi64>
        } else {
          func.call @__rv_track_slow(%tr_cur, __SRC__, %tr_pos) : (i64, i64, i64) -> ()
        }
      } else {
        func.call @__rv_track_slow(%tr_cur, __SRC__, %tr_pos) : (i64, i64, i64) -> ()
      }
    }
"""
        emit ((condBlock + body).Replace("__SRC__", srcVar).Replace("__SIDX__", sIdxVar))

    // @__rv_mark_check_spine(%startNid: i64) -- Iterative single-observer spine walk (Theorem B3, 0 recursion on W3!)
    emit """  func.func private @__rv_mark_check_spine(%startNid: i64) {
    %c0 = arith.constant 0 : index
    %z32 = arith.constant 0 : i32
    %kMask = arith.constant 3 : i32
    %kMemo = arith.constant 1 : i32
    %kEff = arith.constant 2 : i32
    %fMask = arith.constant 12 : i32
    %fCheck = arith.constant 4 : i32
    %uBit = arith.constant 16 : i32
    %fuMask = arith.constant 28 : i32
    %clrUnann = arith.constant -17 : i32
    %skipMask = arith.constant 160 : i32
    %qBit = arith.constant 64 : i32
    %z64 = arith.constant 0 : i64
    %c1 = arith.constant 1 : i64
    %c6 = arith.constant 6 : i64
    %c1023 = arith.constant 1023 : i64
    %stArr = memref.get_global @__rv_state : memref<1024xi32>
    %ocRef = memref.get_global @__rv_obs_cnt : memref<1024xi64>
    %obsArr = memref.get_global @__rv_obs : memref<65536xi64>
    %done = scf.while (%nid = %startNid) : (i64) -> (i64) {
      %alive = arith.cmpi sgt, %nid, %z64 : i64
      scf.condition(%alive) %nid : i64
    } do {
    ^bb0(%curN: i64):
      %idx = arith.index_cast %curN : i64 to index
      %st = memref.load %stArr[%idx] : memref<1024xi32>
      %k = arith.andi %st, %kMask : i32
      %isMemo = arith.cmpi eq, %k, %kMemo : i32
      %nextN = scf.if %isMemo -> (i64) {
        %fu = arith.andi %st, %fuMask : i32
        %isCleanNoUn = arith.cmpi eq, %fu, %z32 : i32
        %mNext = scf.if %isCleanNoUn -> (i64) {
          %stC = arith.ori %st, %fCheck : i32
          memref.store %stC, %stArr[%idx] : memref<1024xi32>
          %cnt = memref.load %ocRef[%idx] : memref<1024xi64>
          %isOne = arith.cmpi eq, %cnt, %c1 : i64
          %oNext = scf.if %isOne -> (i64) {
            %b0 = arith.shli %curN, %c6 : i64
            %b0Idx = arith.index_cast %b0 : i64 to index
            %obs0 = memref.load %obsArr[%b0Idx] : memref<65536xi64>
            scf.yield %obs0 : i64
          } else {
            %hasMany = arith.cmpi sgt, %cnt, %c1 : i64
            scf.if %hasMany {
              %base = arith.shli %curN, %c6 : i64
              %initI = arith.subi %cnt, %c1 : i64
              %d = scf.while (%i = %initI) : (i64) -> (i64) {
                %cond = arith.cmpi sge, %i, %z64 : i64
                scf.condition(%cond) %i : i64
              } do {
              ^bb0(%curI: i64):
                %fj = arith.addi %base, %curI : i64
                %fjIdx = arith.index_cast %fj : i64 to index
                %obs = memref.load %obsArr[%fjIdx] : memref<65536xi64>
                func.call @__rv_mark_check_spine(%obs) : (i64) -> ()
                %ni = arith.subi %curI, %c1 : i64
                scf.yield %ni : i64
              }
            }
            scf.yield %z64 : i64
          }
          scf.yield %oNext : i64
        } else {
          %un = arith.andi %st, %uBit : i32
          %isUnann = arith.cmpi ne, %un, %z32 : i32
          %uNext = scf.if %isUnann -> (i64) {
            %st1 = arith.andi %st, %clrUnann : i32
            %fr = arith.andi %st1, %fMask : i32
            %isClean = arith.cmpi eq, %fr, %z32 : i32
            %st2 = scf.if %isClean -> (i32) {
              %s = arith.ori %st1, %fCheck : i32
              scf.yield %s : i32
            } else {
              scf.yield %st1 : i32
            }
            memref.store %st2, %stArr[%idx] : memref<1024xi32>
            %cnt = memref.load %ocRef[%idx] : memref<1024xi64>
            %isOne = arith.cmpi eq, %cnt, %c1 : i64
            %oNext = scf.if %isOne -> (i64) {
              %b0 = arith.shli %curN, %c6 : i64
              %b0Idx = arith.index_cast %b0 : i64 to index
              %obs0 = memref.load %obsArr[%b0Idx] : memref<65536xi64>
              scf.yield %obs0 : i64
            } else {
              %hasMany = arith.cmpi sgt, %cnt, %c1 : i64
              scf.if %hasMany {
                %base = arith.shli %curN, %c6 : i64
                %initI = arith.subi %cnt, %c1 : i64
                %d = scf.while (%i = %initI) : (i64) -> (i64) {
                  %cond = arith.cmpi sge, %i, %z64 : i64
                  scf.condition(%cond) %i : i64
                } do {
                ^bb0(%curI: i64):
                  %fj = arith.addi %base, %curI : i64
                  %fjIdx = arith.index_cast %fj : i64 to index
                  %obs = memref.load %obsArr[%fjIdx] : memref<65536xi64>
                  func.call @__rv_mark_check_spine(%obs) : (i64) -> ()
                  %ni = arith.subi %curI, %c1 : i64
                  scf.yield %ni : i64
                }
              }
              scf.yield %z64 : i64
            }
            scf.yield %oNext : i64
          } else {
            scf.yield %z64 : i64
          }
          scf.yield %uNext : i64
        }
        scf.yield %mNext : i64
      } else {
        %isEff = arith.cmpi eq, %k, %kEff : i32
        scf.if %isEff {
          %sk = arith.andi %st, %skipMask : i32
          %active = arith.cmpi eq, %sk, %z32 : i32
          scf.if %active {
            %fr = arith.andi %st, %fMask : i32
            %isClean = arith.cmpi eq, %fr, %z32 : i32
            %st1 = scf.if %isClean -> (i32) {
              %s = arith.ori %st, %fCheck : i32
              scf.yield %s : i32
            } else {
              scf.yield %st : i32
            }
            %qb = arith.andi %st1, %qBit : i32
            %notQ = arith.cmpi eq, %qb, %z32 : i32
            scf.if %notQ {
              %st2 = arith.ori %st1, %qBit : i32
              memref.store %st2, %stArr[%idx] : memref<1024xi32>
              %qtRef = memref.get_global @__rv_q_tail : memref<1xi64>
              %qt = memref.load %qtRef[%c0] : memref<1xi64>
              %hasRoom = arith.cmpi slt, %qt, %c1023 : i64
              scf.if %hasRoom {
                %qIdx = arith.index_cast %qt : i64 to index
                %qArr = memref.get_global @__rv_queue : memref<1024xi64>
                memref.store %curN, %qArr[%qIdx] : memref<1024xi64>
                %qt1 = arith.addi %qt, %c1 : i64
                memref.store %qt1, %qtRef[%c0] : memref<1xi64>
              }
            } else {
              scf.if %isClean {
                memref.store %st1, %stArr[%idx] : memref<1024xi32>
              }
            }
          }
        }
        scf.yield %z64 : i64
      }
      scf.yield %nextN : i64
    }
    func.return
  }
"""

    // @__rv_mark_dirty(%nid: i64) -- Single packed @__rv_state load + obs_cnt==1 fast path to spine walker!
    emit """  func.func private @__rv_mark_dirty(%nid: i64) {
    %c0 = arith.constant 0 : index
    %z32 = arith.constant 0 : i32
    %kMask = arith.constant 3 : i32
    %kMemo = arith.constant 1 : i32
    %kEff = arith.constant 2 : i32
    %fMask = arith.constant 12 : i32
    %fDirty = arith.constant 8 : i32
    %uBit = arith.constant 16 : i32
    %clrFU = arith.constant -29 : i32
    %clrF = arith.constant -13 : i32
    %skipMask = arith.constant 160 : i32
    %qBit = arith.constant 64 : i32
    %z64 = arith.constant 0 : i64
    %c1 = arith.constant 1 : i64
    %c6 = arith.constant 6 : i64
    %c1023 = arith.constant 1023 : i64
    %idx = arith.index_cast %nid : i64 to index
    %stArr = memref.get_global @__rv_state : memref<1024xi32>
    %st = memref.load %stArr[%idx] : memref<1024xi32>
    %k = arith.andi %st, %kMask : i32
    %isMemo = arith.cmpi eq, %k, %kMemo : i32
    scf.if %isMemo {
      %fr = arith.andi %st, %fMask : i32
      %isClean = arith.cmpi eq, %fr, %z32 : i32
      %un = arith.andi %st, %uBit : i32
      %isUnann = arith.cmpi ne, %un, %z32 : i32
      %doFwd = arith.ori %isClean, %isUnann : i1
      scf.if %doFwd {
        %st0 = arith.andi %st, %clrFU : i32
        %stD = arith.ori %st0, %fDirty : i32
        memref.store %stD, %stArr[%idx] : memref<1024xi32>
        %ocRef = memref.get_global @__rv_obs_cnt : memref<1024xi64>
        %cnt = memref.load %ocRef[%idx] : memref<1024xi64>
        %isOne = arith.cmpi eq, %cnt, %c1 : i64
        scf.if %isOne {
          %b0 = arith.shli %nid, %c6 : i64
          %b0Idx = arith.index_cast %b0 : i64 to index
          %obsArr = memref.get_global @__rv_obs : memref<65536xi64>
          %obs0 = memref.load %obsArr[%b0Idx] : memref<65536xi64>
          func.call @__rv_mark_check_spine(%obs0) : (i64) -> ()
        } else {
          %hasMany = arith.cmpi sgt, %cnt, %c1 : i64
          scf.if %hasMany {
            %base = arith.shli %nid, %c6 : i64
            %obsArr = memref.get_global @__rv_obs : memref<65536xi64>
            %initI = arith.subi %cnt, %c1 : i64
            %d = scf.while (%i = %initI) : (i64) -> (i64) {
              %cond = arith.cmpi sge, %i, %z64 : i64
              scf.condition(%cond) %i : i64
            } do {
            ^bb0(%curI: i64):
              %fj = arith.addi %base, %curI : i64
              %fjIdx = arith.index_cast %fj : i64 to index
              %obs = memref.load %obsArr[%fjIdx] : memref<65536xi64>
              func.call @__rv_mark_check_spine(%obs) : (i64) -> ()
              %ni = arith.subi %curI, %c1 : i64
              scf.yield %ni : i64
            }
          }
        }
      } else {
        %notDirty = arith.cmpi ne, %fr, %fDirty : i32
        scf.if %notDirty {
          %st0 = arith.andi %st, %clrF : i32
          %stD = arith.ori %st0, %fDirty : i32
          memref.store %stD, %stArr[%idx] : memref<1024xi32>
        }
      }
    } else {
      %isEff = arith.cmpi eq, %k, %kEff : i32
      scf.if %isEff {
        %sk = arith.andi %st, %skipMask : i32
        %active = arith.cmpi eq, %sk, %z32 : i32
        scf.if %active {
          %st0 = arith.andi %st, %clrF : i32
          %stD = arith.ori %st0, %fDirty : i32
          %qb = arith.andi %stD, %qBit : i32
          %notQ = arith.cmpi eq, %qb, %z32 : i32
          scf.if %notQ {
            %stQ = arith.ori %stD, %qBit : i32
            memref.store %stQ, %stArr[%idx] : memref<1024xi32>
            %qtRef = memref.get_global @__rv_q_tail : memref<1xi64>
            %qt = memref.load %qtRef[%c0] : memref<1xi64>
            %hasRoom = arith.cmpi slt, %qt, %c1023 : i64
            scf.if %hasRoom {
              %qIdx = arith.index_cast %qt : i64 to index
              %qArr = memref.get_global @__rv_queue : memref<1024xi64>
              memref.store %nid, %qArr[%qIdx] : memref<1024xi64>
              %qt1 = arith.addi %qt, %c1 : i64
              memref.store %qt1, %qtRef[%c0] : memref<1xi64>
            }
          } else {
            memref.store %stD, %stArr[%idx] : memref<1024xi32>
          }
        }
      }
    }
    func.return
  }
"""

    // @__rv_check_batch_stamp(%sid: i64) -- Cold helper called only inside Batch.run to stamp SkipAll epoch
    emit """  func.func private @__rv_check_batch_stamp(%sid: i64) {
    %c0 = arith.constant 0 : index
    %c1i = arith.constant 1 : index
    %z32 = arith.constant 0 : i32
    %kMask = arith.constant 3 : i32
    %kMemo = arith.constant 1 : i32
    %kEff = arith.constant 2 : i32
    %mSatMask = arith.constant 28 : i32
    %mSatVal = arith.constant 8 : i32
    %skipMask = arith.constant 160 : i32
    %eSatMask = arith.constant 76 : i32
    %eSatVal = arith.constant 72 : i32
    %c6 = arith.constant 6 : i64
    %idx = arith.index_cast %sid : i64 to index
    %ocRef = memref.get_global @__rv_obs_cnt : memref<1024xi64>
    %cnt = memref.load %ocRef[%idx] : memref<1024xi64>
    %cntIdx = arith.index_cast %cnt : i64 to index
    %base = arith.shli %sid, %c6 : i64
    %bIdx = arith.index_cast %base : i64 to index
    %obsArr = memref.get_global @__rv_obs : memref<65536xi64>
    %stArr = memref.get_global @__rv_state : memref<1024xi32>
    %t1 = arith.constant true
    %allSat = scf.for %j = %c0 to %cntIdx step %c1i iter_args(%acc = %t1) -> (i1) {
      %fj = arith.addi %bIdx, %j : index
      %obs = memref.load %obsArr[%fj] : memref<65536xi64>
      %oIdx = arith.index_cast %obs : i64 to index
      %ost = memref.load %stArr[%oIdx] : memref<1024xi32>
      %ok = arith.andi %ost, %kMask : i32
      %isM = arith.cmpi eq, %ok, %kMemo : i32
      %sat = scf.if %isM -> (i1) {
        %ms = arith.andi %ost, %mSatMask : i32
        %eq = arith.cmpi eq, %ms, %mSatVal : i32
        scf.yield %eq : i1
      } else {
        %isE = arith.cmpi eq, %ok, %kEff : i32
        %es = scf.if %isE -> (i1) {
          %sb = arith.andi %ost, %skipMask : i32
          %sk = arith.cmpi ne, %sb, %z32 : i32
          %dq = arith.andi %ost, %eSatMask : i32
          %isDQ = arith.cmpi eq, %dq, %eSatVal : i32
          %r = arith.ori %sk, %isDQ : i1
          scf.yield %r : i1
        } else {
          scf.yield %t1 : i1
        }
        scf.yield %es : i1
      }
      %both = arith.andi %acc, %sat : i1
      scf.yield %both : i1
    }
    scf.if %allSat {
      %epRef = memref.get_global @__rv_epoch : memref<1xi64>
      %epNow = memref.load %epRef[%c0] : memref<1xi64>
      %stamps = memref.get_global @__rv_stamp : memref<1024xi64>
      memref.store %epNow, %stamps[%idx] : memref<1024xi64>
    }
    func.return
  }
"""

    // @__rv_flush_drain() -- Drains remaining queued effects while q_head < q_tail (caller holds flushing=1)
    emit """  func.func private @__rv_flush_drain() {
    %c0 = arith.constant 0 : index
    %z64 = arith.constant 0 : i64
    %c1 = arith.constant 1 : i64
    %clrQ = arith.constant -65 : i32
    %qhRef = memref.get_global @__rv_q_head : memref<1xi64>
    %qtRef = memref.get_global @__rv_q_tail : memref<1xi64>
    %qArr = memref.get_global @__rv_queue : memref<1024xi64>
    %stArr = memref.get_global @__rv_state : memref<1024xi32>
    %d0 = scf.while (%iter = %z64) : (i64) -> (i64) {
      %qh = memref.load %qhRef[%c0] : memref<1xi64>
      %qt = memref.load %qtRef[%c0] : memref<1xi64>
      %hasMore = arith.cmpi slt, %qh, %qt : i64
      scf.condition(%hasMore) %iter : i64
    } do {
    ^bb0(%curIter: i64):
      %qh = memref.load %qhRef[%c0] : memref<1xi64>
      %qh1 = arith.addi %qh, %c1 : i64
      memref.store %qh1, %qhRef[%c0] : memref<1xi64>
      %qIdx = arith.index_cast %qh : i64 to index
      %eid = memref.load %qArr[%qIdx] : memref<1024xi64>
      %eIdx = arith.index_cast %eid : i64 to index
      %est = memref.load %stArr[%eIdx] : memref<1024xi32>
      %estUnq = arith.andi %est, %clrQ : i32
      memref.store %estUnq, %stArr[%eIdx] : memref<1024xi32>
      func.call @__rv_exec_effect(%eid) : (i64) -> ()
      scf.yield %curIter : i64
    }
    func.return
  }
"""

    // @__rv_flush()
    emit """  func.func private @__rv_flush() {
    %c0 = arith.constant 0 : index
    %z8 = arith.constant 0 : i8
    %c1_8 = arith.constant 1 : i8
    %z64 = arith.constant 0 : i64
    %bRef = memref.get_global @__rv_batch_depth : memref<1xi64>
    %bd = memref.load %bRef[%c0] : memref<1xi64>
    %notBatch = arith.cmpi eq, %bd, %z64 : i64
    %flRef = memref.get_global @__rv_flushing : memref<1xi8>
    %fl = memref.load %flRef[%c0] : memref<1xi8>
    %notFl = arith.cmpi eq, %fl, %z8 : i8
    %canFlush = arith.andi %notBatch, %notFl : i1
    scf.if %canFlush {
      memref.store %c1_8, %flRef[%c0] : memref<1xi8>
      func.call @__rv_flush_drain() : () -> ()
      %qhRef = memref.get_global @__rv_q_head : memref<1xi64>
      %qtRef = memref.get_global @__rv_q_tail : memref<1xi64>
      memref.store %z64, %qhRef[%c0] : memref<1xi64>
      memref.store %z64, %qtRef[%c0] : memref<1xi64>
      memref.store %z8, %flRef[%c0] : memref<1xi8>
    }
    func.return
  }
"""

    // @__rv_notify_and_flush(%sid: i64) -- obs_cnt==1 fast path + inline 1-effect flush (0 extra @__rv_flush call!)
    emit """  func.func private @__rv_notify_and_flush(%sid: i64) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : i64
    %c6 = arith.constant 6 : i64
    %z64 = arith.constant 0 : i64
    %z8 = arith.constant 0 : i8
    %c1_8 = arith.constant 1 : i8
    %clrQ = arith.constant -65 : i32
    %idx = arith.index_cast %sid : i64 to index
    %vers = memref.get_global @__rv_ver : memref<1024xi64>
    %v0 = memref.load %vers[%idx] : memref<1024xi64>
    %v1 = arith.addi %v0, %c1 : i64
    memref.store %v1, %vers[%idx] : memref<1024xi64>
    %epRef = memref.get_global @__rv_epoch : memref<1xi64>
    %ep = memref.load %epRef[%c0] : memref<1xi64>
    %stamps = memref.get_global @__rv_stamp : memref<1024xi64>
    %st = memref.load %stamps[%idx] : memref<1024xi64>
    %needWalk = arith.cmpi ne, %st, %ep : i64
    scf.if %needWalk {
      %ocRef = memref.get_global @__rv_obs_cnt : memref<1024xi64>
      %cnt = memref.load %ocRef[%idx] : memref<1024xi64>
      %isOne = arith.cmpi eq, %cnt, %c1 : i64
      scf.if %isOne {
        %b0 = arith.shli %sid, %c6 : i64
        %b0Idx = arith.index_cast %b0 : i64 to index
        %obsArr = memref.get_global @__rv_obs : memref<65536xi64>
        %obs0 = memref.load %obsArr[%b0Idx] : memref<65536xi64>
        func.call @__rv_mark_dirty(%obs0) : (i64) -> ()
        %bRef = memref.get_global @__rv_batch_depth : memref<1xi64>
        %bd = memref.load %bRef[%c0] : memref<1xi64>
        %inBatch = arith.cmpi sgt, %bd, %z64 : i64
        scf.if %inBatch {
          func.call @__rv_check_batch_stamp(%sid) : (i64) -> ()
        }
      } else {
        %hasMany = arith.cmpi sgt, %cnt, %c1 : i64
        scf.if %hasMany {
          %base = arith.shli %sid, %c6 : i64
          %obsArr = memref.get_global @__rv_obs : memref<65536xi64>
          %initI = arith.subi %cnt, %c1 : i64
          %done = scf.while (%i = %initI) : (i64) -> (i64) {
            %cond = arith.cmpi sge, %i, %z64 : i64
            scf.condition(%cond) %i : i64
          } do {
          ^bb0(%curI: i64):
            %fj = arith.addi %base, %curI : i64
            %fjIdx = arith.index_cast %fj : i64 to index
            %obs = memref.load %obsArr[%fjIdx] : memref<65536xi64>
            func.call @__rv_mark_dirty(%obs) : (i64) -> ()
            %nextI = arith.subi %curI, %c1 : i64
            scf.yield %nextI : i64
          }
          %bRef = memref.get_global @__rv_batch_depth : memref<1xi64>
          %bd = memref.load %bRef[%c0] : memref<1xi64>
          %inBatch = arith.cmpi sgt, %bd, %z64 : i64
          scf.if %inBatch {
            func.call @__rv_check_batch_stamp(%sid) : (i64) -> ()
          }
        }
      }
    }
    %bRef2 = memref.get_global @__rv_batch_depth : memref<1xi64>
    %bd2 = memref.load %bRef2[%c0] : memref<1xi64>
    %notBatch = arith.cmpi eq, %bd2, %z64 : i64
    scf.if %notBatch {
      %qtRef = memref.get_global @__rv_q_tail : memref<1xi64>
      %qt = memref.load %qtRef[%c0] : memref<1xi64>
      %hasQ = arith.cmpi sgt, %qt, %z64 : i64
      scf.if %hasQ {
        %flRef = memref.get_global @__rv_flushing : memref<1xi8>
        %fl = memref.load %flRef[%c0] : memref<1xi8>
        %notFl = arith.cmpi eq, %fl, %z8 : i8
        scf.if %notFl {
          memref.store %c1_8, %flRef[%c0] : memref<1xi8>
          %qhRef = memref.get_global @__rv_q_head : memref<1xi64>
          %qArr = memref.get_global @__rv_queue : memref<1024xi64>
          %stArr = memref.get_global @__rv_state : memref<1024xi32>
          %isSingle = arith.cmpi eq, %qt, %c1 : i64
          scf.if %isSingle {
            memref.store %c1, %qhRef[%c0] : memref<1xi64>
            %eid = memref.load %qArr[%c0] : memref<1024xi64>
            %eIdx = arith.index_cast %eid : i64 to index
            %est = memref.load %stArr[%eIdx] : memref<1024xi32>
            %estUnq = arith.andi %est, %clrQ : i32
            memref.store %estUnq, %stArr[%eIdx] : memref<1024xi32>
            func.call @__rv_exec_effect(%eid) : (i64) -> ()
            %qtAfter = memref.load %qtRef[%c0] : memref<1xi64>
            %moreQ = arith.cmpi sgt, %qtAfter, %c1 : i64
            scf.if %moreQ {
              func.call @__rv_flush_drain() : () -> ()
            }
          } else {
            func.call @__rv_flush_drain() : () -> ()
          }
          memref.store %z64, %qhRef[%c0] : memref<1xi64>
          memref.store %z64, %qtRef[%c0] : memref<1xi64>
          memref.store %z8, %flRef[%c0] : memref<1xi8>
        }
      }
    }
    func.return
  }
"""

    // @__rv_dispose_node(%nid: i64)
    emit """  func.func private @__rv_dispose_node(%nid: i64) {
    %c0 = arith.constant 0 : index
    %c1i = arith.constant 1 : index
    %c64i = arith.constant 64 : index
    %z8 = arith.constant 0 : i8
    %c1_8 = arith.constant 1 : i8
    %c2_8 = arith.constant 2 : i8
    %z32 = arith.constant 0 : i32
    %dispBit = arith.constant 32 : i32
    %mtSentMask = arith.constant 3587 : i32
    %mtSentVal = arith.constant 2560 : i32
    %z64 = arith.constant 0 : i64
    %c1 = arith.constant 1 : i64
    %c6 = arith.constant 6 : i64
    %neg1 = arith.constant -1 : i64
    %c1023 = arith.constant 1023 : i64
    %valid = arith.cmpi sgt, %nid, %z64 : i64
    scf.if %valid {
      %idx = arith.index_cast %nid : i64 to index
      %stArr = memref.get_global @__rv_state : memref<1024xi32>
      %st = memref.load %stArr[%idx] : memref<1024xi32>
      %dBit = arith.andi %st, %dispBit : i32
      %notDisp = arith.cmpi eq, %dBit, %z32 : i32
      scf.if %notDisp {
        %stD = arith.ori %st, %dispBit : i32
        memref.store %stD, %stArr[%idx] : memref<1024xi32>
        %scRef = memref.get_global @__rv_src_cnt : memref<1024xi64>
        %sc0 = memref.load %scRef[%idx] : memref<1024xi64>
        %hasSrc = arith.cmpi sgt, %sc0, %z64 : i64
        scf.if %hasSrc {
          func.call @__rv_trim_sources(%nid, %z64) : (i64, i64) -> ()
        }
"""
    if hasExtended then
        emit """        %ks = arith.andi %st, %mtSentMask : i32
        %isMtSentinel = arith.cmpi eq, %ks, %mtSentVal : i32
        scf.if %isMtSentinel {
          %f3Arr = memref.get_global @__rv_fn3 : memref<1024xi64>
          %tid = memref.load %f3Arr[%idx] : memref<1024xi64>
          %tIdx = arith.index_cast %tid : i64 to index
          %mtDisp = memref.get_global @__rv_mt_disposed : memref<32xi8>
          memref.store %c1_8, %mtDisp[%tIdx] : memref<32xi8>
          %tBase = arith.shli %tid, %c6 : i64
          %tbIdx = arith.index_cast %tBase : i64 to index
          %usedArr = memref.get_global @__rv_mt_slot_used : memref<2048xi8>
          %nodeArr = memref.get_global @__rv_mt_slot_node : memref<2048xi64>
          scf.for %si = %c0 to %c64i step %c1i {
            %fs = arith.addi %tbIdx, %si : index
            %u = memref.load %usedArr[%fs] : memref<2048xi8>
            %isRes = arith.cmpi eq, %u, %c1_8 : i8
            %isEv = arith.cmpi eq, %u, %c2_8 : i8
            %alive = arith.ori %isRes, %isEv : i1
            memref.store %z8, %usedArr[%fs] : memref<2048xi8>
            scf.if %alive {
              %sn = memref.load %nodeArr[%fs] : memref<2048xi64>
              func.call @__rv_dispose_node(%sn) : (i64) -> ()
            }
          }
          %scArr = memref.get_global @__rv_mt_slot_cnt : memref<32xi64>
          %rcArr = memref.get_global @__rv_mt_res_cnt : memref<32xi64>
          %hArr = memref.get_global @__rv_mt_head : memref<32xi64>
          %tArr = memref.get_global @__rv_mt_tail : memref<32xi64>
          memref.store %z64, %scArr[%tIdx] : memref<32xi64>
          memref.store %z64, %rcArr[%tIdx] : memref<32xi64>
          memref.store %neg1, %hArr[%tIdx] : memref<32xi64>
          memref.store %neg1, %tArr[%tIdx] : memref<32xi64>
        }
"""
    emit """        %scopes = memref.get_global @__rv_scope : memref<1024xi64>
        %sc = memref.load %scopes[%idx] : memref<1024xi64>
        %hasSc = arith.cmpi sgt, %sc, %z64 : i64
        scf.if %hasSc {
          memref.store %z64, %scopes[%idx] : memref<1024xi64>
          %rcD = func.call @__owner_dispose(%sc) : (i64) -> i32
        }
        %ftRef = memref.get_global @__rv_node_free_top : memref<1xi64>
        %ft = memref.atomic_rmw addi %z64, %ftRef[%c0] : (i64, memref<1xi64>) -> i64
        %hasRoom = arith.cmpi slt, %ft, %c1023 : i64
        scf.if %hasRoom {
          %slot = memref.atomic_rmw addi %c1, %ftRef[%c0] : (i64, memref<1xi64>) -> i64
          %okSlot = arith.cmpi slt, %slot, %c1023 : i64
          scf.if %okSlot {
            %fIdx = arith.index_cast %slot : i64 to index
            %fArr = memref.get_global @__rv_node_free : memref<1024xi64>
            memref.store %nid, %fArr[%fIdx] : memref<1024xi64>
          }
        }
      }
    }
    func.return
  }
"""

    // @__owner_dispose(%oid: i64) -> i32 -- Saves/zeros @__rv_current (untracked teardown)
    emit """  func.func private @__owner_dispose(%oid: i64) -> i32 {
    %c0 = arith.constant 0 : index
    %z64 = arith.constant 0 : i64
    %c1 = arith.constant 1 : i64
    %valid = arith.cmpi sgt, %oid, %z64 : i64
    scf.if %valid {
      %oIdx = arith.index_cast %oid : i64 to index
      %ccRef = memref.get_global @__rv_owner_child_cnt : memref<256xi64>
      %kcRef = memref.get_global @__rv_owner_cleanup_cnt : memref<256xi64>
      %cCnt = memref.load %ccRef[%oIdx] : memref<256xi64>
      %kCnt = memref.load %kcRef[%oIdx] : memref<256xi64>
      memref.store %z64, %ccRef[%oIdx] : memref<256xi64>
      memref.store %z64, %kcRef[%oIdx] : memref<256xi64>
      %chArr = memref.get_global @__rv_owner_children : memref<256x32xi64>
      %chAcq = memref.get_global @__rv_owner_child_acq : memref<256x32xi64>
      %clArr = memref.get_global @__rv_owner_cleanups : memref<256x32xi64>
      %clAcq = memref.get_global @__rv_owner_cleanup_acq : memref<256x32xi64>
      %ci0 = arith.subi %cCnt, %c1 : i64
      %ki0 = arith.subi %kCnt, %c1 : i64
      %curRef = memref.get_global @__rv_current : memref<1xi64>
      %prevCur = memref.load %curRef[%c0] : memref<1xi64>
      memref.store %z64, %curRef[%c0] : memref<1xi64>
      %r0, %r1 = scf.while (%ci = %ci0, %ki = %ki0) : (i64, i64) -> (i64, i64) {
        %hasC = arith.cmpi sge, %ci, %z64 : i64
        %hasK = arith.cmpi sge, %ki, %z64 : i64
        %cont = arith.ori %hasC, %hasK : i1
        scf.condition(%cont) %ci, %ki : i64, i64
      } do {
      ^bb0(%curC: i64, %curK: i64):
        %hasC = arith.cmpi sge, %curC, %z64 : i64
        %hasK = arith.cmpi sge, %curK, %z64 : i64
        %pickChild = scf.if %hasC -> (i1) {
          %r = scf.if %hasK -> (i1) {
            %cIdx = arith.index_cast %curC : i64 to index
            %kIdx = arith.index_cast %curK : i64 to index
            %ca = memref.load %chAcq[%oIdx, %cIdx] : memref<256x32xi64>
            %ka = memref.load %clAcq[%oIdx, %kIdx] : memref<256x32xi64>
            %gt = arith.cmpi sgt, %ca, %ka : i64
            scf.yield %gt : i1
          } else {
            %t1 = arith.constant true
            scf.yield %t1 : i1
          }
          scf.yield %r : i1
        } else {
          %f0 = arith.constant false
          scf.yield %f0 : i1
        }
        %nextC, %nextK = scf.if %pickChild -> (i64, i64) {
          %cIdx = arith.index_cast %curC : i64 to index
          %childN = memref.load %chArr[%oIdx, %cIdx] : memref<256x32xi64>
          func.call @__rv_dispose_node(%childN) : (i64) -> ()
          %nc = arith.subi %curC, %c1 : i64
          scf.yield %nc, %curK : i64, i64
        } else {
          %kIdx = arith.index_cast %curK : i64 to index
          %clFn = memref.load %clArr[%oIdx, %kIdx] : memref<256x32xi64>
          %res = func.call @__sig_call_fn(%clFn) : (i64) -> i64
          %nk = arith.subi %curK, %c1 : i64
          scf.yield %curC, %nk : i64, i64
        }
        scf.yield %nextC, %nextK : i64, i64
      }
      memref.store %prevCur, %curRef[%c0] : memref<1xi64>
      %hmArr = memref.get_global @__rv_owner_hmark : memref<256xi64>
      %isRt = memref.load %hmArr[%oIdx] : memref<256xi64>
      %hasHm = arith.cmpi ne, %isRt, %z64 : i64
      scf.if %hasHm {
        memref.store %z64, %hmArr[%oIdx] : memref<256xi64>
        %neg1 = arith.constant -1 : i64
        %lrRef = memref.get_global @__rv_live_roots : memref<1xi64>
        %prevRoots = memref.atomic_rmw addi %neg1, %lrRef[%c0] : (i64, memref<1xi64>) -> i64
        %isLastRoot = arith.cmpi eq, %prevRoots, %c1 : i64
        scf.if %isLastRoot {
          %bhmRef = memref.get_global @__rv_base_heap_mark : memref<1xi64>
          %bhm = memref.atomic_rmw assign %z64, %bhmRef[%c0] : (i64, memref<1xi64>) -> i64
          func.call @__phg_heap_reclaim(%bhm) : (i64) -> ()
          %bhRef = memref.get_global @__rv_base_hmark : memref<1xi64>
          %bh = memref.atomic_rmw assign %z64, %bhRef[%c0] : (i64, memref<1xi64>) -> i64
          %bhPos = arith.cmpi sgt, %bh, %z64 : i64
          scf.if %bhPos {
            func.call @__phg_htop_rewind(%bh) : (i64) -> ()
          }
        }
      }
      func.call @__rv_free_owner(%oid) : (i64) -> ()
    }
    %z32 = arith.constant 0 : i32
    func.return %z32 : i32
  }
"""

    // @__rv_check_sources_multi(%nid: i64, %cnt: i64) -> i1 -- Cold multi-source check walk (cnt > 1)
    emit """  func.func private @__rv_check_sources_multi(%nid: i64, %cnt: i64) -> i1 {
    %z32 = arith.constant 0 : i32
    %kMask = arith.constant 3 : i32
    %kMemo = arith.constant 1 : i32
    %fMask = arith.constant 12 : i32
    %z64 = arith.constant 0 : i64
    %c1 = arith.constant 1 : i64
    %c5 = arith.constant 5 : i64
    %base = arith.shli %nid, %c5 : i64
    %srcArr = memref.get_global @__rv_src : memref<32768xi64>
    %verArr = memref.get_global @__rv_src_ver : memref<32768xi64>
    %stArr = memref.get_global @__rv_state : memref<1024xi32>
    %vers = memref.get_global @__rv_ver : memref<1024xi64>
    %fFalse = arith.constant false
    %endK, %anyChanged = scf.while (%k = %z64, %chg = %fFalse) : (i64, i1) -> (i64, i1) {
      %inR = arith.cmpi slt, %k, %cnt : i64
      %t1 = arith.constant true
      %notChg = arith.xori %chg, %t1 : i1
      %cont = arith.andi %inR, %notChg : i1
      scf.condition(%cont) %k, %chg : i64, i1
    } do {
    ^bb0(%curK: i64, %curChg: i1):
      %fSlot = arith.addi %base, %curK : i64
      %fIdx = arith.index_cast %fSlot : i64 to index
      %s = memref.load %srcArr[%fIdx] : memref<32768xi64>
      %seenV = memref.load %verArr[%fIdx] : memref<32768xi64>
      %sIdx = arith.index_cast %s : i64 to index
      %sst = memref.load %stArr[%sIdx] : memref<1024xi32>
      %sk = arith.andi %sst, %kMask : i32
      %sIsMemo = arith.cmpi eq, %sk, %kMemo : i32
      scf.if %sIsMemo {
        %sfr = arith.andi %sst, %fMask : i32
        %sNeed = arith.cmpi ne, %sfr, %z32 : i32
        scf.if %sNeed {
          func.call @__rv_update_memo(%s) : (i64) -> ()
        }
      }
      %curV = memref.load %vers[%sIdx] : memref<1024xi64>
      %diff = arith.cmpi ne, %curV, %seenV : i64
      %nextK = arith.addi %curK, %c1 : i64
      scf.yield %nextK, %diff : i64, i1
    }
    func.return %anyChanged : i1
  }
"""

    // Cold extended Memo updater (subkind != 0: Memo.createOn, Boundary, MemoTable slot) -- keeps plain @__rv_update_memo tiny!
    if hasExtended then
        emit """  func.func private @__rv_update_memo_ext(%mid: i64, %stIn: i32) {
    %c0 = arith.constant 0 : index
    %z8 = arith.constant 0 : i8
    %c1_8 = arith.constant 1 : i8
    %z32 = arith.constant 0 : i32
    %skMask = arith.constant 3584 : i32
    %skBnd = arith.constant 1024 : i32
    %skMon = arith.constant 1536 : i32
    %skMt = arith.constant 2560 : i32
    %stMask = arith.constant 12288 : i32
    %stPend = arith.constant 4096 : i32
    %stFail = arith.constant 8192 : i32
    %initBit = arith.constant 256 : i32
    %clrFU = arith.constant -29 : i32
    %clrFUS = arith.constant -12317 : i32
    %z64 = arith.constant 0 : i64
    %c1 = arith.constant 1 : i64
    %idx = arith.index_cast %mid : i64 to index
    %stArr = memref.get_global @__rv_state : memref<1024xi32>
    %scopes = memref.get_global @__rv_scope : memref<1024xi64>
    %oldSc = memref.load %scopes[%idx] : memref<1024xi64>
    %hasOldSc = arith.cmpi sgt, %oldSc, %z64 : i64
    scf.if %hasOldSc {
      memref.store %z64, %scopes[%idx] : memref<1024xi64>
      %rcD = func.call @__owner_dispose(%oldSc) : (i64) -> i32
    }
    %lazyOwner = arith.subi %z64, %mid : i64
    %curPosRef = memref.get_global @__rv_src_cur : memref<1024xi64>
    memref.store %z64, %curPosRef[%idx] : memref<1024xi64>
    %curRef = memref.get_global @__rv_current : memref<1xi64>
    %prevCur = memref.load %curRef[%c0] : memref<1xi64>
    %coRef = memref.get_global @__rv_cur_owner : memref<1xi64>
    %prevOwner = memref.load %coRef[%c0] : memref<1xi64>
    %csRef = memref.get_global @__rv_cur_status : memref<1xi32>
    %ceRef = memref.get_global @__rv_cur_err : memref<1xi64>
    %prevCs = memref.load %csRef[%c0] : memref<1xi32>
    %prevCe = memref.load %ceRef[%c0] : memref<1xi64>
    memref.store %mid, %curRef[%c0] : memref<1xi64>
    memref.store %lazyOwner, %coRef[%c0] : memref<1xi64>
    memref.store %z32, %csRef[%c0] : memref<1xi32>
    memref.store %z64, %ceRef[%c0] : memref<1xi64>
    %fns = memref.get_global @__rv_fn : memref<1024xi64>
    %fid = memref.load %fns[%idx] : memref<1024xi64>
    %subk = arith.andi %stIn, %skMask : i32
    %isMtSlot = arith.cmpi eq, %subk, %skMt : i32
    %rawV = scf.if %isMtSlot -> (i64) {
      %f2Arr = memref.get_global @__rv_fn2 : memref<1024xi64>
      %mtKey = memref.load %f2Arr[%idx] : memref<1024xi64>
      %mv = func.call @__sig_call_fn1(%fid, %mtKey) : (i64, i64) -> i64
      scf.yield %mv : i64
    } else {
      %sv = func.call @__sig_call_fn(%fid) : (i64) -> i64
      scf.yield %sv : i64
    }
    %bodySt = memref.load %csRef[%c0] : memref<1xi32>
    %bodyErr = memref.load %ceRef[%c0] : memref<1xi64>
    memref.store %prevCur, %curRef[%c0] : memref<1xi64>
    memref.store %prevOwner, %coRef[%c0] : memref<1xi64>
    memref.store %prevCs, %csRef[%c0] : memref<1xi32>
    memref.store %prevCe, %ceRef[%c0] : memref<1xi64>
    %endPos = memref.load %curPosRef[%idx] : memref<1024xi64>
    %scRef = memref.get_global @__rv_src_cnt : memref<1024xi64>
    %scNow = memref.load %scRef[%idx] : memref<1024xi64>
    %needTr = arith.cmpi slt, %endPos, %scNow : i64
    scf.if %needTr {
      func.call @__rv_trim_sources(%mid, %endPos) : (i64, i64) -> ()
    }
    // Check Memo.createOn FIRST (W7 hot path: instant early return on Ready key cutoff!)
    %isMon = arith.cmpi eq, %subk, %skMon : i32
    scf.if %isMon {
      %p1Ready = arith.cmpi eq, %bodySt, %z32 : i32
      scf.if %p1Ready {
        %hkArr = memref.get_global @__rv_has_key : memref<1024xi8>
        %lkArr = memref.get_global @__rv_last_key : memref<1024xi64>
        %hk = memref.load %hkArr[%idx] : memref<1024xi8>
        %lk = memref.load %lkArr[%idx] : memref<1024xi64>
        %hasK = arith.cmpi ne, %hk, %z8 : i8
        %eqK = arith.cmpi eq, %lk, %rawV : i64
        %cutoff = arith.andi %hasK, %eqK : i1
        %oldStBits = arith.andi %stIn, %stMask : i32
        %wasReady = arith.cmpi eq, %oldStBits, %z32 : i32
        %fastDone = arith.andi %cutoff, %wasReady : i1
        scf.if %fastDone {
          // 95% W7 fast path: key equal & already Ready -> zero commit checks needed!
          %stCur = memref.load %stArr[%idx] : memref<1024xi32>
          %stClean = arith.andi %stCur, %clrFU : i32
          memref.store %stClean, %stArr[%idx] : memref<1024xi32>
          %epRef = memref.get_global @__rv_epoch : memref<1xi64>
          %ep = memref.load %epRef[%c0] : memref<1xi64>
          %ep1 = arith.addi %ep, %c1 : i64
          memref.store %ep1, %epRef[%c0] : memref<1xi64>
        } else {
          %p2vArr = memref.get_global @__rv_p2_val : memref<1024xi64>
          %nv = scf.if %cutoff -> (i64) {
            %pv = memref.load %p2vArr[%idx] : memref<1024xi64>
            scf.yield %pv : i64
          } else {
            memref.store %c1_8, %hkArr[%idx] : memref<1024xi8>
            memref.store %rawV, %lkArr[%idx] : memref<1024xi64>
            %f2Arr = memref.get_global @__rv_fn2 : memref<1024xi64>
            %compFn = memref.load %f2Arr[%idx] : memref<1024xi64>
            %svC = memref.load %curRef[%c0] : memref<1xi64>
            memref.store %z64, %curRef[%c0] : memref<1xi64>
            %p2v = func.call @__sig_call_fn1(%compFn, %rawV) : (i64, i64) -> i64
            memref.store %svC, %curRef[%c0] : memref<1xi64>
            memref.store %p2v, %p2vArr[%idx] : memref<1024xi64>
            scf.yield %p2v : i64
          }
          %vals = memref.get_global @__rv_val : memref<1024xi64>
          %oldV = memref.load %vals[%idx] : memref<1024xi64>
          %stCur = memref.load %stArr[%idx] : memref<1024xi32>
          %ib = arith.andi %stCur, %initBit : i32
          %uninit = arith.cmpi eq, %ib, %z32 : i32
          %valChg = arith.cmpi ne, %nv, %oldV : i64
          %stChg = arith.cmpi ne, %oldStBits, %z32 : i32
          %c01 = arith.ori %uninit, %valChg : i1
          %doC = arith.ori %c01, %stChg : i1
          scf.if %doC {
            memref.store %nv, %vals[%idx] : memref<1024xi64>
            %erArr = memref.get_global @__rv_err : memref<1024xi64>
            memref.store %z64, %erArr[%idx] : memref<1024xi64>
            %vers = memref.get_global @__rv_ver : memref<1024xi64>
            %v0 = memref.load %vers[%idx] : memref<1024xi64>
            %v1 = arith.addi %v0, %c1 : i64
            memref.store %v1, %vers[%idx] : memref<1024xi64>
          }
          %stClr = arith.andi %stCur, %clrFUS : i32
          %stDone = arith.ori %stClr, %initBit : i32
          memref.store %stDone, %stArr[%idx] : memref<1024xi32>
          %epRef = memref.get_global @__rv_epoch : memref<1xi64>
          %ep = memref.load %epRef[%c0] : memref<1xi64>
          %ep1 = arith.addi %ep, %c1 : i64
          memref.store %ep1, %epRef[%c0] : memref<1xi64>
        }
      } else {
        // Phase 1 Pending/Failed: preserve phase-2 cache, commit unready status!
        %stCur = memref.load %stArr[%idx] : memref<1024xi32>
        %oldStBits = arith.andi %stCur, %stMask : i32
        %erArr = memref.get_global @__rv_err : memref<1024xi64>
        %oldEr = memref.load %erArr[%idx] : memref<1024xi64>
        %ib = arith.andi %stCur, %initBit : i32
        %uninit = arith.cmpi eq, %ib, %z32 : i32
        %stChg = arith.cmpi ne, %bodySt, %oldStBits : i32
        %erChg = arith.cmpi ne, %bodyErr, %oldEr : i64
        %c01 = arith.ori %uninit, %stChg : i1
        %doC = arith.ori %c01, %erChg : i1
        scf.if %doC {
          memref.store %bodyErr, %erArr[%idx] : memref<1024xi64>
          %vers = memref.get_global @__rv_ver : memref<1024xi64>
          %v0 = memref.load %vers[%idx] : memref<1024xi64>
          %v1 = arith.addi %v0, %c1 : i64
          memref.store %v1, %vers[%idx] : memref<1024xi64>
        }
        %stClr = arith.andi %stCur, %clrFUS : i32
        %stW = arith.ori %stClr, %bodySt : i32
        %stDone = arith.ori %stW, %initBit : i32
        memref.store %stDone, %stArr[%idx] : memref<1024xi32>
        %epRef = memref.get_global @__rv_epoch : memref<1xi64>
        %ep = memref.load %epRef[%c0] : memref<1xi64>
        %ep1 = arith.addi %ep, %c1 : i64
        memref.store %ep1, %epRef[%c0] : memref<1xi64>
      }
    } else {
      // Boundary (`skBnd`) or MemoTable slot (`skMt`)
      %isBnd = arith.cmpi eq, %subk, %skBnd : i32
      %nv, %resSt, %resErr = scf.if %isBnd -> (i64, i32, i64) {
        %isPend = arith.cmpi eq, %bodySt, %stPend : i32
        %isFail = arith.cmpi eq, %bodySt, %stFail : i32
        %bv, %bs, %be = scf.if %isPend -> (i64, i32, i64) {
          %f2Arr = memref.get_global @__rv_fn2 : memref<1024xi64>
          %fbFn = memref.load %f2Arr[%idx] : memref<1024xi64>
          %hasFb = arith.cmpi ne, %fbFn, %z64 : i64
          %pv, %ps = scf.if %hasFb -> (i64, i32) {
            %svC = memref.load %curRef[%c0] : memref<1xi64>
            memref.store %z64, %curRef[%c0] : memref<1xi64>
            %fv = func.call @__sig_call_fn(%fbFn) : (i64) -> i64
            memref.store %svC, %curRef[%c0] : memref<1xi64>
            scf.yield %fv, %z32 : i64, i32
          } else {
            scf.yield %z64, %stPend : i64, i32
          }
          scf.yield %pv, %ps, %z64 : i64, i32, i64
        } else {
          %fv2, %fs2, %fe2 = scf.if %isFail -> (i64, i32, i64) {
            %f3Arr = memref.get_global @__rv_fn3 : memref<1024xi64>
            %recFn = memref.load %f3Arr[%idx] : memref<1024xi64>
            %hasRec = arith.cmpi ne, %recFn, %z64 : i64
            %rv, %rs, %re = scf.if %hasRec -> (i64, i32, i64) {
              %svC = memref.load %curRef[%c0] : memref<1xi64>
              memref.store %z64, %curRef[%c0] : memref<1xi64>
              %rcv = func.call @__sig_call_fn1(%recFn, %bodyErr) : (i64, i64) -> i64
              memref.store %svC, %curRef[%c0] : memref<1xi64>
              scf.yield %rcv, %z32, %z64 : i64, i32, i64
            } else {
              scf.yield %z64, %stFail, %bodyErr : i64, i32, i64
            }
            scf.yield %rv, %rs, %re : i64, i32, i64
          } else {
            scf.yield %rawV, %z32, %z64 : i64, i32, i64
          }
          scf.yield %fv2, %fs2, %fe2 : i64, i32, i64
        }
        scf.yield %bv, %bs, %be : i64, i32, i64
      } else {
        scf.yield %rawV, %bodySt, %bodyErr : i64, i32, i64
      }
      %vals = memref.get_global @__rv_val : memref<1024xi64>
      %erArr = memref.get_global @__rv_err : memref<1024xi64>
      %oldV = memref.load %vals[%idx] : memref<1024xi64>
      %oldEr = memref.load %erArr[%idx] : memref<1024xi64>
      %stCur = memref.load %stArr[%idx] : memref<1024xi32>
      %oldStBits = arith.andi %stCur, %stMask : i32
      %ib = arith.andi %stCur, %initBit : i32
      %uninit = arith.cmpi eq, %ib, %z32 : i32
      %valChg = arith.cmpi ne, %nv, %oldV : i64
      %stChg = arith.cmpi ne, %resSt, %oldStBits : i32
      %erChg = arith.cmpi ne, %resErr, %oldEr : i64
      %c01 = arith.ori %uninit, %valChg : i1
      %c23 = arith.ori %stChg, %erChg : i1
      %doCommit = arith.ori %c01, %c23 : i1
      scf.if %doCommit {
        memref.store %nv, %vals[%idx] : memref<1024xi64>
        memref.store %resErr, %erArr[%idx] : memref<1024xi64>
        %vers = memref.get_global @__rv_ver : memref<1024xi64>
        %v0 = memref.load %vers[%idx] : memref<1024xi64>
        %v1 = arith.addi %v0, %c1 : i64
        memref.store %v1, %vers[%idx] : memref<1024xi64>
      }
      %stClr = arith.andi %stCur, %clrFUS : i32
      %stW = arith.ori %stClr, %resSt : i32
      %stDone = arith.ori %stW, %initBit : i32
      memref.store %stDone, %stArr[%idx] : memref<1024xi32>
      %epRef = memref.get_global @__rv_epoch : memref<1xi64>
      %ep = memref.load %epRef[%c0] : memref<1xi64>
      %ep1 = arith.addi %ep, %c1 : i64
      memref.store %ep1, %epRef[%c0] : memref<1xi64>
    }
    func.return
  }
"""

    // @__rv_update_memo(%mid: i64) -- TINY plain-memo fast path (src_cnt==1 inline check, tiny stack frame for W3 16-deep recursion!)
    emit """  func.func private @__rv_update_memo(%mid: i64) {
    %c0 = arith.constant 0 : index
    %z32 = arith.constant 0 : i32
    %kMask = arith.constant 3 : i32
    %kMemo = arith.constant 1 : i32
    %fMask = arith.constant 12 : i32
    %fCheck = arith.constant 4 : i32
    %fDirty = arith.constant 8 : i32
    %dispBit = arith.constant 32 : i32
    %initBit = arith.constant 256 : i32
    %skMask = arith.constant 3584 : i32
    %stMask = arith.constant 12288 : i32
    %clrF = arith.constant -13 : i32
    %clrFU = arith.constant -29 : i32
    %clrFUS = arith.constant -12317 : i32
    %z64 = arith.constant 0 : i64
    %c1 = arith.constant 1 : i64
    %c5 = arith.constant 5 : i64
    %idx = arith.index_cast %mid : i64 to index
    %stArr = memref.get_global @__rv_state : memref<1024xi32>
    %st0 = memref.load %stArr[%idx] : memref<1024xi32>
    %dBit = arith.andi %st0, %dispBit : i32
    %isLive = arith.cmpi eq, %dBit, %z32 : i32
    scf.if %isLive {
      %fr0 = arith.andi %st0, %fMask : i32
      %isCheck = arith.cmpi eq, %fr0, %fCheck : i32
      %runDirty = scf.if %isCheck -> (i1) {
        %scRef = memref.get_global @__rv_src_cnt : memref<1024xi64>
        %cnt = memref.load %scRef[%idx] : memref<1024xi64>
        %isOne = arith.cmpi eq, %cnt, %c1 : i64
        %anyChanged = scf.if %isOne -> (i1) {
          // 1-source fast path (W2, ALL 16 nodes of W3, W5, W7, W8 -- zero loop!)
          %b0 = arith.shli %mid, %c5 : i64
          %b0Idx = arith.index_cast %b0 : i64 to index
          %srcArr = memref.get_global @__rv_src : memref<32768xi64>
          %verArr = memref.get_global @__rv_src_ver : memref<32768xi64>
          %s = memref.load %srcArr[%b0Idx] : memref<32768xi64>
          %seenV = memref.load %verArr[%b0Idx] : memref<32768xi64>
          %sIdx = arith.index_cast %s : i64 to index
          %sst = memref.load %stArr[%sIdx] : memref<1024xi32>
          %sk = arith.andi %sst, %kMask : i32
          %sIsMemo = arith.cmpi eq, %sk, %kMemo : i32
          scf.if %sIsMemo {
            %sfr = arith.andi %sst, %fMask : i32
            %sNeed = arith.cmpi ne, %sfr, %z32 : i32
            scf.if %sNeed {
              func.call @__rv_update_memo(%s) : (i64) -> ()
            }
          }
          %vers = memref.get_global @__rv_ver : memref<1024xi64>
          %curV = memref.load %vers[%sIdx] : memref<1024xi64>
          %diff = arith.cmpi ne, %curV, %seenV : i64
          scf.yield %diff : i1
        } else {
          %hasMany = arith.cmpi sgt, %cnt, %c1 : i64
          %rm = scf.if %hasMany -> (i1) {
            %c = func.call @__rv_check_sources_multi(%mid, %cnt) : (i64, i64) -> i1
            scf.yield %c : i1
          } else {
            %f0 = arith.constant false
            scf.yield %f0 : i1
          }
          scf.yield %rm : i1
        }
        scf.if %anyChanged {
          %stCur = memref.load %stArr[%idx] : memref<1024xi32>
          %stA = arith.andi %stCur, %clrF : i32
          %stD = arith.ori %stA, %fDirty : i32
          memref.store %stD, %stArr[%idx] : memref<1024xi32>
        } else {
          %stCur = memref.load %stArr[%idx] : memref<1024xi32>
          %stC = arith.andi %stCur, %clrF : i32
          memref.store %stC, %stArr[%idx] : memref<1024xi32>
          %epRef = memref.get_global @__rv_epoch : memref<1xi64>
          %ep = memref.load %epRef[%c0] : memref<1xi64>
          %ep1 = arith.addi %ep, %c1 : i64
          memref.store %ep1, %epRef[%c0] : memref<1xi64>
        }
        scf.yield %anyChanged : i1
      } else {
        %isDirty = arith.cmpi eq, %fr0, %fDirty : i32
        scf.yield %isDirty : i1
      }
      scf.if %runDirty {
"""
    if hasExtended then
        emit """        %stD0 = memref.load %stArr[%idx] : memref<1024xi32>
        %subk = arith.andi %stD0, %skMask : i32
        %isExt = arith.cmpi ne, %subk, %z32 : i32
        scf.if %isExt {
          func.call @__rv_update_memo_ext(%mid, %stD0) : (i64, i32) -> ()
        } else {
"""
    emit """        %scopes = memref.get_global @__rv_scope : memref<1024xi64>
        %oldSc = memref.load %scopes[%idx] : memref<1024xi64>
        %hasOldSc = arith.cmpi sgt, %oldSc, %z64 : i64
        scf.if %hasOldSc {
          memref.store %z64, %scopes[%idx] : memref<1024xi64>
          %rcD = func.call @__owner_dispose(%oldSc) : (i64) -> i32
        }
        %lazyOwner = arith.subi %z64, %mid : i64
        %curPosRef = memref.get_global @__rv_src_cur : memref<1024xi64>
        memref.store %z64, %curPosRef[%idx] : memref<1024xi64>
        %curRef = memref.get_global @__rv_current : memref<1xi64>
        %prevCur = memref.load %curRef[%c0] : memref<1xi64>
        %coRef = memref.get_global @__rv_cur_owner : memref<1xi64>
        %prevOwner = memref.load %coRef[%c0] : memref<1xi64>
        memref.store %mid, %curRef[%c0] : memref<1xi64>
        memref.store %lazyOwner, %coRef[%c0] : memref<1xi64>
"""
    if hasExtended then
        emit """        %csRef = memref.get_global @__rv_cur_status : memref<1xi32>
        %ceRef = memref.get_global @__rv_cur_err : memref<1xi64>
        %prevCs = memref.load %csRef[%c0] : memref<1xi32>
        %prevCe = memref.load %ceRef[%c0] : memref<1xi64>
        memref.store %z32, %csRef[%c0] : memref<1xi32>
"""
    emit """        %fns = memref.get_global @__rv_fn : memref<1024xi64>
        %fid = memref.load %fns[%idx] : memref<1024xi64>
        %nv = func.call @__sig_call_fn(%fid) : (i64) -> i64
        memref.store %prevCur, %curRef[%c0] : memref<1xi64>
        memref.store %prevOwner, %coRef[%c0] : memref<1xi64>
"""
    if hasExtended then
        emit """        %bodySt = memref.load %csRef[%c0] : memref<1xi32>
        %bodyErr = memref.load %ceRef[%c0] : memref<1xi64>
        memref.store %prevCs, %csRef[%c0] : memref<1xi32>
        memref.store %prevCe, %ceRef[%c0] : memref<1xi64>
"""
    emit """        %endPos = memref.load %curPosRef[%idx] : memref<1024xi64>
        %scRef2 = memref.get_global @__rv_src_cnt : memref<1024xi64>
        %scNow = memref.load %scRef2[%idx] : memref<1024xi64>
        %needTr = arith.cmpi slt, %endPos, %scNow : i64
        scf.if %needTr {
          func.call @__rv_trim_sources(%mid, %endPos) : (i64, i64) -> ()
        }
        %vals = memref.get_global @__rv_val : memref<1024xi64>
        %oldV = memref.load %vals[%idx] : memref<1024xi64>
        %stCur = memref.load %stArr[%idx] : memref<1024xi32>
        %ib = arith.andi %stCur, %initBit : i32
        %uninit = arith.cmpi eq, %ib, %z32 : i32
        %valChg = arith.cmpi ne, %nv, %oldV : i64
"""
    if not hasExtended then
        emit """        %doCommit = arith.ori %uninit, %valChg : i1
        scf.if %doCommit {
          memref.store %nv, %vals[%idx] : memref<1024xi64>
          %vers = memref.get_global @__rv_ver : memref<1024xi64>
          %v0 = memref.load %vers[%idx] : memref<1024xi64>
          %v1 = arith.addi %v0, %c1 : i64
          memref.store %v1, %vers[%idx] : memref<1024xi64>
        }
        %stClr = arith.andi %stCur, %clrFU : i32
        %stDone = arith.ori %stClr, %initBit : i32
        memref.store %stDone, %stArr[%idx] : memref<1024xi32>
"""
    else
        emit """        %oldStBits = arith.andi %stCur, %stMask : i32
        %bodyReady = arith.cmpi eq, %bodySt, %z32 : i32
        scf.if %bodyReady {
          %stChg = arith.cmpi ne, %oldStBits, %z32 : i32
          %c01 = arith.ori %uninit, %valChg : i1
          %doCommit = arith.ori %c01, %stChg : i1
          scf.if %doCommit {
            memref.store %nv, %vals[%idx] : memref<1024xi64>
            %vers = memref.get_global @__rv_ver : memref<1024xi64>
            %v0 = memref.load %vers[%idx] : memref<1024xi64>
            %v1 = arith.addi %v0, %c1 : i64
            memref.store %v1, %vers[%idx] : memref<1024xi64>
          }
          %stClr = arith.andi %stCur, %clrFUS : i32
          %stDone = arith.ori %stClr, %initBit : i32
          memref.store %stDone, %stArr[%idx] : memref<1024xi32>
        } else {
          %erArr = memref.get_global @__rv_err : memref<1024xi64>
          %oldEr = memref.load %erArr[%idx] : memref<1024xi64>
          %stChg = arith.cmpi ne, %bodySt, %oldStBits : i32
          %erChg = arith.cmpi ne, %bodyErr, %oldEr : i64
          %c01 = arith.ori %uninit, %stChg : i1
          %doCommit = arith.ori %c01, %erChg : i1
          scf.if %doCommit {
            memref.store %nv, %vals[%idx] : memref<1024xi64>
            memref.store %bodyErr, %erArr[%idx] : memref<1024xi64>
            %vers = memref.get_global @__rv_ver : memref<1024xi64>
            %v0 = memref.load %vers[%idx] : memref<1024xi64>
            %v1 = arith.addi %v0, %c1 : i64
            memref.store %v1, %vers[%idx] : memref<1024xi64>
          }
          %stClr = arith.andi %stCur, %clrFUS : i32
          %stW = arith.ori %stClr, %bodySt : i32
          %stDone = arith.ori %stW, %initBit : i32
          memref.store %stDone, %stArr[%idx] : memref<1024xi32>
        }
"""
    emit """        %epRef2 = memref.get_global @__rv_epoch : memref<1xi64>
        %ep2 = memref.load %epRef2[%c0] : memref<1xi64>
        %ep3 = arith.addi %ep2, %c1 : i64
        memref.store %ep3, %epRef2[%c0] : memref<1xi64>
"""
    if hasExtended then
        emit "        }\n"
    emit """      }
    }
    func.return
  }
"""

    // Cold Effect.createOn runner (subkind == 2048) -- keeps plain @__rv_exec_effect tiny!
    if hasExtended then
        emit """  func.func private @__rv_exec_effect_on(%eid: i64) {
    %c0 = arith.constant 0 : index
    %z8 = arith.constant 0 : i8
    %c1_8 = arith.constant 1 : i8
    %z32 = arith.constant 0 : i32
    %inClBit = arith.constant 128 : i32
    %clrInCl = arith.constant -129 : i32
    %z64 = arith.constant 0 : i64
    %c1 = arith.constant 1 : i64
    %idx = arith.index_cast %eid : i64 to index
    %stArr = memref.get_global @__rv_state : memref<1024xi32>
    %curPosRef = memref.get_global @__rv_src_cur : memref<1024xi64>
    memref.store %z64, %curPosRef[%idx] : memref<1024xi64>
    %curRef = memref.get_global @__rv_current : memref<1xi64>
    %prevCur = memref.load %curRef[%c0] : memref<1xi64>
    %csRef = memref.get_global @__rv_cur_status : memref<1xi32>
    %ceRef = memref.get_global @__rv_cur_err : memref<1xi64>
    %prevCs = memref.load %csRef[%c0] : memref<1xi32>
    %prevCe = memref.load %ceRef[%c0] : memref<1xi64>
    memref.store %eid, %curRef[%c0] : memref<1xi64>
    memref.store %z32, %csRef[%c0] : memref<1xi32>
    memref.store %z64, %ceRef[%c0] : memref<1xi64>
    %fns = memref.get_global @__rv_fn : memref<1024xi64>
    %compFn = memref.load %fns[%idx] : memref<1024xi64>
    %keyVal = func.call @__sig_call_fn(%compFn) : (i64) -> i64
    %p1St = memref.load %csRef[%c0] : memref<1xi32>
    memref.store %prevCur, %curRef[%c0] : memref<1xi64>
    memref.store %prevCs, %csRef[%c0] : memref<1xi32>
    memref.store %prevCe, %ceRef[%c0] : memref<1xi64>
    %endPos = memref.load %curPosRef[%idx] : memref<1024xi64>
    %scRef = memref.get_global @__rv_src_cnt : memref<1024xi64>
    %scNow = memref.load %scRef[%idx] : memref<1024xi64>
    %needTr = arith.cmpi slt, %endPos, %scNow : i64
    scf.if %needTr {
      func.call @__rv_trim_sources(%eid, %endPos) : (i64, i64) -> ()
    }
    %isReady = arith.cmpi eq, %p1St, %z32 : i32
    scf.if %isReady {
      %hkArr = memref.get_global @__rv_has_key : memref<1024xi8>
      %lkArr = memref.get_global @__rv_last_key : memref<1024xi64>
      %hk = memref.load %hkArr[%idx] : memref<1024xi8>
      %lk = memref.load %lkArr[%idx] : memref<1024xi64>
      %noKey = arith.cmpi eq, %hk, %z8 : i8
      %neKey = arith.cmpi ne, %lk, %keyVal : i64
      %needAct = arith.ori %noKey, %neKey : i1
      scf.if %needAct {
        memref.store %c1_8, %hkArr[%idx] : memref<1024xi8>
        memref.store %keyVal, %lkArr[%idx] : memref<1024xi64>
        %scopes = memref.get_global @__rv_scope : memref<1024xi64>
        %oldSc = memref.load %scopes[%idx] : memref<1024xi64>
        %hasOldSc = arith.cmpi sgt, %oldSc, %z64 : i64
        scf.if %hasOldSc {
          %stPre = memref.load %stArr[%idx] : memref<1024xi32>
          %stIn = arith.ori %stPre, %inClBit : i32
          memref.store %stIn, %stArr[%idx] : memref<1024xi32>
          memref.store %z64, %scopes[%idx] : memref<1024xi64>
          %rcD = func.call @__owner_dispose(%oldSc) : (i64) -> i32
          %stPost = memref.load %stArr[%idx] : memref<1024xi32>
          %stOut = arith.andi %stPost, %clrInCl : i32
          memref.store %stOut, %stArr[%idx] : memref<1024xi32>
          %epRef = memref.get_global @__rv_epoch : memref<1xi64>
          %epC0 = memref.load %epRef[%c0] : memref<1xi64>
          %epC1 = arith.addi %epC0, %c1 : i64
          memref.store %epC1, %epRef[%c0] : memref<1xi64>
        }
        %lazyOwner = arith.subi %z64, %eid : i64
        %coRef = memref.get_global @__rv_cur_owner : memref<1xi64>
        %prevOwner = memref.load %coRef[%c0] : memref<1xi64>
        %prevC2 = memref.load %curRef[%c0] : memref<1xi64>
        memref.store %lazyOwner, %coRef[%c0] : memref<1xi64>
        memref.store %z64, %curRef[%c0] : memref<1xi64>
        %f2Arr = memref.get_global @__rv_fn2 : memref<1024xi64>
        %actFn = memref.load %f2Arr[%idx] : memref<1024xi64>
        %ar = func.call @__sig_call_fn1(%actFn, %keyVal) : (i64, i64) -> i64
        memref.store %prevOwner, %coRef[%c0] : memref<1xi64>
        memref.store %prevC2, %curRef[%c0] : memref<1xi64>
      }
    }
    func.return
  }
"""

    // @__rv_exec_effect(%eid: i64) -- TINY plain-effect fast path (src_cnt==1 inline check + split EffectOn!)
    emit """  func.func private @__rv_exec_effect(%eid: i64) {
    %c0 = arith.constant 0 : index
    %z32 = arith.constant 0 : i32
    %kMask = arith.constant 3 : i32
    %kMemo = arith.constant 1 : i32
    %fMask = arith.constant 12 : i32
    %fCheck = arith.constant 4 : i32
    %fDirty = arith.constant 8 : i32
    %dispBit = arith.constant 32 : i32
    %inClBit = arith.constant 128 : i32
    %clrInCl = arith.constant -129 : i32
    %clrF = arith.constant -13 : i32
    %skMask = arith.constant 3584 : i32
    %skEffOn = arith.constant 2048 : i32
    %z64 = arith.constant 0 : i64
    %c1 = arith.constant 1 : i64
    %c5 = arith.constant 5 : i64
    %idx = arith.index_cast %eid : i64 to index
    %stArr = memref.get_global @__rv_state : memref<1024xi32>
    %st0 = memref.load %stArr[%idx] : memref<1024xi32>
    %dBit = arith.andi %st0, %dispBit : i32
    %isLive = arith.cmpi eq, %dBit, %z32 : i32
    scf.if %isLive {
      %fr0 = arith.andi %st0, %fMask : i32
      %isCheck = arith.cmpi eq, %fr0, %fCheck : i32
      %runDirty = scf.if %isCheck -> (i1) {
        %scRef = memref.get_global @__rv_src_cnt : memref<1024xi64>
        %cnt = memref.load %scRef[%idx] : memref<1024xi64>
        %isOne = arith.cmpi eq, %cnt, %c1 : i64
        %anyChanged = scf.if %isOne -> (i1) {
          %b0 = arith.shli %eid, %c5 : i64
          %b0Idx = arith.index_cast %b0 : i64 to index
          %srcArr = memref.get_global @__rv_src : memref<32768xi64>
          %verArr = memref.get_global @__rv_src_ver : memref<32768xi64>
          %s = memref.load %srcArr[%b0Idx] : memref<32768xi64>
          %seenV = memref.load %verArr[%b0Idx] : memref<32768xi64>
          %sIdx = arith.index_cast %s : i64 to index
          %sst = memref.load %stArr[%sIdx] : memref<1024xi32>
          %sk = arith.andi %sst, %kMask : i32
          %sIsMemo = arith.cmpi eq, %sk, %kMemo : i32
          scf.if %sIsMemo {
            %sfr = arith.andi %sst, %fMask : i32
            %sNeed = arith.cmpi ne, %sfr, %z32 : i32
            scf.if %sNeed {
              func.call @__rv_update_memo(%s) : (i64) -> ()
            }
          }
          %vers = memref.get_global @__rv_ver : memref<1024xi64>
          %curV = memref.load %vers[%sIdx] : memref<1024xi64>
          %diff = arith.cmpi ne, %curV, %seenV : i64
          scf.yield %diff : i1
        } else {
          %hasMany = arith.cmpi sgt, %cnt, %c1 : i64
          %rm = scf.if %hasMany -> (i1) {
            %c = func.call @__rv_check_sources_multi(%eid, %cnt) : (i64, i64) -> i1
            scf.yield %c : i1
          } else {
            %f0 = arith.constant false
            scf.yield %f0 : i1
          }
          scf.yield %rm : i1
        }
        scf.if %anyChanged {
          %stCur = memref.load %stArr[%idx] : memref<1024xi32>
          %stA = arith.andi %stCur, %clrF : i32
          %stD = arith.ori %stA, %fDirty : i32
          memref.store %stD, %stArr[%idx] : memref<1024xi32>
        } else {
          %stCur = memref.load %stArr[%idx] : memref<1024xi32>
          %stC = arith.andi %stCur, %clrF : i32
          memref.store %stC, %stArr[%idx] : memref<1024xi32>
          %epRef = memref.get_global @__rv_epoch : memref<1xi64>
          %ep = memref.load %epRef[%c0] : memref<1xi64>
          %ep1 = arith.addi %ep, %c1 : i64
          memref.store %ep1, %epRef[%c0] : memref<1xi64>
        }
        scf.yield %anyChanged : i1
      } else {
        %isDirty = arith.cmpi eq, %fr0, %fDirty : i32
        scf.yield %isDirty : i1
      }
      scf.if %runDirty {
        %stNow = memref.load %stArr[%idx] : memref<1024xi32>
        %stClean = arith.andi %stNow, %clrF : i32
        memref.store %stClean, %stArr[%idx] : memref<1024xi32>
        %epRef0 = memref.get_global @__rv_epoch : memref<1xi64>
        %ep0 = memref.load %epRef0[%c0] : memref<1xi64>
        %ep0n = arith.addi %ep0, %c1 : i64
        memref.store %ep0n, %epRef0[%c0] : memref<1xi64>
"""
    if hasExtended then
        emit """        %subk = arith.andi %stNow, %skMask : i32
        %isEffOn = arith.cmpi eq, %subk, %skEffOn : i32
        scf.if %isEffOn {
          func.call @__rv_exec_effect_on(%eid) : (i64) -> ()
        } else {
"""
    emit """        %scopes = memref.get_global @__rv_scope : memref<1024xi64>
        %oldSc = memref.load %scopes[%idx] : memref<1024xi64>
        %hasOldSc = arith.cmpi sgt, %oldSc, %z64 : i64
        scf.if %hasOldSc {
          %stPre = memref.load %stArr[%idx] : memref<1024xi32>
          %stIn = arith.ori %stPre, %inClBit : i32
          memref.store %stIn, %stArr[%idx] : memref<1024xi32>
          memref.store %z64, %scopes[%idx] : memref<1024xi64>
          %rcD = func.call @__owner_dispose(%oldSc) : (i64) -> i32
          %stPost = memref.load %stArr[%idx] : memref<1024xi32>
          %stOut = arith.andi %stPost, %clrInCl : i32
          memref.store %stOut, %stArr[%idx] : memref<1024xi32>
          %epC0 = memref.load %epRef0[%c0] : memref<1xi64>
          %epC1 = arith.addi %epC0, %c1 : i64
          memref.store %epC1, %epRef0[%c0] : memref<1xi64>
        }
        %lazyOwner = arith.subi %z64, %eid : i64
        %curPosRef = memref.get_global @__rv_src_cur : memref<1024xi64>
        memref.store %z64, %curPosRef[%idx] : memref<1024xi64>
        %curRef = memref.get_global @__rv_current : memref<1xi64>
        %prevCur = memref.load %curRef[%c0] : memref<1xi64>
        %coRef = memref.get_global @__rv_cur_owner : memref<1xi64>
        %prevOwner = memref.load %coRef[%c0] : memref<1xi64>
        memref.store %eid, %curRef[%c0] : memref<1xi64>
        memref.store %lazyOwner, %coRef[%c0] : memref<1xi64>
        %fns = memref.get_global @__rv_fn : memref<1024xi64>
        %fid = memref.load %fns[%idx] : memref<1024xi64>
"""
    if hasExtended then
        emit """        %skCl = arith.constant 3072 : i32
        %skStSub = arith.constant 3584 : i32
        %isStSub = arith.cmpi eq, %subk, %skStSub : i32
        scf.if %isStSub {
          %sv = func.call @__sig_get(%fid) : (i64) -> i64
          memref.store %z64, %curRef[%c0] : memref<1xi64>
          %fn2s = memref.get_global @__rv_fn2 : memref<1024xi64>
          %actF = memref.load %fn2s[%idx] : memref<1024xi64>
          %ar = func.call @__sig_call_fn1(%actF, %sv) : (i64, i64) -> i64
        } else {
          %r = func.call @__sig_call_fn(%fid) : (i64) -> i64
          %isCl = arith.cmpi eq, %subk, %skCl : i32
          scf.if %isCl {
            %hasCl = arith.cmpi ne, %r, %z64 : i64
            scf.if %hasCl {
              %rcCl = func.call @__on_cleanup(%r) : (i64) -> i32
            }
          }
        }
"""
    else
        emit """        %r = func.call @__sig_call_fn(%fid) : (i64) -> i64
"""
    emit """        memref.store %prevCur, %curRef[%c0] : memref<1xi64>
        memref.store %prevOwner, %coRef[%c0] : memref<1xi64>
        %endPos = memref.load %curPosRef[%idx] : memref<1024xi64>
        %scRef2 = memref.get_global @__rv_src_cnt : memref<1024xi64>
        %scNow = memref.load %scRef2[%idx] : memref<1024xi64>
        %needTr = arith.cmpi slt, %endPos, %scNow : i64
        scf.if %needTr {
          func.call @__rv_trim_sources(%eid, %endPos) : (i64, i64) -> ()
        }
"""
    if hasExtended then
        emit "        }\n"
    emit """      }
    }
    func.return
  }
"""

    // --- Core Public Lowered Primitives ---

    // @__sig_create(%init: i64) -> i64 (initState = 256: KindSignal|Clean|Initialized)
    emit """  func.func private @__sig_create(%init: i64) -> i64 {
    %c0 = arith.constant 0 : index
    %stInit = arith.constant 256 : i32
    %z64 = arith.constant 0 : i64
    %sid = func.call @__rv_alloc_node(%stInit, %init, %z64) : (i32, i64, i64) -> i64
    %coRef = memref.get_global @__rv_cur_owner : memref<1xi64>
    %co = memref.load %coRef[%c0] : memref<1xi64>
    %hasCo = arith.cmpi ne, %co, %z64 : i64
    scf.if %hasCo {
      %oid = func.call @__rv_ensure_cur_owner() : () -> i64
      func.call @__rv_owner_add_child(%oid, %sid) : (i64, i64) -> ()
    }
    func.return %sid : i64
  }
"""

    // @__sig_get(%sid: i64) -> i64 -- ZERO @__rv_untracked, ZERO self-check, ZERO nested calls on steady-state read!
    emit """  func.func private @__sig_get(%sid: i64) -> i64 {
    %c0 = arith.constant 0 : index
    %z64 = arith.constant 0 : i64
    %c1 = arith.constant 1 : i64
    %idx = arith.index_cast %sid : i64 to index
"""
    emitInlineTrack "%sid" "%idx" true
    if hasExtended then
        emit """    %z32 = arith.constant 0 : i32
    %stMask = arith.constant 12288 : i32
    %stArr = memref.get_global @__rv_state : memref<1024xi32>
    %ns = memref.load %stArr[%idx] : memref<1024xi32>
    %sBits = arith.andi %ns, %stMask : i32
    %isUnr = arith.cmpi ne, %sBits, %z32 : i32
    scf.if %isUnr {
      func.call @__rv_absorb_status(%sid) : (i64) -> ()
    }
"""
    emit """    %vals = memref.get_global @__rv_val : memref<1024xi64>
    %v = memref.load %vals[%idx] : memref<1024xi64>
    func.return %v : i64
  }
"""

    // @__sig_set(%sid: i64, %nv: i64) -> i32
    emit """  func.func private @__sig_set(%sid: i64, %nv: i64) -> i32 {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : i64
    %idx = arith.index_cast %sid : i64 to index
    %vals = memref.get_global @__rv_val : memref<1024xi64>
    %old = memref.load %vals[%idx] : memref<1024xi64>
    %changed = arith.cmpi ne, %old, %nv : i64
    scf.if %changed {
      memref.store %nv, %vals[%idx] : memref<1024xi64>
      %epRef = memref.get_global @__rv_epoch : memref<1xi64>
      %ep = memref.load %epRef[%c0] : memref<1xi64>
      %stamps = memref.get_global @__rv_stamp : memref<1024xi64>
      %st = memref.load %stamps[%idx] : memref<1024xi64>
      %skipAll = arith.cmpi eq, %st, %ep : i64
      scf.if %skipAll {
        %vers = memref.get_global @__rv_ver : memref<1024xi64>
        %v0 = memref.load %vers[%idx] : memref<1024xi64>
        %v1 = arith.addi %v0, %c1 : i64
        memref.store %v1, %vers[%idx] : memref<1024xi64>
      } else {
        func.call @__rv_notify_and_flush(%sid) : (i64) -> ()
      }
    }
    %z32 = arith.constant 0 : i32
    func.return %z32 : i32
  }
"""

    // @__memo_create(%fid: i64) -> i64 (initState = 9: KindMemo|Dirty)
    emit """  func.func private @__memo_create(%fid: i64) -> i64 {
    %stInit = arith.constant 9 : i32
    %z64 = arith.constant 0 : i64
    %mid = func.call @__rv_alloc_node(%stInit, %z64, %fid) : (i32, i64, i64) -> i64
    %oid = func.call @__rv_ensure_cur_owner() : () -> i64
    func.call @__rv_owner_add_child(%oid, %mid) : (i64, i64) -> ()
    func.return %mid : i64
  }
"""

    // @__memo_get(%mid: i64) -> i64 -- Single packed (Fresh|Status) mask check + flattened O(1) track!
    emit """  func.func private @__memo_get(%mid: i64) -> i64 {
    %c0 = arith.constant 0 : index
    %z32 = arith.constant 0 : i32
    %z64 = arith.constant 0 : i64
    %c1 = arith.constant 1 : i64
    %idx = arith.index_cast %mid : i64 to index
    %stArr = memref.get_global @__rv_state : memref<1024xi32>
    %ns = memref.load %stArr[%idx] : memref<1024xi32>
"""
    if not hasExtended then
        emit """    %fMask = arith.constant 12 : i32
    %fr = arith.andi %ns, %fMask : i32
    %needUpd = arith.cmpi ne, %fr, %z32 : i32
    scf.if %needUpd {
      func.call @__rv_update_memo(%mid) : (i64) -> ()
    }
"""
    else
        emit """    %fsMask = arith.constant 12300 : i32
    %fs = arith.andi %ns, %fsMask : i32
    %notCleanReady = arith.cmpi ne, %fs, %z32 : i32
    scf.if %notCleanReady {
      %fMask = arith.constant 12 : i32
      %fr = arith.andi %ns, %fMask : i32
      %needUpd = arith.cmpi ne, %fr, %z32 : i32
      scf.if %needUpd {
        func.call @__rv_update_memo(%mid) : (i64) -> ()
      }
      %stMask = arith.constant 12288 : i32
      %ns2 = memref.load %stArr[%idx] : memref<1024xi32>
      %sBits = arith.andi %ns2, %stMask : i32
      %isUnr = arith.cmpi ne, %sBits, %z32 : i32
      scf.if %isUnr {
        func.call @__rv_absorb_status(%mid) : (i64) -> ()
      }
    }
"""
    emitInlineTrack "%mid" "%idx" false
    emit """    %vals = memref.get_global @__rv_val : memref<1024xi64>
    %v = memref.load %vals[%idx] : memref<1024xi64>
    func.return %v : i64
  }
"""

    // @__eff_create(%fid: i64) -> i64 (initState = 10: KindEffect|Dirty)
    emit """  func.func private @__eff_create(%fid: i64) -> i64 {
    %c0 = arith.constant 0 : index
    %stInit = arith.constant 10 : i32
    %z64 = arith.constant 0 : i64
    %c1 = arith.constant 1 : i64
    %eid = func.call @__rv_alloc_node(%stInit, %z64, %fid) : (i32, i64, i64) -> i64
    %epRef = memref.get_global @__rv_epoch : memref<1xi64>
    %ep = memref.load %epRef[%c0] : memref<1xi64>
    %ep1 = arith.addi %ep, %c1 : i64
    memref.store %ep1, %epRef[%c0] : memref<1xi64>
    %oid = func.call @__rv_ensure_cur_owner() : () -> i64
    func.call @__rv_owner_add_child(%oid, %eid) : (i64, i64) -> ()
    func.call @__rv_exec_effect(%eid) : (i64) -> ()
    func.return %eid : i64
  }
"""

    // @__batch_run(%fid: i64) -> i32
    emit """  func.func private @__batch_run(%fid: i64) -> i32 {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : i64
    %z64 = arith.constant 0 : i64
    %bRef = memref.get_global @__rv_batch_depth : memref<1xi64>
    %bd = memref.load %bRef[%c0] : memref<1xi64>
    %bd1 = arith.addi %bd, %c1 : i64
    memref.store %bd1, %bRef[%c0] : memref<1xi64>
    %r = func.call @__sig_call_fn(%fid) : (i64) -> i64
    %bd2 = memref.load %bRef[%c0] : memref<1xi64>
    %bdNext = arith.subi %bd2, %c1 : i64
    memref.store %bdNext, %bRef[%c0] : memref<1xi64>
    %doFlush = arith.cmpi eq, %bdNext, %z64 : i64
    scf.if %doFlush {
      %qtRef = memref.get_global @__rv_q_tail : memref<1xi64>
      %qt = memref.load %qtRef[%c0] : memref<1xi64>
      %hasQ = arith.cmpi sgt, %qt, %z64 : i64
      scf.if %hasQ {
        func.call @__rv_flush() : () -> ()
      }
    }
    %z32 = arith.constant 0 : i32
    func.return %z32 : i32
  }
"""

    // @__untrack_run(%fid: i64) -> i64 -- Saves/zeros @__rv_current
    emit """  func.func private @__untrack_run(%fid: i64) -> i64 {
    %c0 = arith.constant 0 : index
    %z64 = arith.constant 0 : i64
    %curRef = memref.get_global @__rv_current : memref<1xi64>
    %prev = memref.load %curRef[%c0] : memref<1xi64>
    memref.store %z64, %curRef[%c0] : memref<1xi64>
    %r = func.call @__sig_call_fn(%fid) : (i64) -> i64
    memref.store %prev, %curRef[%c0] : memref<1xi64>
    func.return %r : i64
  }
"""

    // @__root_create(%fid: i64, %hMark: i64, %heapMark: i64) -> i64
    emit """  func.func private @__root_create(%fid: i64, %hMark: i64, %heapMark: i64) -> i64 {
    %c0 = arith.constant 0 : index
    %z64 = arith.constant 0 : i64
    %c1 = arith.constant 1 : i64
    %root = func.call @__rv_alloc_owner() : () -> i64
    %coRef = memref.get_global @__rv_cur_owner : memref<1xi64>
    %prevOwner = memref.load %coRef[%c0] : memref<1xi64>
    %curRef = memref.get_global @__rv_current : memref<1xi64>
    %prevCur = memref.load %curRef[%c0] : memref<1xi64>
    %lrRef = memref.get_global @__rv_live_roots : memref<1xi64>
    %prevRoots = memref.atomic_rmw addi %c1, %lrRef[%c0] : (i64, memref<1xi64>) -> i64
    %noPrevRoot = arith.cmpi eq, %prevRoots, %z64 : i64
    %noPrevOwner = arith.cmpi eq, %prevOwner, %z64 : i64
    %recMark = arith.andi %noPrevRoot, %noPrevOwner : i1
    %rIdx = arith.index_cast %root : i64 to index
    %hmArr = memref.get_global @__rv_owner_hmark : memref<256xi64>
    memref.store %c1, %hmArr[%rIdx] : memref<256xi64>
    scf.if %recMark {
      %bhRef = memref.get_global @__rv_base_hmark : memref<1xi64>
      %ignBh = memref.atomic_rmw assign %hMark, %bhRef[%c0] : (i64, memref<1xi64>) -> i64
      %bhmRef = memref.get_global @__rv_base_heap_mark : memref<1xi64>
      %ignBhm = memref.atomic_rmw assign %heapMark, %bhmRef[%c0] : (i64, memref<1xi64>) -> i64
    }
    memref.store %root, %coRef[%c0] : memref<1xi64>
    memref.store %z64, %curRef[%c0] : memref<1xi64>
    %r = func.call @__sig_call_fn(%fid) : (i64) -> i64
    memref.store %prevOwner, %coRef[%c0] : memref<1xi64>
    memref.store %prevCur, %curRef[%c0] : memref<1xi64>
    func.return %root : i64
  }
"""

    // @__rv_get(%id: i64) -> i64 -- Kind-dispatching read for unified Incremental<'T>/Memo<'T>/Signal<'T>/Store<'T>
    emit """  func.func private @__rv_get(%id: i64) -> i64 {
    %kMask = arith.constant 3 : i32
    %kMemo = arith.constant 1 : i32
    %idx = arith.index_cast %id : i64 to index
    %stArr = memref.get_global @__rv_state : memref<1024xi32>
    %ns = memref.load %stArr[%idx] : memref<1024xi32>
    %k = arith.andi %ns, %kMask : i32
    %isMemo = arith.cmpi eq, %k, %kMemo : i32
    %v = scf.if %isMemo -> (i64) {
      %mv = func.call @__memo_get(%id) : (i64) -> i64
      scf.yield %mv : i64
    } else {
      %sv = func.call @__sig_get(%id) : (i64) -> i64
      scf.yield %sv : i64
    }
    func.return %v : i64
  }
"""

    // @__eff_detach(%eid: i64) -> i32 -- Detaches & disposes an effect (runs cleanups LIFO)
    emit """  func.func private @__eff_detach(%eid: i64) -> i32 {
    func.call @__rv_dispose_node(%eid) : (i64) -> ()
    %z32 = arith.constant 0 : i32
    func.return %z32 : i32
  }
"""

    // --- Extended Public Lowered Primitives ---
    if hasExtended then
        emit """  func.func private @__sig_update(%sid: i64, %fid: i64) -> i32 {
    %idx = arith.index_cast %sid : i64 to index
    %vals = memref.get_global @__rv_val : memref<1024xi64>
    %old = memref.load %vals[%idx] : memref<1024xi64>
    %nv = func.call @__sig_call_fn1(%fid, %old) : (i64, i64) -> i64
    %rc = func.call @__sig_set(%sid, %nv) : (i64, i64) -> i32
    func.return %rc : i32
  }
  func.func private @__eff_create_with_cleanup(%fid: i64) -> i64 {
    %c0 = arith.constant 0 : index
    %stInit = arith.constant 3082 : i32
    %z64 = arith.constant 0 : i64
    %c1 = arith.constant 1 : i64
    %eid = func.call @__rv_alloc_node(%stInit, %z64, %fid) : (i32, i64, i64) -> i64
    %epRef = memref.get_global @__rv_epoch : memref<1xi64>
    %ep = memref.load %epRef[%c0] : memref<1xi64>
    %ep1 = arith.addi %ep, %c1 : i64
    memref.store %ep1, %epRef[%c0] : memref<1xi64>
    %oid = func.call @__rv_ensure_cur_owner() : () -> i64
    func.call @__rv_owner_add_child(%oid, %eid) : (i64, i64) -> ()
    func.call @__rv_exec_effect(%eid) : (i64) -> ()
    func.return %eid : i64
  }
  func.func private @__store_subscribe(%sid: i64, %actFn: i64) -> i64 {
    %c0 = arith.constant 0 : index
    %stInit = arith.constant 3594 : i32
    %z64 = arith.constant 0 : i64
    %c1 = arith.constant 1 : i64
    %eid = func.call @__rv_alloc_node(%stInit, %z64, %sid) : (i32, i64, i64) -> i64
    %idx = arith.index_cast %eid : i64 to index
    %fn2s = memref.get_global @__rv_fn2 : memref<1024xi64>
    memref.store %actFn, %fn2s[%idx] : memref<1024xi64>
    %epRef = memref.get_global @__rv_epoch : memref<1xi64>
    %ep = memref.load %epRef[%c0] : memref<1xi64>
    %ep1 = arith.addi %ep, %c1 : i64
    memref.store %ep1, %epRef[%c0] : memref<1xi64>
    %oid = func.call @__rv_ensure_cur_owner() : () -> i64
    func.call @__rv_owner_add_child(%oid, %eid) : (i64, i64) -> ()
    func.call @__rv_exec_effect(%eid) : (i64) -> ()
    func.return %eid : i64
  }
  func.func private @__async_create() -> i64 {
    %stInit = arith.constant 4864 : i32
    %z64 = arith.constant 0 : i64
    %sid = func.call @__rv_alloc_node(%stInit, %z64, %z64) : (i32, i64, i64) -> i64
    func.return %sid : i64
  }
  func.func private @__async_set_pending(%sid: i64) -> i32 {
    %stMask = arith.constant 12288 : i32
    %stPend = arith.constant 4096 : i32
    %clrSt = arith.constant -12289 : i32
    %z64 = arith.constant 0 : i64
    %idx = arith.index_cast %sid : i64 to index
    %stArr = memref.get_global @__rv_state : memref<1024xi32>
    %ns = memref.load %stArr[%idx] : memref<1024xi32>
    %oldSt = arith.andi %ns, %stMask : i32
    %chg = arith.cmpi ne, %oldSt, %stPend : i32
    scf.if %chg {
      %ns0 = arith.andi %ns, %clrSt : i32
      %ns1 = arith.ori %ns0, %stPend : i32
      memref.store %ns1, %stArr[%idx] : memref<1024xi32>
      %erArr = memref.get_global @__rv_err : memref<1024xi64>
      memref.store %z64, %erArr[%idx] : memref<1024xi64>
      func.call @__rv_notify_and_flush(%sid) : (i64) -> ()
    }
    %z32 = arith.constant 0 : i32
    func.return %z32 : i32
  }
  func.func private @__async_set_ready(%sid: i64, %nv: i64) -> i32 {
    %z32 = arith.constant 0 : i32
    %stMask = arith.constant 12288 : i32
    %clrSt = arith.constant -12289 : i32
    %z64 = arith.constant 0 : i64
    %idx = arith.index_cast %sid : i64 to index
    %stArr = memref.get_global @__rv_state : memref<1024xi32>
    %vals = memref.get_global @__rv_val : memref<1024xi64>
    %ns = memref.load %stArr[%idx] : memref<1024xi32>
    %oldSt = arith.andi %ns, %stMask : i32
    %oldV = memref.load %vals[%idx] : memref<1024xi64>
    %stChg = arith.cmpi ne, %oldSt, %z32 : i32
    %vChg = arith.cmpi ne, %oldV, %nv : i64
    %chg = arith.ori %stChg, %vChg : i1
    scf.if %chg {
      %ns1 = arith.andi %ns, %clrSt : i32
      memref.store %ns1, %stArr[%idx] : memref<1024xi32>
      memref.store %nv, %vals[%idx] : memref<1024xi64>
      %erArr = memref.get_global @__rv_err : memref<1024xi64>
      memref.store %z64, %erArr[%idx] : memref<1024xi64>
      func.call @__rv_notify_and_flush(%sid) : (i64) -> ()
    }
    func.return %z32 : i32
  }
  func.func private @__async_set_failed(%sid: i64, %errCode: i64) -> i32 {
    %stMask = arith.constant 12288 : i32
    %stFail = arith.constant 8192 : i32
    %clrSt = arith.constant -12289 : i32
    %idx = arith.index_cast %sid : i64 to index
    %stArr = memref.get_global @__rv_state : memref<1024xi32>
    %erArr = memref.get_global @__rv_err : memref<1024xi64>
    %ns = memref.load %stArr[%idx] : memref<1024xi32>
    %oldSt = arith.andi %ns, %stMask : i32
    %oldEr = memref.load %erArr[%idx] : memref<1024xi64>
    %stChg = arith.cmpi ne, %oldSt, %stFail : i32
    %eChg = arith.cmpi ne, %oldEr, %errCode : i64
    %chg = arith.ori %stChg, %eChg : i1
    scf.if %chg {
      %ns0 = arith.andi %ns, %clrSt : i32
      %ns1 = arith.ori %ns0, %stFail : i32
      memref.store %ns1, %stArr[%idx] : memref<1024xi32>
      memref.store %errCode, %erArr[%idx] : memref<1024xi64>
      func.call @__rv_notify_and_flush(%sid) : (i64) -> ()
    }
    %z32 = arith.constant 0 : i32
    func.return %z32 : i32
  }
  func.func private @__boundary_create(%bodyFn: i64, %fbFn: i64, %recFn: i64) -> i64 {
    %stInit = arith.constant 1033 : i32
    %z64 = arith.constant 0 : i64
    %bid = func.call @__rv_alloc_node(%stInit, %z64, %bodyFn) : (i32, i64, i64) -> i64
    %idx = arith.index_cast %bid : i64 to index
    %f2Arr = memref.get_global @__rv_fn2 : memref<1024xi64>
    memref.store %fbFn, %f2Arr[%idx] : memref<1024xi64>
    %f3Arr = memref.get_global @__rv_fn3 : memref<1024xi64>
    memref.store %recFn, %f3Arr[%idx] : memref<1024xi64>
    %oid = func.call @__rv_ensure_cur_owner() : () -> i64
    func.call @__rv_owner_add_child(%oid, %bid) : (i64, i64) -> ()
    func.return %bid : i64
  }
  func.func private @__memo_on_create(%readFn: i64, %compFn: i64) -> i64 {
    %stInit = arith.constant 1545 : i32
    %z64 = arith.constant 0 : i64
    %mid = func.call @__rv_alloc_node(%stInit, %z64, %readFn) : (i32, i64, i64) -> i64
    %idx = arith.index_cast %mid : i64 to index
    %f2Arr = memref.get_global @__rv_fn2 : memref<1024xi64>
    memref.store %compFn, %f2Arr[%idx] : memref<1024xi64>
    %oid = func.call @__rv_ensure_cur_owner() : () -> i64
    func.call @__rv_owner_add_child(%oid, %mid) : (i64, i64) -> ()
    func.return %mid : i64
  }
  func.func private @__eff_on_create(%compFn: i64, %actFn: i64) -> i64 {
    %c0 = arith.constant 0 : index
    %stInit = arith.constant 2058 : i32
    %z64 = arith.constant 0 : i64
    %c1 = arith.constant 1 : i64
    %eid = func.call @__rv_alloc_node(%stInit, %z64, %compFn) : (i32, i64, i64) -> i64
    %idx = arith.index_cast %eid : i64 to index
    %f2Arr = memref.get_global @__rv_fn2 : memref<1024xi64>
    memref.store %actFn, %f2Arr[%idx] : memref<1024xi64>
    %epRef = memref.get_global @__rv_epoch : memref<1xi64>
    %ep = memref.load %epRef[%c0] : memref<1xi64>
    %ep1 = arith.addi %ep, %c1 : i64
    memref.store %ep1, %epRef[%c0] : memref<1xi64>
    %oid = func.call @__rv_ensure_cur_owner() : () -> i64
    func.call @__rv_owner_add_child(%oid, %eid) : (i64, i64) -> ()
    func.call @__rv_exec_effect(%eid) : (i64) -> ()
    func.return %eid : i64
  }
"""
        // O(1) Intrusive Doubly-Linked LRU Helpers on 1D flat memrefs (stride 64)
        emit """  func.func private @__mt_lru_unlink(%tid: i64, %si: i64) {
    %z64 = arith.constant 0 : i64
    %c6 = arith.constant 6 : i64
    %neg1 = arith.constant -1 : i64
    %tIdx = arith.index_cast %tid : i64 to index
    %tBase = arith.shli %tid, %c6 : i64
    %fSlot = arith.addi %tBase, %si : i64
    %fIdx = arith.index_cast %fSlot : i64 to index
    %prevArr = memref.get_global @__rv_mt_prev : memref<2048xi64>
    %nextArr = memref.get_global @__rv_mt_next : memref<2048xi64>
    %hArr = memref.get_global @__rv_mt_head : memref<32xi64>
    %tArr = memref.get_global @__rv_mt_tail : memref<32xi64>
    %p = memref.load %prevArr[%fIdx] : memref<2048xi64>
    %n = memref.load %nextArr[%fIdx] : memref<2048xi64>
    %hasP = arith.cmpi sge, %p, %z64 : i64
    scf.if %hasP {
      %fp = arith.addi %tBase, %p : i64
      %fpIdx = arith.index_cast %fp : i64 to index
      memref.store %n, %nextArr[%fpIdx] : memref<2048xi64>
    } else {
      memref.store %n, %hArr[%tIdx] : memref<32xi64>
    }
    %hasN = arith.cmpi sge, %n, %z64 : i64
    scf.if %hasN {
      %fn = arith.addi %tBase, %n : i64
      %fnIdx = arith.index_cast %fn : i64 to index
      memref.store %p, %prevArr[%fnIdx] : memref<2048xi64>
    } else {
      memref.store %p, %tArr[%tIdx] : memref<32xi64>
    }
    memref.store %neg1, %prevArr[%fIdx] : memref<2048xi64>
    memref.store %neg1, %nextArr[%fIdx] : memref<2048xi64>
    func.return
  }
  func.func private @__mt_lru_push_head(%tid: i64, %si: i64) {
    %z64 = arith.constant 0 : i64
    %c6 = arith.constant 6 : i64
    %neg1 = arith.constant -1 : i64
    %tIdx = arith.index_cast %tid : i64 to index
    %tBase = arith.shli %tid, %c6 : i64
    %fSlot = arith.addi %tBase, %si : i64
    %fIdx = arith.index_cast %fSlot : i64 to index
    %prevArr = memref.get_global @__rv_mt_prev : memref<2048xi64>
    %nextArr = memref.get_global @__rv_mt_next : memref<2048xi64>
    %hArr = memref.get_global @__rv_mt_head : memref<32xi64>
    %tArr = memref.get_global @__rv_mt_tail : memref<32xi64>
    %oldH = memref.load %hArr[%tIdx] : memref<32xi64>
    memref.store %neg1, %prevArr[%fIdx] : memref<2048xi64>
    memref.store %oldH, %nextArr[%fIdx] : memref<2048xi64>
    %hasH = arith.cmpi sge, %oldH, %z64 : i64
    scf.if %hasH {
      %fh = arith.addi %tBase, %oldH : i64
      %fhIdx = arith.index_cast %fh : i64 to index
      memref.store %si, %prevArr[%fhIdx] : memref<2048xi64>
    } else {
      memref.store %si, %tArr[%tIdx] : memref<32xi64>
    }
    memref.store %si, %hArr[%tIdx] : memref<32xi64>
    func.return
  }
  // @__mt_trim_lru(%tid: i64, %keepSlot: i64) -- Evicts LRU tail payloads to Dormant (used=2) without node churn!
  func.func private @__mt_trim_lru(%tid: i64, %keepSlot: i64) {
    %c2_8 = arith.constant 2 : i8
    %z64 = arith.constant 0 : i64
    %c1 = arith.constant 1 : i64
    %c6 = arith.constant 6 : i64
    %neg1 = arith.constant -1 : i64
    %tIdx = arith.index_cast %tid : i64 to index
    %tBase = arith.shli %tid, %c6 : i64
    %capArr = memref.get_global @__rv_mt_cap : memref<32xi64>
    %cap = memref.load %capArr[%tIdx] : memref<32xi64>
    %rcArr = memref.get_global @__rv_mt_res_cnt : memref<32xi64>
    %tArr = memref.get_global @__rv_mt_tail : memref<32xi64>
    %prevArr = memref.get_global @__rv_mt_prev : memref<2048xi64>
    %usedArr = memref.get_global @__rv_mt_slot_used : memref<2048xi8>
    %hasCap = arith.cmpi sgt, %cap, %z64 : i64
    scf.if %hasCap {
      %evDone = scf.while (%iter = %z64) : (i64) -> (i64) {
        %rcNow = memref.load %rcArr[%tIdx] : memref<32xi64>
        %over = arith.cmpi sgt, %rcNow, %cap : i64
        scf.condition(%over) %iter : i64
      } do {
      ^bb0(%curIt: i64):
        %tail0 = memref.load %tArr[%tIdx] : memref<32xi64>
        %isCur = arith.cmpi eq, %tail0, %keepSlot : i64
        %vic = scf.if %isCur -> (i64) {
          %hasT0 = arith.cmpi sge, %tail0, %z64 : i64
          %pT = scf.if %hasT0 -> (i64) {
            %ft0 = arith.addi %tBase, %tail0 : i64
            %ft0Idx = arith.index_cast %ft0 : i64 to index
            %p = memref.load %prevArr[%ft0Idx] : memref<2048xi64>
            scf.yield %p : i64
          } else {
            scf.yield %neg1 : i64
          }
          scf.yield %pT : i64
        } else {
          scf.yield %tail0 : i64
        }
        %foundVic = arith.cmpi sge, %vic, %z64 : i64
        scf.if %foundVic {
          func.call @__mt_lru_unlink(%tid, %vic) : (i64, i64) -> ()
          %fv = arith.addi %tBase, %vic : i64
          %fvIdx = arith.index_cast %fv : i64 to index
          // Keep slot alive as Dormant/Evicted (2) -- preserves reactive edges & eliminates node churn!
          memref.store %c2_8, %usedArr[%fvIdx] : memref<2048xi8>
          %rc0 = memref.load %rcArr[%tIdx] : memref<32xi64>
          %rc1 = arith.subi %rc0, %c1 : i64
          memref.store %rc1, %rcArr[%tIdx] : memref<32xi64>
        } else {
          memref.store %cap, %rcArr[%tIdx] : memref<32xi64>
        }
        %ni = arith.addi %curIt, %c1 : i64
        scf.yield %ni : i64
      }
    }
    func.return
  }
  func.func private @__mt_create(%maxEntries: i64, %compFn: i64) -> i64 {
    %c0 = arith.constant 0 : index
    %c1i = arith.constant 1 : index
    %c64i = arith.constant 64 : index
    %z8 = arith.constant 0 : i8
    %stSent = arith.constant 2816 : i32
    %z64 = arith.constant 0 : i64
    %c1 = arith.constant 1 : i64
    %c6 = arith.constant 6 : i64
    %neg1 = arith.constant -1 : i64
    %c32 = arith.constant 32 : i64
    %topRef = memref.get_global @__rv_mt_top : memref<1xi64>
    %tid = memref.atomic_rmw addi %c1, %topRef[%c0] : (i64, memref<1xi64>) -> i64
    %inBnd = arith.cmpi slt, %tid, %c32 : i64
    cf.assert %inBnd, "Ranvier MemoTable pool exhausted (32 tables)"
    %tIdx = arith.index_cast %tid : i64 to index
    %capArr = memref.get_global @__rv_mt_cap : memref<32xi64>
    %fnArr = memref.get_global @__rv_mt_fn : memref<32xi64>
    %dispArr = memref.get_global @__rv_mt_disposed : memref<32xi8>
    %scArr = memref.get_global @__rv_mt_slot_cnt : memref<32xi64>
    %rcArr = memref.get_global @__rv_mt_res_cnt : memref<32xi64>
    %hArr = memref.get_global @__rv_mt_head : memref<32xi64>
    %tArr = memref.get_global @__rv_mt_tail : memref<32xi64>
    memref.store %maxEntries, %capArr[%tIdx] : memref<32xi64>
    memref.store %compFn, %fnArr[%tIdx] : memref<32xi64>
    memref.store %z8, %dispArr[%tIdx] : memref<32xi8>
    memref.store %z64, %scArr[%tIdx] : memref<32xi64>
    memref.store %z64, %rcArr[%tIdx] : memref<32xi64>
    memref.store %neg1, %hArr[%tIdx] : memref<32xi64>
    memref.store %neg1, %tArr[%tIdx] : memref<32xi64>
    %tBase = arith.shli %tid, %c6 : i64
    %tbIdx = arith.index_cast %tBase : i64 to index
    %usedArr = memref.get_global @__rv_mt_slot_used : memref<2048xi8>
    %prevArr = memref.get_global @__rv_mt_prev : memref<2048xi64>
    %nextArr = memref.get_global @__rv_mt_next : memref<2048xi64>
    scf.for %si = %c0 to %c64i step %c1i {
      %fs = arith.addi %tbIdx, %si : index
      memref.store %z8, %usedArr[%fs] : memref<2048xi8>
      memref.store %neg1, %prevArr[%fs] : memref<2048xi64>
      memref.store %neg1, %nextArr[%fs] : memref<2048xi64>
    }
    %oid = func.call @__rv_ensure_cur_owner() : () -> i64
    %hasOwner = arith.cmpi sgt, %oid, %z64 : i64
    scf.if %hasOwner {
      %sent = func.call @__rv_alloc_node(%stSent, %z64, %z64) : (i32, i64, i64) -> i64
      %sIdx = arith.index_cast %sent : i64 to index
      %f3Arr = memref.get_global @__rv_fn3 : memref<1024xi64>
      memref.store %tid, %f3Arr[%sIdx] : memref<1024xi64>
      func.call @__rv_owner_add_child(%oid, %sent) : (i64, i64) -> ()
    }
    func.return %tid : i64
  }
  // @__mt_get_slow(%tid: i64, %key: i64, %h0: i64) -> i64 -- Cold collision probe / new slot insert / dormant cap enforcement
  func.func private @__mt_get_slow(%tid: i64, %key: i64, %h0: i64) -> i64 {
    %c0 = arith.constant 0 : index
    %z8 = arith.constant 0 : i8
    %c1_8 = arith.constant 1 : i8
    %c2_8 = arith.constant 2 : i8
    %c3_8 = arith.constant 3 : i8
    %z32 = arith.constant 0 : i32
    %fMask = arith.constant 12 : i32
    %stMask = arith.constant 12288 : i32
    %stMtSlot = arith.constant 2569 : i32
    %z64 = arith.constant 0 : i64
    %c1 = arith.constant 1 : i64
    %c6 = arith.constant 6 : i64
    %c48 = arith.constant 48 : i64
    %c63 = arith.constant 63 : i64
    %c64 = arith.constant 64 : i64
    %neg1 = arith.constant -1 : i64
    %tIdx = arith.index_cast %tid : i64 to index
    %tBase = arith.shli %tid, %c6 : i64
    %usedArr = memref.get_global @__rv_mt_slot_used : memref<2048xi8>
    %keyArr = memref.get_global @__rv_mt_slot_key : memref<2048xi64>
    %nodeArr = memref.get_global @__rv_mt_slot_node : memref<2048xi64>
    %hArr = memref.get_global @__rv_mt_head : memref<32xi64>
    %scArr = memref.get_global @__rv_mt_slot_cnt : memref<32xi64>
    %rcArr = memref.get_global @__rv_mt_res_cnt : memref<32xi64>
    %fnArr = memref.get_global @__rv_mt_fn : memref<32xi64>
    %stArr = memref.get_global @__rv_state : memref<1024xi32>
    %pStep, %foundSlot, %freeSlot = scf.while (%st = %z64, %hit = %neg1, %emp = %neg1) : (i64, i64, i64) -> (i64, i64, i64) {
      %inR = arith.cmpi slt, %st, %c64 : i64
      %notHit = arith.cmpi slt, %hit, %z64 : i64
      %cont = arith.andi %inR, %notHit : i1
      scf.condition(%cont) %st, %hit, %emp : i64, i64, i64
    } do {
    ^bb0(%curSt: i64, %curHit: i64, %curEmp: i64):
      %pRaw = arith.addi %h0, %curSt : i64
      %pSlot = arith.andi %pRaw, %c63 : i64
      %fp = arith.addi %tBase, %pSlot : i64
      %fpIdx = arith.index_cast %fp : i64 to index
      %pu = memref.load %usedArr[%fpIdx] : memref<2048xi8>
      %isEmpty = arith.cmpi eq, %pu, %z8 : i8
      %isTomb = arith.cmpi eq, %pu, %c3_8 : i8
      %isFreeSlot = arith.ori %isEmpty, %isTomb : i1
      %noEmpYet = arith.cmpi slt, %curEmp, %z64 : i64
      %takeEmp = arith.andi %isFreeSlot, %noEmpYet : i1
      %nextEmp = arith.select %takeEmp, %pSlot, %curEmp : i64
      %isLiveSlot = arith.cmpi eq, %pu, %c1_8 : i8
      %isEvSlot = arith.cmpi eq, %pu, %c2_8 : i8
      %hasKey = arith.ori %isLiveSlot, %isEvSlot : i1
      %pk = memref.load %keyArr[%fpIdx] : memref<2048xi64>
      %kMatch = arith.cmpi eq, %pk, %key : i64
      %isMatch = arith.andi %hasKey, %kMatch : i1
      %nextHit = arith.select %isMatch, %pSlot, %curHit : i64
      %nextSt0 = arith.addi %curSt, %c1 : i64
      %nextSt = arith.select %isEmpty, %c64, %nextSt0 : i64
      scf.yield %nextSt, %nextHit, %nextEmp : i64, i64, i64
    }
    %compFn = memref.load %fnArr[%tIdx] : memref<32xi64>
    %hasHit = arith.cmpi sge, %foundSlot, %z64 : i64
    %slotId, %nid = scf.if %hasHit -> (i64, i64) {
      %fh = arith.addi %tBase, %foundSlot : i64
      %fhIdx = arith.index_cast %fh : i64 to index
      %u = memref.load %usedArr[%fhIdx] : memref<2048xi8>
      %enid = memref.load %nodeArr[%fhIdx] : memref<2048xi64>
      %isEvicted = arith.cmpi eq, %u, %c2_8 : i8
      scf.if %isEvicted {
        memref.store %c1_8, %usedArr[%fhIdx] : memref<2048xi8>
        %rc0 = memref.load %rcArr[%tIdx] : memref<32xi64>
        %rc1 = arith.addi %rc0, %c1 : i64
        memref.store %rc1, %rcArr[%tIdx] : memref<32xi64>
        func.call @__mt_lru_push_head(%tid, %foundSlot) : (i64, i64) -> ()
        %nIdx = arith.index_cast %enid : i64 to index
        %ns = memref.load %stArr[%nIdx] : memref<1024xi32>
        %fr = arith.andi %ns, %fMask : i32
        %isClean = arith.cmpi eq, %fr, %z32 : i32
        scf.if %isClean {
          %curRef = memref.get_global @__rv_current : memref<1xi64>
          %prevCur = memref.load %curRef[%c0] : memref<1xi64>
          memref.store %z64, %curRef[%c0] : memref<1xi64>
          %refilled = func.call @__sig_call_fn1(%compFn, %key) : (i64, i64) -> i64
          memref.store %prevCur, %curRef[%c0] : memref<1xi64>
          %vals = memref.get_global @__rv_val : memref<1024xi64>
          memref.store %refilled, %vals[%nIdx] : memref<1024xi64>
        }
      } else {
        %curH2 = memref.load %hArr[%tIdx] : memref<32xi64>
        %notH2 = arith.cmpi ne, %curH2, %foundSlot : i64
        scf.if %notH2 {
          func.call @__mt_lru_unlink(%tid, %foundSlot) : (i64, i64) -> ()
          func.call @__mt_lru_push_head(%tid, %foundSlot) : (i64, i64) -> ()
        }
      }
      scf.yield %foundSlot, %enid : i64, i64
    } else {
      // Bound dormant slots to 48 (load factor <= 75%) before inserting brand-new key!
      %scNow = memref.load %scArr[%tIdx] : memref<32xi64>
      %needRetire = arith.cmpi sge, %scNow, %c48 : i64
      scf.if %needRetire {
        %ocRef = memref.get_global @__rv_obs_cnt : memref<1024xi64>
        %rd = scf.while (%si = %z64) : (i64) -> (i64) {
          %inR = arith.cmpi slt, %si, %c64 : i64
          scf.condition(%inR) %si : i64
        } do {
        ^bb0(%curS: i64):
          %fs = arith.addi %tBase, %curS : i64
          %fsIdx = arith.index_cast %fs : i64 to index
          %u = memref.load %usedArr[%fsIdx] : memref<2048xi8>
          %isEv = arith.cmpi eq, %u, %c2_8 : i8
          %nextS = scf.if %isEv -> (i64) {
            %dnid = memref.load %nodeArr[%fsIdx] : memref<2048xi64>
            %dnIdx = arith.index_cast %dnid : i64 to index
            %dObs = memref.load %ocRef[%dnIdx] : memref<1024xi64>
            %unobs = arith.cmpi eq, %dObs, %z64 : i64
            %ns2 = scf.if %unobs -> (i64) {
              memref.store %c3_8, %usedArr[%fsIdx] : memref<2048xi8>
              func.call @__rv_dispose_node(%dnid) : (i64) -> ()
              %sc0 = memref.load %scArr[%tIdx] : memref<32xi64>
              %sc1 = arith.subi %sc0, %c1 : i64
              memref.store %sc1, %scArr[%tIdx] : memref<32xi64>
              scf.yield %c64 : i64
            } else {
              %s1 = arith.addi %curS, %c1 : i64
              scf.yield %s1 : i64
            }
            scf.yield %ns2 : i64
          } else {
            %s1 = arith.addi %curS, %c1 : i64
            scf.yield %s1 : i64
          }
          scf.yield %nextS : i64
        }
      }
      %nnid = func.call @__rv_alloc_node(%stMtSlot, %z64, %compFn) : (i32, i64, i64) -> i64
      %nIdx = arith.index_cast %nnid : i64 to index
      %f2Arr = memref.get_global @__rv_fn2 : memref<1024xi64>
      memref.store %key, %f2Arr[%nIdx] : memref<1024xi64>
      %f3Arr = memref.get_global @__rv_fn3 : memref<1024xi64>
      memref.store %tid, %f3Arr[%nIdx] : memref<1024xi64>
      %hasRoom = arith.cmpi sge, %freeSlot, %z64 : i64
      scf.if %hasRoom {
        %ff = arith.addi %tBase, %freeSlot : i64
        %ffIdx = arith.index_cast %ff : i64 to index
        memref.store %c1_8, %usedArr[%ffIdx] : memref<2048xi8>
        memref.store %key, %keyArr[%ffIdx] : memref<2048xi64>
        memref.store %nnid, %nodeArr[%ffIdx] : memref<2048xi64>
        %sc0 = memref.load %scArr[%tIdx] : memref<32xi64>
        %sc1 = arith.addi %sc0, %c1 : i64
        memref.store %sc1, %scArr[%tIdx] : memref<32xi64>
        %rc0 = memref.load %rcArr[%tIdx] : memref<32xi64>
        %rc1 = arith.addi %rc0, %c1 : i64
        memref.store %rc1, %rcArr[%tIdx] : memref<32xi64>
        func.call @__mt_lru_push_head(%tid, %freeSlot) : (i64, i64) -> ()
      }
      scf.yield %freeSlot, %nnid : i64, i64
    }
    %nIdx2 = arith.index_cast %nid : i64 to index
    %ns2 = memref.load %stArr[%nIdx2] : memref<1024xi32>
    %fr2 = arith.andi %ns2, %fMask : i32
    %needUpd = arith.cmpi ne, %fr2, %z32 : i32
    scf.if %needUpd {
      func.call @__rv_update_memo(%nid) : (i64) -> ()
    }
"""
        emitInlineTrack "%nid" "%nIdx2" false
        emit """    %ns3 = memref.load %stArr[%nIdx2] : memref<1024xi32>
    %sBits3 = arith.andi %ns3, %stMask : i32
    %isUnr3 = arith.cmpi ne, %sBits3, %z32 : i32
    scf.if %isUnr3 {
      func.call @__rv_absorb_status(%nid) : (i64) -> ()
    }
    func.call @__mt_trim_lru(%tid, %slotId) : (i64, i64) -> ()
    %vals = memref.get_global @__rv_val : memref<1024xi64>
    %rv = memref.load %vals[%nIdx2] : memref<1024xi64>
    func.return %rv : i64
  }
"""
        // @__mt_get(%tid: i64, %key: i64) -> i64 -- TINY O(1) Probe-0 Resident & Dormant-Evicted Fast Paths (0 loops on W9!)
        emit """  func.func private @__mt_get(%tid: i64, %key: i64) -> i64 {
    %c0 = arith.constant 0 : index
    %z8 = arith.constant 0 : i8
    %c1_8 = arith.constant 1 : i8
    %c2_8 = arith.constant 2 : i8
    %z32 = arith.constant 0 : i32
    %fsMask = arith.constant 12300 : i32
    %fMask = arith.constant 12 : i32
    %stMask = arith.constant 12288 : i32
    %z64 = arith.constant 0 : i64
    %c1 = arith.constant 1 : i64
    %c6 = arith.constant 6 : i64
    %c63 = arith.constant 63 : i64
    %tIdx = arith.index_cast %tid : i64 to index
    %dispArr = memref.get_global @__rv_mt_disposed : memref<32xi8>
    %isDisp = memref.load %dispArr[%tIdx] : memref<32xi8>
    %alive = arith.cmpi eq, %isDisp, %z8 : i8
    %finalV = scf.if %alive -> (i64) {
      %tBase = arith.shli %tid, %c6 : i64
      %h0 = arith.andi %key, %c63 : i64
      %f0 = arith.addi %tBase, %h0 : i64
      %f0Idx = arith.index_cast %f0 : i64 to index
      %usedArr = memref.get_global @__rv_mt_slot_used : memref<2048xi8>
      %keyArr = memref.get_global @__rv_mt_slot_key : memref<2048xi64>
      %u0 = memref.load %usedArr[%f0Idx] : memref<2048xi8>
      %k0 = memref.load %keyArr[%f0Idx] : memref<2048xi64>
      %kEq = arith.cmpi eq, %k0, %key : i64
      %res0 = scf.if %kEq -> (i64) {
        %isRes = arith.cmpi eq, %u0, %c1_8 : i8
        %r1 = scf.if %isRes -> (i64) {
          // Fast Path 1: Probe-0 Resident Hit (0 loops!)
          %nodeArr = memref.get_global @__rv_mt_slot_node : memref<2048xi64>
          %nid = memref.load %nodeArr[%f0Idx] : memref<2048xi64>
          %hArr = memref.get_global @__rv_mt_head : memref<32xi64>
          %curH = memref.load %hArr[%tIdx] : memref<32xi64>
          %notHead = arith.cmpi ne, %curH, %h0 : i64
          scf.if %notHead {
            func.call @__mt_lru_unlink(%tid, %h0) : (i64, i64) -> ()
            func.call @__mt_lru_push_head(%tid, %h0) : (i64, i64) -> ()
          }
          %nIdx = arith.index_cast %nid : i64 to index
          %stArr = memref.get_global @__rv_state : memref<1024xi32>
          %ns = memref.load %stArr[%nIdx] : memref<1024xi32>
          %fs = arith.andi %ns, %fsMask : i32
          %notCR = arith.cmpi ne, %fs, %z32 : i32
          scf.if %notCR {
            %fr = arith.andi %ns, %fMask : i32
            %needU = arith.cmpi ne, %fr, %z32 : i32
            scf.if %needU {
              func.call @__rv_update_memo(%nid) : (i64) -> ()
            }
            %ns2 = memref.load %stArr[%nIdx] : memref<1024xi32>
            %sb = arith.andi %ns2, %stMask : i32
            %isUnr = arith.cmpi ne, %sb, %z32 : i32
            scf.if %isUnr {
              func.call @__rv_absorb_status(%nid) : (i64) -> ()
            }
          }
"""
        emitInlineTrack "%nid" "%nIdx" false
        emit """          %vals = memref.get_global @__rv_val : memref<1024xi64>
          %v = memref.load %vals[%nIdx] : memref<1024xi64>
          scf.yield %v : i64
        } else {
          %isEv = arith.cmpi eq, %u0, %c2_8 : i8
          %r2 = scf.if %isEv -> (i64) {
            // Fast Path 2: Probe-0 Dormant Evicted Hit (W9 100% hot path: 0 alloc, 0 dispose, 0 probe loop!)
            %nodeArr = memref.get_global @__rv_mt_slot_node : memref<2048xi64>
            %nid = memref.load %nodeArr[%f0Idx] : memref<2048xi64>
            %nIdx = arith.index_cast %nid : i64 to index
            memref.store %c1_8, %usedArr[%f0Idx] : memref<2048xi8>
            %rcArr = memref.get_global @__rv_mt_res_cnt : memref<32xi64>
            %rc0 = memref.load %rcArr[%tIdx] : memref<32xi64>
            %rc1 = arith.addi %rc0, %c1 : i64
            memref.store %rc1, %rcArr[%tIdx] : memref<32xi64>
            func.call @__mt_lru_push_head(%tid, %h0) : (i64, i64) -> ()
            %stArr = memref.get_global @__rv_state : memref<1024xi32>
            %ns = memref.load %stArr[%nIdx] : memref<1024xi32>
            %fs = arith.andi %ns, %fsMask : i32
            %isCR = arith.cmpi eq, %fs, %z32 : i32
            %outV = scf.if %isCR -> (i64) {
              %fnArr = memref.get_global @__rv_mt_fn : memref<32xi64>
              %compFn = memref.load %fnArr[%tIdx] : memref<32xi64>
              %curRef = memref.get_global @__rv_current : memref<1xi64>
              %prevCur = memref.load %curRef[%c0] : memref<1xi64>
              memref.store %z64, %curRef[%c0] : memref<1xi64>
              %refilled = func.call @__sig_call_fn1(%compFn, %key) : (i64, i64) -> i64
              memref.store %prevCur, %curRef[%c0] : memref<1xi64>
              %vals = memref.get_global @__rv_val : memref<1024xi64>
              memref.store %refilled, %vals[%nIdx] : memref<1024xi64>
              scf.yield %refilled : i64
            } else {
              %fr = arith.andi %ns, %fMask : i32
              %needU = arith.cmpi ne, %fr, %z32 : i32
              scf.if %needU {
                func.call @__rv_update_memo(%nid) : (i64) -> ()
              }
              %ns2 = memref.load %stArr[%nIdx] : memref<1024xi32>
              %sb = arith.andi %ns2, %stMask : i32
              %isUnr = arith.cmpi ne, %sb, %z32 : i32
              scf.if %isUnr {
                func.call @__rv_absorb_status(%nid) : (i64) -> ()
              }
              %vals = memref.get_global @__rv_val : memref<1024xi64>
              %v = memref.load %vals[%nIdx] : memref<1024xi64>
              scf.yield %v : i64
            }
"""
        emitInlineTrack "%nid" "%nIdx" false
        emit """            %capArr = memref.get_global @__rv_mt_cap : memref<32xi64>
            %cap = memref.load %capArr[%tIdx] : memref<32xi64>
            %rcNow = memref.load %rcArr[%tIdx] : memref<32xi64>
            %over = arith.cmpi sgt, %rcNow, %cap : i64
            scf.if %over {
              func.call @__mt_trim_lru(%tid, %h0) : (i64, i64) -> ()
            }
            scf.yield %outV : i64
          } else {
            %slowV1 = func.call @__mt_get_slow(%tid, %key, %h0) : (i64, i64, i64) -> i64
            scf.yield %slowV1 : i64
          }
          scf.yield %r2 : i64
        }
        scf.yield %r1 : i64
      } else {
        %slowV2 = func.call @__mt_get_slow(%tid, %key, %h0) : (i64, i64, i64) -> i64
        scf.yield %slowV2 : i64
      }
      scf.yield %res0 : i64
    } else {
      scf.yield %z64 : i64
    }
    func.return %finalV : i64
  }
  func.func private @__mt_remove(%tid: i64, %key: i64) -> i32 {
    %z8 = arith.constant 0 : i8
    %c1_8 = arith.constant 1 : i8
    %c2_8 = arith.constant 2 : i8
    %c3_8 = arith.constant 3 : i8
    %z64 = arith.constant 0 : i64
    %c1 = arith.constant 1 : i64
    %c6 = arith.constant 6 : i64
    %c63 = arith.constant 63 : i64
    %c64 = arith.constant 64 : i64
    %tIdx = arith.index_cast %tid : i64 to index
    %tBase = arith.shli %tid, %c6 : i64
    %usedArr = memref.get_global @__rv_mt_slot_used : memref<2048xi8>
    %keyArr = memref.get_global @__rv_mt_slot_key : memref<2048xi64>
    %nodeArr = memref.get_global @__rv_mt_slot_node : memref<2048xi64>
    %scArr = memref.get_global @__rv_mt_slot_cnt : memref<32xi64>
    %rcArr = memref.get_global @__rv_mt_res_cnt : memref<32xi64>
    %h0 = arith.andi %key, %c63 : i64
    %d0 = scf.while (%st = %z64) : (i64) -> (i64) {
      %inR = arith.cmpi slt, %st, %c64 : i64
      scf.condition(%inR) %st : i64
    } do {
    ^bb0(%curSt: i64):
      %pRaw = arith.addi %h0, %curSt : i64
      %pSlot = arith.andi %pRaw, %c63 : i64
      %fp = arith.addi %tBase, %pSlot : i64
      %fpIdx = arith.index_cast %fp : i64 to index
      %u = memref.load %usedArr[%fpIdx] : memref<2048xi8>
      %isEmpty = arith.cmpi eq, %u, %z8 : i8
      %isRes = arith.cmpi eq, %u, %c1_8 : i8
      %isEv = arith.cmpi eq, %u, %c2_8 : i8
      %hasKey = arith.ori %isRes, %isEv : i1
      %k = memref.load %keyArr[%fpIdx] : memref<2048xi64>
      %kEq = arith.cmpi eq, %k, %key : i64
      %hit = arith.andi %hasKey, %kEq : i1
      scf.if %hit {
        scf.if %isRes {
          func.call @__mt_lru_unlink(%tid, %pSlot) : (i64, i64) -> ()
          %rc0 = memref.load %rcArr[%tIdx] : memref<32xi64>
          %rc1 = arith.subi %rc0, %c1 : i64
          memref.store %rc1, %rcArr[%tIdx] : memref<32xi64>
        }
        memref.store %c3_8, %usedArr[%fpIdx] : memref<2048xi8>
        %nid = memref.load %nodeArr[%fpIdx] : memref<2048xi64>
        func.call @__rv_dispose_node(%nid) : (i64) -> ()
        %sc0 = memref.load %scArr[%tIdx] : memref<32xi64>
        %sc1 = arith.subi %sc0, %c1 : i64
        memref.store %sc1, %scArr[%tIdx] : memref<32xi64>
      }
      %stop = arith.ori %isEmpty, %hit : i1
      %ns0 = arith.addi %curSt, %c1 : i64
      %ns = arith.select %stop, %c64, %ns0 : i64
      scf.yield %ns : i64
    }
    %z32 = arith.constant 0 : i32
    func.return %z32 : i32
  }
  func.func private @__mt_count(%tid: i64) -> i64 {
    %tIdx = arith.index_cast %tid : i64 to index
    %scArr = memref.get_global @__rv_mt_slot_cnt : memref<32xi64>
    %c = memref.load %scArr[%tIdx] : memref<32xi64>
    func.return %c : i64
  }
  func.func private @__mt_res_count(%tid: i64) -> i64 {
    %tIdx = arith.index_cast %tid : i64 to index
    %rcArr = memref.get_global @__rv_mt_res_cnt : memref<32xi64>
    %c = memref.load %rcArr[%tIdx] : memref<32xi64>
    func.return %c : i64
  }
"""
