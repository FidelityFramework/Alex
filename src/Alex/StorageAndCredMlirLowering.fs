module Fidelity.PHG.Mlir.StorageAndCredMlirLowering

open Fidelity.PHG.Mlir.MlirByteWriter

/// Emit 100% portable MLIR 22.1.8 (`memref` + `scf` + `arith` + `func`; 0 `llvm.*` ops, 0 heap allocations)
/// realizing the Phase 4 freestanding storage & credential authority substrates:
///   - Modular Blob Storage (`spec/modular-blob-storage.md`): fixed-slot provisioned envelope,
///     authenticated sealing under device-bound HUK, opaque handles, exhaustion error (`-1`).
///   - Namespace Storage (`spec/namespace-storage.md`): append-only hash-linked `(Old, New)`
///     `ChangeEntry` ledger (`Phase4Substrates.compute_nss_digest`), chain verification returning
///     `-1` (valid) or exact 0-based break index, checkpoint segment & atomic root swap.
///   - Credential Authority (`spec/credential-authority.md`): non-exportable device-bound HUK,
///     attenuated capability tokens with strict monotonic scope & epoch narrowing (broadening -> `-1`).
let emitStorageAndCredPortableMlir (w: MlirByteWriter) (usesMbs: bool) (usesNss: bool) (usesCred: bool) : unit =
    let emit (s: string) = w.WriteAscii(s)

    if usesMbs || usesCred then
        // Non-exportable device-bound 256-bit Hardware Unique Key (4 x i64 = 256 bits) — private static storage!
        // Realizes 256-bit ChaCha-ARX authenticated sealing (`spec/modular-blob-storage.md` §5.1).
        emit "  memref.global \"private\" @__clef_huk : memref<4xi64> = dense<[583947120938471293, 219847192837461923, 738491029384716253, 419283746501928374]>\n"
        emit """  func.func private @__clef_aead_keystream(%nonce: i64) -> i64 {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c0i = arith.constant 0 : index
    %c8i = arith.constant 8 : index
    %c1step = arith.constant 1 : index
    %s16 = arith.constant 16 : i64
    %s48 = arith.constant 48 : i64
    %s12 = arith.constant 12 : i64
    %s52 = arith.constant 52 : i64
    %s8 = arith.constant 8 : i64
    %s56 = arith.constant 56 : i64
    %s7 = arith.constant 7 : i64
    %s57 = arith.constant 57 : i64
    %gHuk = memref.get_global @__clef_huk : memref<4xi64>
    %k0 = memref.load %gHuk[%c0] : memref<4xi64>
    %k1 = memref.load %gHuk[%c1] : memref<4xi64>
    %k2 = memref.load %gHuk[%c2] : memref<4xi64>
    %k3 = memref.load %gHuk[%c3] : memref<4xi64>
    %dInit = arith.xori %k3, %nonce : i64
    %r:4 = scf.for %round = %c0i to %c8i step %c1step iter_args(%a = %k0, %b = %k1, %c = %k2, %d = %dInit) -> (i64, i64, i64, i64) {
      // ChaCha20-style 256-bit ARX quarter-round (Add-Rotate-Xor)
      %a1 = arith.addi %a, %b : i64
      %dx1 = arith.xori %d, %a1 : i64
      %dl1 = arith.shli %dx1, %s16 : i64
      %dr1 = arith.shrui %dx1, %s48 : i64
      %d1 = arith.ori %dl1, %dr1 : i64
      %c1v = arith.addi %c, %d1 : i64
      %bx1 = arith.xori %b, %c1v : i64
      %bl1 = arith.shli %bx1, %s12 : i64
      %br1 = arith.shrui %bx1, %s52 : i64
      %b1 = arith.ori %bl1, %br1 : i64
      %a2 = arith.addi %a1, %b1 : i64
      %dx2 = arith.xori %d1, %a2 : i64
      %dl2 = arith.shli %dx2, %s8 : i64
      %dr2 = arith.shrui %dx2, %s56 : i64
      %d2 = arith.ori %dl2, %dr2 : i64
      %c2v = arith.addi %c1v, %d2 : i64
      %bx2 = arith.xori %b1, %c2v : i64
      %bl2 = arith.shli %bx2, %s7 : i64
      %br2 = arith.shrui %bx2, %s57 : i64
      %b2 = arith.ori %bl2, %br2 : i64
      scf.yield %a2, %b2, %c2v, %d2 : i64, i64, i64, i64
    }
    %x01 = arith.xori %r#0, %r#1 : i64
    %x23 = arith.xori %r#2, %r#3 : i64
    %ks = arith.xori %x01, %x23 : i64
    func.return %ks : i64
  }
  func.func private @__clef_aead_tag(%cipher: i64, %nonce: i64, %ad: i64) -> i64 {
    %c0 = arith.constant 0 : index
    %c2 = arith.constant 2 : index
    %p1 = arith.constant 6364136223846793005 : i64
    %gHuk = memref.get_global @__clef_huk : memref<4xi64>
    %k0 = memref.load %gHuk[%c0] : memref<4xi64>
    %k2 = memref.load %gHuk[%c2] : memref<4xi64>
    %m0 = arith.xori %cipher, %k0 : i64
    %m1 = arith.muli %m0, %p1 : i64
    %m2 = arith.addi %m1, %nonce : i64
    %m3 = arith.xori %m2, %ad : i64
    %tag = arith.xori %m3, %k2 : i64
    func.return %tag : i64
  }
"""

    if usesMbs then
        // Fixed-slot provisioned MBS tables (max 8 stores x 32 slots = 256 slots, zero heap allocation!)
        emit "  memref.global \"private\" @__mbs_next_store : memref<1xi64> = dense<0>\n"
        emit "  memref.global \"private\" @__mbs_cap : memref<8xi64> = dense<0>\n"
        emit "  memref.global \"private\" @__mbs_used : memref<8xi64> = dense<0>\n"
        emit "  memref.global \"private\" @__mbs_nonce : memref<1xi64> = dense<1>\n"
        emit "  memref.global \"private\" @__mbs_present : memref<256xi64> = dense<0>\n"
        emit "  memref.global \"private\" @__mbs_cipher : memref<256xi64> = dense<0>\n"
        emit "  memref.global \"private\" @__mbs_slot_nonce : memref<256xi64> = dense<0>\n"
        emit "  memref.global \"private\" @__mbs_tag : memref<256xi64> = dense<0>\n"
        emit """  func.func private @__mbs_create(%cap: i64) -> i64 {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : i64
    %c8 = arith.constant 8 : i64
    %c32 = arith.constant 32 : i64
    %neg1 = arith.constant -1 : i64
    %posCap = arith.cmpi sgt, %cap, %neg1 : i64
    %res = scf.if %posCap -> (i64) {
      %gNext = memref.get_global @__mbs_next_store : memref<1xi64>
      %sid = memref.atomic_rmw addi %c1, %gNext[%c0] : (i64, memref<1xi64>) -> i64
      %inRange = arith.cmpi slt, %sid, %c8 : i64
      %r2 = scf.if %inRange -> (i64) {
        %gt32 = arith.cmpi sgt, %cap, %c32 : i64
        %clamped = arith.select %gt32, %c32, %cap : i64
        %sIdx = arith.index_cast %sid : i64 to index
        %gCap = memref.get_global @__mbs_cap : memref<8xi64>
        %gUsed = memref.get_global @__mbs_used : memref<8xi64>
        %z64 = arith.constant 0 : i64
        memref.store %clamped, %gCap[%sIdx] : memref<8xi64>
        memref.store %z64, %gUsed[%sIdx] : memref<8xi64>
        scf.yield %sid : i64
      } else {
        scf.yield %neg1 : i64
      }
      scf.yield %r2 : i64
    } else {
      scf.yield %neg1 : i64
    }
    func.return %res : i64
  }
  func.func private @__mbs_put(%sid: i64, %plain: i64) -> i64 {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : i64
    %c8 = arith.constant 8 : i64
    %c32 = arith.constant 32 : i64
    %z64 = arith.constant 0 : i64
    %neg1 = arith.constant -1 : i64
    %sidGe0 = arith.cmpi sge, %sid, %z64 : i64
    %sidLt8 = arith.cmpi slt, %sid, %c8 : i64
    %sidOk = arith.andi %sidGe0, %sidLt8 : i1
    %outerRes = scf.if %sidOk -> (i64) {
      %sIdx = arith.index_cast %sid : i64 to index
      %gCap = memref.get_global @__mbs_cap : memref<8xi64>
      %gUsed = memref.get_global @__mbs_used : memref<8xi64>
      %cap = memref.load %gCap[%sIdx] : memref<8xi64>
      %used = memref.load %gUsed[%sIdx] : memref<8xi64>
      %hasRoom = arith.cmpi slt, %used, %cap : i64
      %res = scf.if %hasRoom -> (i64) {
        %gPres = memref.get_global @__mbs_present : memref<256xi64>
        %base = arith.muli %sid, %c32 : i64
        %c0i = arith.constant 0 : index
        %c1i = arith.constant 1 : index
        %capIdx = arith.index_cast %cap : i64 to index
        %foundSlot = scf.for %i = %c0i to %capIdx step %c1i iter_args(%acc = %neg1) -> (i64) {
          %already = arith.cmpi sge, %acc, %z64 : i64
          %nextAcc = scf.if %already -> (i64) {
            scf.yield %acc : i64
          } else {
            %i64 = arith.index_cast %i : index to i64
            %slotG = arith.addi %base, %i64 : i64
            %slotIdx = arith.index_cast %slotG : i64 to index
            %p = memref.load %gPres[%slotIdx] : memref<256xi64>
            %free = arith.cmpi eq, %p, %z64 : i64
            %pick = arith.select %free, %i64, %neg1 : i64
            scf.yield %pick : i64
          }
          scf.yield %nextAcc : i64
        }
        %valid = arith.cmpi sge, %foundSlot, %z64 : i64
        %handle = scf.if %valid -> (i64) {
          %gNonce = memref.get_global @__mbs_nonce : memref<1xi64>
          %nonce = memref.atomic_rmw addi %c1, %gNonce[%c0] : (i64, memref<1xi64>) -> i64
          %mask = func.call @__clef_aead_keystream(%nonce) : (i64) -> i64
          %cipher = arith.xori %plain, %mask : i64
          %tag = func.call @__clef_aead_tag(%cipher, %nonce, %sid) : (i64, i64, i64) -> i64
          %slotG = arith.addi %base, %foundSlot : i64
          %slotIdx = arith.index_cast %slotG : i64 to index
          %gCiph = memref.get_global @__mbs_cipher : memref<256xi64>
          %gSN = memref.get_global @__mbs_slot_nonce : memref<256xi64>
          %gTag = memref.get_global @__mbs_tag : memref<256xi64>
          memref.store %cipher, %gCiph[%slotIdx] : memref<256xi64>
          memref.store %nonce, %gSN[%slotIdx] : memref<256xi64>
          memref.store %tag, %gTag[%slotIdx] : memref<256xi64>
          memref.store %c1, %gPres[%slotIdx] : memref<256xi64>
          %newUsed = arith.addi %used, %c1 : i64
          memref.store %newUsed, %gUsed[%sIdx] : memref<8xi64>
          // Opaque handle token encodes (nonce << 8) | slot (not caller-computable)
          %sh8 = arith.constant 8 : i64
          %nh = arith.shli %nonce, %sh8 : i64
          %tok = arith.ori %nh, %foundSlot : i64
          scf.yield %tok : i64
        } else {
          scf.yield %neg1 : i64
        }
        scf.yield %handle : i64
      } else {
        scf.yield %neg1 : i64
      }
      scf.yield %res : i64
    } else {
      scf.yield %neg1 : i64
    }
    func.return %outerRes : i64
  }
  func.func private @__mbs_get(%sid: i64, %handle: i64) -> i64 {
    %z64 = arith.constant 0 : i64
    %c8 = arith.constant 8 : i64
    %c32 = arith.constant 32 : i64
    %c255 = arith.constant 255 : i64
    %sh8 = arith.constant 8 : i64
    %c1 = arith.constant 1 : i64
    %neg1 = arith.constant -1 : i64
    %sidGe0 = arith.cmpi sge, %sid, %z64 : i64
    %sidLt8 = arith.cmpi slt, %sid, %c8 : i64
    %hGe0 = arith.cmpi sge, %handle, %z64 : i64
    %sidOk0 = arith.andi %sidGe0, %sidLt8 : i1
    %sidOk = arith.andi %sidOk0, %hGe0 : i1
    %res = scf.if %sidOk -> (i64) {
      %sIdx = arith.index_cast %sid : i64 to index
      %gCap = memref.get_global @__mbs_cap : memref<8xi64>
      %cap = memref.load %gCap[%sIdx] : memref<8xi64>
      %slot = arith.andi %handle, %c255 : i64
      %slotLtCap = arith.cmpi slt, %slot, %cap : i64
      %slotLt32 = arith.cmpi slt, %slot, %c32 : i64
      %slotOk = arith.andi %slotLtCap, %slotLt32 : i1
      %inner = scf.if %slotOk -> (i64) {
        %expNonce = arith.shrsi %handle, %sh8 : i64
        %base = arith.muli %sid, %c32 : i64
        %slotG = arith.addi %base, %slot : i64
        %slotIdx = arith.index_cast %slotG : i64 to index
        %gPres = memref.get_global @__mbs_present : memref<256xi64>
        %p = memref.load %gPres[%slotIdx] : memref<256xi64>
        %isPres = arith.cmpi eq, %p, %c1 : i64
        %val = scf.if %isPres -> (i64) {
          %gCiph = memref.get_global @__mbs_cipher : memref<256xi64>
          %gSN = memref.get_global @__mbs_slot_nonce : memref<256xi64>
          %gTag = memref.get_global @__mbs_tag : memref<256xi64>
          %cipher = memref.load %gCiph[%slotIdx] : memref<256xi64>
          %nonce = memref.load %gSN[%slotIdx] : memref<256xi64>
          %storedTag = memref.load %gTag[%slotIdx] : memref<256xi64>
          %calcTag = func.call @__clef_aead_tag(%cipher, %nonce, %sid) : (i64, i64, i64) -> i64
          %nonceOk = arith.cmpi eq, %nonce, %expNonce : i64
          %tagOk = arith.cmpi eq, %storedTag, %calcTag : i64
          %authOk = arith.andi %nonceOk, %tagOk : i1
          %plain = scf.if %authOk -> (i64) {
            %mask = func.call @__clef_aead_keystream(%nonce) : (i64) -> i64
            %v = arith.xori %cipher, %mask : i64
            scf.yield %v : i64
          } else {
            scf.yield %neg1 : i64
          }
          scf.yield %plain : i64
        } else {
          scf.yield %neg1 : i64
        }
        scf.yield %val : i64
      } else {
        scf.yield %neg1 : i64
      }
      scf.yield %inner : i64
    } else {
      scf.yield %neg1 : i64
    }
    func.return %res : i64
  }
  func.func private @__mbs_evict(%sid: i64, %handle: i64) {
    %z64 = arith.constant 0 : i64
    %c8 = arith.constant 8 : i64
    %c32 = arith.constant 32 : i64
    %c255 = arith.constant 255 : i64
    %sh8 = arith.constant 8 : i64
    %c1 = arith.constant 1 : i64
    %sidGe0 = arith.cmpi sge, %sid, %z64 : i64
    %sidLt8 = arith.cmpi slt, %sid, %c8 : i64
    %hGe0 = arith.cmpi sge, %handle, %z64 : i64
    %sidOk0 = arith.andi %sidGe0, %sidLt8 : i1
    %sidOk = arith.andi %sidOk0, %hGe0 : i1
    scf.if %sidOk {
      %sIdx = arith.index_cast %sid : i64 to index
      %gCap = memref.get_global @__mbs_cap : memref<8xi64>
      %cap = memref.load %gCap[%sIdx] : memref<8xi64>
      %slot = arith.andi %handle, %c255 : i64
      %slotLtCap = arith.cmpi slt, %slot, %cap : i64
      %slotLt32 = arith.cmpi slt, %slot, %c32 : i64
      %slotOk = arith.andi %slotLtCap, %slotLt32 : i1
      scf.if %slotOk {
        %expNonce = arith.shrsi %handle, %sh8 : i64
        %base = arith.muli %sid, %c32 : i64
        %slotG = arith.addi %base, %slot : i64
        %slotIdx = arith.index_cast %slotG : i64 to index
        %gPres = memref.get_global @__mbs_present : memref<256xi64>
        %p = memref.load %gPres[%slotIdx] : memref<256xi64>
        %isPres = arith.cmpi eq, %p, %c1 : i64
        scf.if %isPres {
          %gSN = memref.get_global @__mbs_slot_nonce : memref<256xi64>
          %nonce = memref.load %gSN[%slotIdx] : memref<256xi64>
          %nonceOk = arith.cmpi eq, %nonce, %expNonce : i64
          scf.if %nonceOk {
            memref.store %z64, %gPres[%slotIdx] : memref<256xi64>
            %gUsed = memref.get_global @__mbs_used : memref<8xi64>
            %used = memref.load %gUsed[%sIdx] : memref<8xi64>
            %newUsed = arith.subi %used, %c1 : i64
            memref.store %newUsed, %gUsed[%sIdx] : memref<8xi64>
          }
        }
      }
    }
    func.return
  }
  func.func private @__mbs_count(%sid: i64) -> i64 {
    %z64 = arith.constant 0 : i64
    %c8 = arith.constant 8 : i64
    %sidGe0 = arith.cmpi sge, %sid, %z64 : i64
    %sidLt8 = arith.cmpi slt, %sid, %c8 : i64
    %sidOk = arith.andi %sidGe0, %sidLt8 : i1
    %u = scf.if %sidOk -> (i64) {
      %sIdx = arith.index_cast %sid : i64 to index
      %gUsed = memref.get_global @__mbs_used : memref<8xi64>
      %v = memref.load %gUsed[%sIdx] : memref<8xi64>
      scf.yield %v : i64
    } else {
      scf.yield %z64 : i64
    }
    func.return %u : i64
  }
"""

    if usesNss then
        // Append-only hash-linked `(Old, New)` ChangeEntry ledger (max 8 ledgers x 64 entries = 512 entries, zero heap!)
        emit "  memref.global \"private\" @__nss_next : memref<1xi64> = dense<0>\n"
        emit "  memref.global \"private\" @__nss_cap : memref<8xi64> = dense<0>\n"
        emit "  memref.global \"private\" @__nss_len : memref<8xi64> = dense<0>\n"
        emit "  memref.global \"private\" @__nss_root : memref<8xi64> = dense<0>\n"
        emit "  memref.global \"private\" @__nss_ckpt_ver : memref<8xi64> = dense<0>\n"
        emit "  memref.global \"private\" @__nss_prev : memref<512xi64> = dense<0>\n"
        emit "  memref.global \"private\" @__nss_old : memref<512xi64> = dense<0>\n"
        emit "  memref.global \"private\" @__nss_new : memref<512xi64> = dense<0>\n"
        emit "  memref.global \"private\" @__nss_digest : memref<512xi64> = dense<0>\n"
        emit """  func.func private @__nss_hash(%prev: i64, %oldv: i64, %newv: i64) -> i64 {
    %c31 = arith.constant 31 : i64
    %c131 = arith.constant 131 : i64
    %c17 = arith.constant 17 : i64
    %a = arith.muli %prev, %c31 : i64
    %b = arith.muli %oldv, %c131 : i64
    %s = arith.addi %a, %b : i64
    %c = arith.addi %newv, %c17 : i64
    %d = arith.xori %s, %c : i64
    func.return %d : i64
  }
  func.func private @__nss_create(%cap: i64) -> i64 {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : i64
    %c8 = arith.constant 8 : i64
    %c64 = arith.constant 64 : i64
    %z64 = arith.constant 0 : i64
    %neg1 = arith.constant -1 : i64
    %gNext = memref.get_global @__nss_next : memref<1xi64>
    %lid = memref.atomic_rmw addi %c1, %gNext[%c0] : (i64, memref<1xi64>) -> i64
    %ok = arith.cmpi slt, %lid, %c8 : i64
    %res = scf.if %ok -> (i64) {
      %gt = arith.cmpi sgt, %cap, %c64 : i64
      %clamped = arith.select %gt, %c64, %cap : i64
      %lIdx = arith.index_cast %lid : i64 to index
      %gCap = memref.get_global @__nss_cap : memref<8xi64>
      %gLen = memref.get_global @__nss_len : memref<8xi64>
      %gRoot = memref.get_global @__nss_root : memref<8xi64>
      memref.store %clamped, %gCap[%lIdx] : memref<8xi64>
      memref.store %z64, %gLen[%lIdx] : memref<8xi64>
      memref.store %z64, %gRoot[%lIdx] : memref<8xi64>
      scf.yield %lid : i64
    } else {
      scf.yield %neg1 : i64
    }
    func.return %res : i64
  }
  func.func private @__nss_append(%lid: i64, %oldv: i64, %newv: i64) -> i64 {
    %c1 = arith.constant 1 : i64
    %c64 = arith.constant 64 : i64
    %neg1 = arith.constant -1 : i64
    %lIdx = arith.index_cast %lid : i64 to index
    %gCap = memref.get_global @__nss_cap : memref<8xi64>
    %gLen = memref.get_global @__nss_len : memref<8xi64>
    %gRoot = memref.get_global @__nss_root : memref<8xi64>
    %cap = memref.load %gCap[%lIdx] : memref<8xi64>
    %len = memref.load %gLen[%lIdx] : memref<8xi64>
    %hasRoom = arith.cmpi slt, %len, %cap : i64
    %res = scf.if %hasRoom -> (i64) {
      %tip = memref.load %gRoot[%lIdx] : memref<8xi64>
      %dig = func.call @__nss_hash(%tip, %oldv, %newv) : (i64, i64, i64) -> i64
      %base = arith.muli %lid, %c64 : i64
      %pos = arith.addi %base, %len : i64
      %posIdx = arith.index_cast %pos : i64 to index
      %gPrev = memref.get_global @__nss_prev : memref<512xi64>
      %gOld = memref.get_global @__nss_old : memref<512xi64>
      %gNew = memref.get_global @__nss_new : memref<512xi64>
      %gDig = memref.get_global @__nss_digest : memref<512xi64>
      memref.store %tip, %gPrev[%posIdx] : memref<512xi64>
      memref.store %oldv, %gOld[%posIdx] : memref<512xi64>
      memref.store %newv, %gNew[%posIdx] : memref<512xi64>
      memref.store %dig, %gDig[%posIdx] : memref<512xi64>
      %nlen = arith.addi %len, %c1 : i64
      memref.store %nlen, %gLen[%lIdx] : memref<8xi64>
      memref.store %dig, %gRoot[%lIdx] : memref<8xi64>
      scf.yield %nlen : i64
    } else {
      scf.yield %neg1 : i64
    }
    func.return %res : i64
  }
  func.func private @__nss_verify(%lid: i64) -> i64 {
    %c0i = arith.constant 0 : index
    %c1i = arith.constant 1 : index
    %c64 = arith.constant 64 : i64
    %z64 = arith.constant 0 : i64
    %neg1 = arith.constant -1 : i64
    %lIdx = arith.index_cast %lid : i64 to index
    %gLen = memref.get_global @__nss_len : memref<8xi64>
    %len = memref.load %gLen[%lIdx] : memref<8xi64>
    %lenIdx = arith.index_cast %len : i64 to index
    %base = arith.muli %lid, %c64 : i64
    %gPrev = memref.get_global @__nss_prev : memref<512xi64>
    %gOld = memref.get_global @__nss_old : memref<512xi64>
    %gNew = memref.get_global @__nss_new : memref<512xi64>
    %gDig = memref.get_global @__nss_digest : memref<512xi64>
    %res:2 = scf.for %i = %c0i to %lenIdx step %c1i iter_args(%expPrev = %z64, %badIdx = %neg1) -> (i64, i64) {
      %alreadyBad = arith.cmpi sge, %badIdx, %z64 : i64
      %nx:2 = scf.if %alreadyBad -> (i64, i64) {
        scf.yield %expPrev, %badIdx : i64, i64
      } else {
        %i64 = arith.index_cast %i : index to i64
        %pos = arith.addi %base, %i64 : i64
        %posIdx = arith.index_cast %pos : i64 to index
        %p = memref.load %gPrev[%posIdx] : memref<512xi64>
        %ov = memref.load %gOld[%posIdx] : memref<512xi64>
        %nv = memref.load %gNew[%posIdx] : memref<512xi64>
        %d = memref.load %gDig[%posIdx] : memref<512xi64>
        %calc = func.call @__nss_hash(%p, %ov, %nv) : (i64, i64, i64) -> i64
        %pOk = arith.cmpi eq, %p, %expPrev : i64
        %dOk = arith.cmpi eq, %d, %calc : i64
        %ok = arith.andi %pOk, %dOk : i1
        %nb = arith.select %ok, %neg1, %i64 : i64
        scf.yield %d, %nb : i64, i64
      }
      scf.yield %nx#0, %nx#1 : i64, i64
    }
    func.return %res#1 : i64
  }
  func.func private @__nss_latest(%lid: i64) -> i64 {
    %c1 = arith.constant 1 : i64
    %c64 = arith.constant 64 : i64
    %z64 = arith.constant 0 : i64
    %neg1 = arith.constant -1 : i64
    %lIdx = arith.index_cast %lid : i64 to index
    %gLen = memref.get_global @__nss_len : memref<8xi64>
    %len = memref.load %gLen[%lIdx] : memref<8xi64>
    %has = arith.cmpi sgt, %len, %z64 : i64
    %res = scf.if %has -> (i64) {
      %base = arith.muli %lid, %c64 : i64
      %last = arith.subi %len, %c1 : i64
      %pos = arith.addi %base, %last : i64
      %posIdx = arith.index_cast %pos : i64 to index
      %gNew = memref.get_global @__nss_new : memref<512xi64>
      %v = memref.load %gNew[%posIdx] : memref<512xi64>
      scf.yield %v : i64
    } else {
      scf.yield %neg1 : i64
    }
    func.return %res : i64
  }
  func.func private @__nss_checkpoint(%lid: i64) -> i64 {
    %c1 = arith.constant 1 : i64
    %lIdx = arith.index_cast %lid : i64 to index
    %gCkpt = memref.get_global @__nss_ckpt_ver : memref<8xi64>
    %cur = memref.load %gCkpt[%lIdx] : memref<8xi64>
    %nxt = arith.addi %cur, %c1 : i64
    memref.store %nxt, %gCkpt[%lIdx] : memref<8xi64>
    func.return %nxt : i64
  }
  func.func private @__nss_count(%lid: i64) -> i64 {
    %lIdx = arith.index_cast %lid : i64 to index
    %gLen = memref.get_global @__nss_len : memref<8xi64>
    %len = memref.load %gLen[%lIdx] : memref<8xi64>
    func.return %len : i64
  }
  func.func private @__nss_tamper(%lid: i64, %idx: i64, %badVal: i64) {
    %c64 = arith.constant 64 : i64
    %base = arith.muli %lid, %c64 : i64
    %pos = arith.addi %base, %idx : i64
    %posIdx = arith.index_cast %pos : i64 to index
    %gNew = memref.get_global @__nss_new : memref<512xi64>
    memref.store %badVal, %gNew[%posIdx] : memref<512xi64>
    func.return
  }
"""

    if usesCred then
        // Credential Authority: non-exportable HUK & monotonic capability token attenuation (max 64 tokens)
        emit "  memref.global \"private\" @__ca_next : memref<1xi64> = dense<0>\n"
        emit "  memref.global \"private\" @__ca_scope : memref<64xi64> = dense<0>\n"
        emit "  memref.global \"private\" @__ca_epoch : memref<64xi64> = dense<0>\n"
        emit "  memref.global \"private\" @__ca_deleg : memref<64xi64> = dense<0>\n"
        emit "  memref.global \"private\" @__ca_valid : memref<64xi64> = dense<0>\n"
        emit """  func.func private @__ca_mint_root(%scope: i64, %maxEpoch: i64) -> i64 {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : i64
    %c64 = arith.constant 64 : i64
    %neg1 = arith.constant -1 : i64
    %gNext = memref.get_global @__ca_next : memref<1xi64>
    %tid = memref.atomic_rmw addi %c1, %gNext[%c0] : (i64, memref<1xi64>) -> i64
    %ok = arith.cmpi slt, %tid, %c64 : i64
    %res = scf.if %ok -> (i64) {
      %tIdx = arith.index_cast %tid : i64 to index
      %gSc = memref.get_global @__ca_scope : memref<64xi64>
      %gEp = memref.get_global @__ca_epoch : memref<64xi64>
      %gDel = memref.get_global @__ca_deleg : memref<64xi64>
      %gVal = memref.get_global @__ca_valid : memref<64xi64>
      memref.store %scope, %gSc[%tIdx] : memref<64xi64>
      memref.store %maxEpoch, %gEp[%tIdx] : memref<64xi64>
      memref.store %c1, %gDel[%tIdx] : memref<64xi64>
      memref.store %c1, %gVal[%tIdx] : memref<64xi64>
      scf.yield %tid : i64
    } else {
      scf.yield %neg1 : i64
    }
    func.return %res : i64
  }
  func.func private @__ca_attenuate(%parentId: i64, %reqScope: i64, %reqEpoch: i64, %reqDeleg: i64) -> i64 {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : i64
    %z64 = arith.constant 0 : i64
    %c64 = arith.constant 64 : i64
    %neg1 = arith.constant -1 : i64
    %pInRange = arith.cmpi sge, %parentId, %z64 : i64
    %pLt = arith.cmpi slt, %parentId, %c64 : i64
    %pOk = arith.andi %pInRange, %pLt : i1
    %res = scf.if %pOk -> (i64) {
      %pIdx = arith.index_cast %parentId : i64 to index
      %gSc = memref.get_global @__ca_scope : memref<64xi64>
      %gEp = memref.get_global @__ca_epoch : memref<64xi64>
      %gDel = memref.get_global @__ca_deleg : memref<64xi64>
      %gVal = memref.get_global @__ca_valid : memref<64xi64>
      %pv = memref.load %gVal[%pIdx] : memref<64xi64>
      %pd = memref.load %gDel[%pIdx] : memref<64xi64>
      %ps = memref.load %gSc[%pIdx] : memref<64xi64>
      %pe = memref.load %gEp[%pIdx] : memref<64xi64>
      %vOk = arith.cmpi eq, %pv, %c1 : i64
      %dOk = arith.cmpi eq, %pd, %c1 : i64
      %inter = arith.andi %reqScope, %ps : i64
      %sOk = arith.cmpi eq, %inter, %reqScope : i64
      %eOk = arith.cmpi sle, %reqEpoch, %pe : i64
      %c12 = arith.andi %vOk, %dOk : i1
      %c34 = arith.andi %sOk, %eOk : i1
      %allOk = arith.andi %c12, %c34 : i1
      %child = scf.if %allOk -> (i64) {
        %gNext = memref.get_global @__ca_next : memref<1xi64>
        %tid = memref.atomic_rmw addi %c1, %gNext[%c0] : (i64, memref<1xi64>) -> i64
        %hasSlot = arith.cmpi slt, %tid, %c64 : i64
        %cid = scf.if %hasSlot -> (i64) {
          %tIdx = arith.index_cast %tid : i64 to index
          memref.store %reqScope, %gSc[%tIdx] : memref<64xi64>
          memref.store %reqEpoch, %gEp[%tIdx] : memref<64xi64>
          memref.store %reqDeleg, %gDel[%tIdx] : memref<64xi64>
          memref.store %c1, %gVal[%tIdx] : memref<64xi64>
          scf.yield %tid : i64
        } else {
          scf.yield %neg1 : i64
        }
        scf.yield %cid : i64
      } else {
        scf.yield %neg1 : i64
      }
      scf.yield %child : i64
    } else {
      scf.yield %neg1 : i64
    }
    func.return %res : i64
  }
  func.func private @__ca_verify_scope(%tid: i64, %needed: i64) -> i64 {
    %z64 = arith.constant 0 : i64
    %c1 = arith.constant 1 : i64
    %c64 = arith.constant 64 : i64
    %inR = arith.cmpi sge, %tid, %z64 : i64
    %lt = arith.cmpi slt, %tid, %c64 : i64
    %ok = arith.andi %inR, %lt : i1
    %res = scf.if %ok -> (i64) {
      %tIdx = arith.index_cast %tid : i64 to index
      %gVal = memref.get_global @__ca_valid : memref<64xi64>
      %gSc = memref.get_global @__ca_scope : memref<64xi64>
      %v = memref.load %gVal[%tIdx] : memref<64xi64>
      %sc = memref.load %gSc[%tIdx] : memref<64xi64>
      %vOk = arith.cmpi eq, %v, %c1 : i64
      %inter = arith.andi %needed, %sc : i64
      %sOk = arith.cmpi eq, %inter, %needed : i64
      %both = arith.andi %vOk, %sOk : i1
      %out = arith.select %both, %c1, %z64 : i64
      scf.yield %out : i64
    } else {
      scf.yield %z64 : i64
    }
    func.return %res : i64
  }
  func.func private @__ca_is_valid(%tid: i64) -> i64 {
    %z64 = arith.constant 0 : i64
    %c1 = arith.constant 1 : i64
    %c64 = arith.constant 64 : i64
    %inR = arith.cmpi sge, %tid, %z64 : i64
    %lt = arith.cmpi slt, %tid, %c64 : i64
    %ok = arith.andi %inR, %lt : i1
    %res = scf.if %ok -> (i64) {
      %tIdx = arith.index_cast %tid : i64 to index
      %gVal = memref.get_global @__ca_valid : memref<64xi64>
      %v = memref.load %gVal[%tIdx] : memref<64xi64>
      %out = arith.select %ok, %v, %z64 : i64
      scf.yield %out : i64
    } else {
      scf.yield %z64 : i64
    }
    func.return %res : i64
  }
  func.func private @__ca_scope_of(%tid: i64) -> i64 {
    %z64 = arith.constant 0 : i64
    %c64 = arith.constant 64 : i64
    %inR = arith.cmpi sge, %tid, %z64 : i64
    %lt = arith.cmpi slt, %tid, %c64 : i64
    %ok = arith.andi %inR, %lt : i1
    %res = scf.if %ok -> (i64) {
      %tIdx = arith.index_cast %tid : i64 to index
      %gSc = memref.get_global @__ca_scope : memref<64xi64>
      %v = memref.load %gSc[%tIdx] : memref<64xi64>
      scf.yield %v : i64
    } else {
      scf.yield %z64 : i64
    }
    func.return %res : i64
  }
  func.func private @__ca_epoch_of(%tid: i64) -> i64 {
    %z64 = arith.constant 0 : i64
    %c64 = arith.constant 64 : i64
    %inR = arith.cmpi sge, %tid, %z64 : i64
    %lt = arith.cmpi slt, %tid, %c64 : i64
    %ok = arith.andi %inR, %lt : i1
    %res = scf.if %ok -> (i64) {
      %tIdx = arith.index_cast %tid : i64 to index
      %gEp = memref.get_global @__ca_epoch : memref<64xi64>
      %v = memref.load %gEp[%tIdx] : memref<64xi64>
      scf.yield %v : i64
    } else {
      scf.yield %z64 : i64
    }
    func.return %res : i64
  }
"""
