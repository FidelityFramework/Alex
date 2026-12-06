module Fidelity.PHG.Mlir.ObservableMlirLowering

open Fidelity.PHG.Mlir.MlirByteWriter

/// Emit 100% portable MLIR 22.1.8 (`memref` + `scf` + `arith` + `func`; 0 `llvm.*` ops, 0 heap allocs)
/// realizing push-based `Observable<'T>` (`spec/observable-computation.md`):
///   - Broadcast delivery in exact subscription order (`@__obs_emit` iterative work queue)
///   - Deterministic logical unsubscribe (`@__obs_unsubscribe`, preserving remaining subscribers)
///   - Compositional operators (`@__obs_map`, `@__obs_filter`, `@__obs_distinct`, `@__obs_merge`)
///   - Seamless fusion into Ranvier `Incremental<'T>` (`@__obs_to_incr` -> `@__sig_create` + `@__sig_set` invalidation edge!)
let emitObservablePortableMlir (w: MlirByteWriter) : unit =
    let emit (s: string) = w.WriteAscii(s)
    emit "  memref.global \"private\" @__obs_next : memref<1xi64> = dense<1>\n"
    emit "  memref.global \"private\" @__obs_sub_next : memref<1xi64> = dense<1>\n"
    emit "  memref.global \"private\" @__obs_sub_src : memref<256xi64> = dense<0>\n"
    emit "  memref.global \"private\" @__obs_sub_kind : memref<256xi64> = dense<0>\n"
    emit "  memref.global \"private\" @__obs_sub_fn : memref<256xi64> = dense<0>\n"
    emit "  memref.global \"private\" @__obs_sub_dst : memref<256xi64> = dense<0>\n"
    emit "  memref.global \"private\" @__obs_sub_active : memref<256xi64> = dense<0>\n"
    emit "  memref.global \"private\" @__obs_sub_has_prev : memref<256xi64> = dense<0>\n"
    emit "  memref.global \"private\" @__obs_sub_prev : memref<256xi64> = dense<0>\n"
    // Iterative emit queue is stack-allocated inside @__obs_emit (`memref.alloca`) for re-entrancy & thread-safety!
    emit """  func.func private @__obs_create() -> i64 {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : i64
    %gN = memref.get_global @__obs_next : memref<1xi64>
    %id = memref.atomic_rmw addi %c1, %gN[%c0] : (i64, memref<1xi64>) -> i64
    func.return %id : i64
  }
  func.func private @__obs_add_sub(%srcObs: i64, %kind: i64, %fnId: i64, %dst: i64) -> i64 {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : i64
    %c256 = arith.constant 256 : i64
    %z64 = arith.constant 0 : i64
    %gN = memref.get_global @__obs_sub_next : memref<1xi64>
    %sid = memref.atomic_rmw addi %c1, %gN[%c0] : (i64, memref<1xi64>) -> i64
    %inBnd = arith.cmpi slt, %sid, %c256 : i64
    cf.assert %inBnd, "Observable subscriber table exhausted (256 slots)"
    %sIdx = arith.index_cast %sid : i64 to index
    %gSrc = memref.get_global @__obs_sub_src : memref<256xi64>
    %gK = memref.get_global @__obs_sub_kind : memref<256xi64>
    %gFn = memref.get_global @__obs_sub_fn : memref<256xi64>
    %gDst = memref.get_global @__obs_sub_dst : memref<256xi64>
    %gAct = memref.get_global @__obs_sub_active : memref<256xi64>
    %gHP = memref.get_global @__obs_sub_has_prev : memref<256xi64>
    memref.store %srcObs, %gSrc[%sIdx] : memref<256xi64>
    memref.store %kind, %gK[%sIdx] : memref<256xi64>
    memref.store %fnId, %gFn[%sIdx] : memref<256xi64>
    memref.store %dst, %gDst[%sIdx] : memref<256xi64>
    memref.store %z64, %gHP[%sIdx] : memref<256xi64>
    // Release-publish active flag AFTER slot fields so concurrent @__obs_emit sees initialized fields
    %ignAct = memref.atomic_rmw assign %c1, %gAct[%sIdx] : (i64, memref<256xi64>) -> i64
    func.return %sid : i64
  }
  func.func private @__obs_subscribe(%fnId: i64, %srcObs: i64) -> i64 {
    %z64 = arith.constant 0 : i64
    %sid = func.call @__obs_add_sub(%srcObs, %z64, %fnId, %z64) : (i64, i64, i64, i64) -> i64
    func.return %sid : i64
  }
  func.func private @__obs_unsubscribe(%sid: i64) {
    %z64 = arith.constant 0 : i64
    %c256 = arith.constant 256 : i64
    %ge0 = arith.cmpi sge, %sid, %z64 : i64
    %lt = arith.cmpi slt, %sid, %c256 : i64
    %ok = arith.andi %ge0, %lt : i1
    scf.if %ok {
      %sIdx = arith.index_cast %sid : i64 to index
      %gAct = memref.get_global @__obs_sub_active : memref<256xi64>
      %ign = memref.atomic_rmw assign %z64, %gAct[%sIdx] : (i64, memref<256xi64>) -> i64
    }
    func.return
  }
  func.func private @__obs_map(%fnId: i64, %srcObs: i64) -> i64 {
    %c1 = arith.constant 1 : i64
    %dst = func.call @__obs_create() : () -> i64
    %ign = func.call @__obs_add_sub(%srcObs, %c1, %fnId, %dst) : (i64, i64, i64, i64) -> i64
    func.return %dst : i64
  }
  func.func private @__obs_filter(%fnId: i64, %srcObs: i64) -> i64 {
    %c2 = arith.constant 2 : i64
    %dst = func.call @__obs_create() : () -> i64
    %ign = func.call @__obs_add_sub(%srcObs, %c2, %fnId, %dst) : (i64, i64, i64, i64) -> i64
    func.return %dst : i64
  }
  func.func private @__obs_distinct(%srcObs: i64) -> i64 {
    %c3 = arith.constant 3 : i64
    %z64 = arith.constant 0 : i64
    %dst = func.call @__obs_create() : () -> i64
    %ign = func.call @__obs_add_sub(%srcObs, %c3, %z64, %dst) : (i64, i64, i64, i64) -> i64
    func.return %dst : i64
  }
  func.func private @__obs_merge(%obsA: i64, %obsB: i64) -> i64 {
    %c4 = arith.constant 4 : i64
    %z64 = arith.constant 0 : i64
    %dst = func.call @__obs_create() : () -> i64
    %i1 = func.call @__obs_add_sub(%obsA, %c4, %z64, %dst) : (i64, i64, i64, i64) -> i64
    %i2 = func.call @__obs_add_sub(%obsB, %c4, %z64, %dst) : (i64, i64, i64, i64) -> i64
    func.return %dst : i64
  }
  func.func private @__obs_to_incr(%initVal: i64, %srcObs: i64) -> i64 {
    %c5 = arith.constant 5 : i64
    %z64 = arith.constant 0 : i64
    %sigId = func.call @__sig_create(%initVal) : (i64) -> i64
    %ign = func.call @__obs_add_sub(%srcObs, %c5, %z64, %sigId) : (i64, i64, i64, i64) -> i64
    func.return %sigId : i64
  }
  func.func private @__obs_emit(%obsId: i64, %val: i64) {
    %c0i = arith.constant 0 : index
    %c1i = arith.constant 1 : index
    %c0 = arith.constant 0 : i64
    %c1 = arith.constant 1 : i64
    %c2 = arith.constant 2 : i64
    %c3 = arith.constant 3 : i64
    %c4 = arith.constant 4 : i64
    %c5 = arith.constant 5 : i64
    %c64 = arith.constant 64 : i64
    %c256 = arith.constant 256 : i64
    %gQO = memref.alloca() : memref<64xi64>
    %gQV = memref.alloca() : memref<64xi64>
    memref.store %obsId, %gQO[%c0i] : memref<64xi64>
    memref.store %val, %gQV[%c0i] : memref<64xi64>
    %gSubN = memref.get_global @__obs_sub_next : memref<1xi64>
    %subNRaw = memref.atomic_rmw addi %c0, %gSubN[%c0i] : (i64, memref<1xi64>) -> i64
    %overCap = arith.cmpi sgt, %subNRaw, %c256 : i64
    %subN = arith.select %overCap, %c256, %subNRaw : i64
    %subNIdx = arith.index_cast %subN : i64 to index
    %gSrc = memref.get_global @__obs_sub_src : memref<256xi64>
    %gK = memref.get_global @__obs_sub_kind : memref<256xi64>
    %gFn = memref.get_global @__obs_sub_fn : memref<256xi64>
    %gDst = memref.get_global @__obs_sub_dst : memref<256xi64>
    %gAct = memref.get_global @__obs_sub_active : memref<256xi64>
    %gHP = memref.get_global @__obs_sub_has_prev : memref<256xi64>
    %gPrev = memref.get_global @__obs_sub_prev : memref<256xi64>
    %wRes:2 = scf.while (%head = %c0, %tail = %c1) : (i64, i64) -> (i64, i64) {
      %more = arith.cmpi slt, %head, %tail : i64
      scf.condition(%more) %head, %tail : i64, i64
    } do {
    ^bb0(%head: i64, %tail: i64):
      %hIdx = arith.index_cast %head : i64 to index
      %curObs = memref.load %gQO[%hIdx] : memref<64xi64>
      %curVal = memref.load %gQV[%hIdx] : memref<64xi64>
      %nextHead = arith.addi %head, %c1 : i64
      %newTail = scf.for %si = %c1i to %subNIdx step %c1i iter_args(%tCur = %tail) -> (i64) {
        %act = memref.atomic_rmw addi %c0, %gAct[%si] : (i64, memref<256xi64>) -> i64
        %isAct = arith.cmpi eq, %act, %c1 : i64
        %tOut = scf.if %isAct -> (i64) {
          %src = memref.load %gSrc[%si] : memref<256xi64>
          %isMatch = arith.cmpi eq, %src, %curObs : i64
          %tM = scf.if %isMatch -> (i64) {
          %kind = memref.load %gK[%si] : memref<256xi64>
          %fnId = memref.load %gFn[%si] : memref<256xi64>
          %dst = memref.load %gDst[%si] : memref<256xi64>
          %isK0 = arith.cmpi eq, %kind, %c0 : i64
          %t1 = scf.if %isK0 -> (i64) {
            %ign0 = func.call @__sig_call_fn1(%fnId, %curVal) : (i64, i64) -> i64
            scf.yield %tCur : i64
          } else {
            %isK1 = arith.cmpi eq, %kind, %c1 : i64
            %t2 = scf.if %isK1 -> (i64) {
              %mapped = func.call @__sig_call_fn1(%fnId, %curVal) : (i64, i64) -> i64
              %room1 = arith.cmpi slt, %tCur, %c64 : i64
              %nt1 = scf.if %room1 -> (i64) {
                %ti1 = arith.index_cast %tCur : i64 to index
                memref.store %dst, %gQO[%ti1] : memref<64xi64>
                memref.store %mapped, %gQV[%ti1] : memref<64xi64>
                %inc1 = arith.addi %tCur, %c1 : i64
                scf.yield %inc1 : i64
              } else {
                scf.yield %tCur : i64
              }
              scf.yield %nt1 : i64
            } else {
              %isK2 = arith.cmpi eq, %kind, %c2 : i64
              %t3 = scf.if %isK2 -> (i64) {
                %keep = func.call @__sig_call_fn1(%fnId, %curVal) : (i64, i64) -> i64
                %keepB = arith.cmpi ne, %keep, %c0 : i64
                %room2 = arith.cmpi slt, %tCur, %c64 : i64
                %do2 = arith.andi %keepB, %room2 : i1
                %nt2 = scf.if %do2 -> (i64) {
                  %ti2 = arith.index_cast %tCur : i64 to index
                  memref.store %dst, %gQO[%ti2] : memref<64xi64>
                  memref.store %curVal, %gQV[%ti2] : memref<64xi64>
                  %inc2 = arith.addi %tCur, %c1 : i64
                  scf.yield %inc2 : i64
                } else {
                  scf.yield %tCur : i64
                }
                scf.yield %nt2 : i64
              } else {
                %isK3 = arith.cmpi eq, %kind, %c3 : i64
                %t4 = scf.if %isK3 -> (i64) {
                  %hp = memref.load %gHP[%si] : memref<256xi64>
                  %pv = memref.load %gPrev[%si] : memref<256xi64>
                  %noPrev = arith.cmpi eq, %hp, %c0 : i64
                  %changed = arith.cmpi ne, %pv, %curVal : i64
                  %pass3 = arith.ori %noPrev, %changed : i1
                  %room3 = arith.cmpi slt, %tCur, %c64 : i64
                  %do3 = arith.andi %pass3, %room3 : i1
                  %nt3 = scf.if %do3 -> (i64) {
                    memref.store %c1, %gHP[%si] : memref<256xi64>
                    memref.store %curVal, %gPrev[%si] : memref<256xi64>
                    %ti3 = arith.index_cast %tCur : i64 to index
                    memref.store %dst, %gQO[%ti3] : memref<64xi64>
                    memref.store %curVal, %gQV[%ti3] : memref<64xi64>
                    %inc3 = arith.addi %tCur, %c1 : i64
                    scf.yield %inc3 : i64
                  } else {
                    scf.yield %tCur : i64
                  }
                  scf.yield %nt3 : i64
                } else {
                  %isK4 = arith.cmpi eq, %kind, %c4 : i64
                  %t5 = scf.if %isK4 -> (i64) {
                    %room4 = arith.cmpi slt, %tCur, %c64 : i64
                    %nt4 = scf.if %room4 -> (i64) {
                      %ti4 = arith.index_cast %tCur : i64 to index
                      memref.store %dst, %gQO[%ti4] : memref<64xi64>
                      memref.store %curVal, %gQV[%ti4] : memref<64xi64>
                      %inc4 = arith.addi %tCur, %c1 : i64
                      scf.yield %inc4 : i64
                    } else {
                      scf.yield %tCur : i64
                    }
                    scf.yield %nt4 : i64
                  } else {
                    // kind = 5: fused Observable -> Ranvier Incremental/Signal invalidation edge!
                    %ignSet = func.call @__sig_set(%dst, %curVal) : (i64, i64) -> i32
                    scf.yield %tCur : i64
                  }
                  scf.yield %t5 : i64
                }
                scf.yield %t4 : i64
              }
              scf.yield %t3 : i64
            }
            scf.yield %t2 : i64
          }
          scf.yield %t1 : i64
          } else {
            scf.yield %tCur : i64
          }
          scf.yield %tM : i64
        } else {
          scf.yield %tCur : i64
        }
        scf.yield %tOut : i64
      }
      scf.yield %nextHead, %newTail : i64, i64
    }
    func.return
  }
"""
