module Fidelity.PHG.Mlir.SmtElisionGate

open System.Runtime.CompilerServices
open Fidelity.PHG.PhgTypes
open Fidelity.PHG.PhgBehavioralStores
open Fidelity.PHG.PhgRevision
open ClefCompilerService.ProjectService
open Fidelity.PHG.Mlir.NativeToolchainRunner

/// Summary counters returned by the proof-carrying `cvc5-1.3.0` guard elision gate.
[<Struct>]
type SmtElisionStats =
    { Submitted: int
      ProvedUnsat: int
      CounterexamplesSat: int
      Unknown: int }

/// Bitset mask of obligations & syntax sites proven `unsat` (safe to elide runtime `cf.assert`)
/// by `cvc5-1.3.0`, grounded by `PhgInvariants.smt_elision_sound`.
[<Struct>]
type SmtElisionResult =
    { DischargedObligationMask: uint64[]
      DischargedSiteMask: uint64[]
      Stats: SmtElisionStats }

    static member Empty =
        { DischargedObligationMask = Array.empty
          DischargedSiteMask = Array.empty
          Stats = { Submitted = 0; ProvedUnsat = 0; CounterexamplesSat = 0; Unknown = 0 } }

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let isSiteSmtDischarged (elision: inref<SmtElisionResult>) (siteNodeId: int) : bool =
    let m = elision.DischargedSiteMask
    siteNodeId >= 0 && (siteNodeId >>> 6) < m.Length && Bitset.test m siteNodeId

/// Batch-verify all `PendingSolver` obligations in `rev.Obligations` via a single `cvc5-1.3.0`
/// invocation over `PhgSmtEmitter.emitObligationsSmt2`, returning the exact bitset of proven-safe
/// sites eligible for runtime `cf.assert` guard elision.
let runSmtElisionGate (rev: PhgRevision) : Result<SmtElisionResult, string> =
    let obs = rev.Obligations
    let sn = rev.SyntaxNodeCount
    let pendingIndices = ResizeArray<int>()
    for i = 0 to obs.Count - 1 do
        if obs.Items.[i].Status = PhgObligationStatus.PendingSolver then
            pendingIndices.Add(i)
    if pendingIndices.Count = 0 then
        Ok SmtElisionResult.Empty
    else
        let smtBytes = emitObligationsSmt2 rev false
        match verifySmtWithCvc5 smtBytes with
        | Error e -> Error e
        | Ok verdicts ->
            let obMask = Array.zeroCreate<uint64> (Bitset.wordCount (max 1 obs.Count))
            let siteMask = Array.zeroCreate<uint64> (Bitset.wordCount (max 1 sn))
            let mutable unsatCnt, satCnt, unkCnt = 0, 0, 0
            let n = min pendingIndices.Count verdicts.Length
            for k = 0 to n - 1 do
                let obIdx = pendingIndices.[k]
                let ob = obs.Items.[obIdx]
                match verdicts.[k] with
                | "unsat" ->
                    unsatCnt <- unsatCnt + 1
                    obs.SetStatus(obIdx, PhgObligationStatus.DischargedBySolver)
                    Bitset.set obMask obIdx
                    if ob.SiteNodeId >= 0 && ob.SiteNodeId < sn then
                        Bitset.set siteMask ob.SiteNodeId
                | "sat" ->
                    satCnt <- satCnt + 1
                    obs.SetStatus(obIdx, PhgObligationStatus.Violated)
                | _ ->
                    unkCnt <- unkCnt + 1
            Ok { DischargedObligationMask = obMask
                 DischargedSiteMask = siteMask
                 Stats =
                     { Submitted = pendingIndices.Count
                       ProvedUnsat = unsatCnt
                       CounterexamplesSat = satCnt
                       Unknown = unkCnt } }
