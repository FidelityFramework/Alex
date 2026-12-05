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

/// Front-end Option A `sat` counterexample witness recorded when a decidably modeled obligation
/// yields `sat` (`ObligationElisionSoundness.modeled_sat_traps_frontend`, `CCS8350`).
[<Struct>]
type SmtSatTrap =
    { ObligationIndex: int
      SiteNodeId: int
      Kind: byte
      LoBound: int64
      HiBound: int64
      AuxBits: int }

/// Bitset masks of obligations & syntax sites proven `unsat` (safe to elide runtime `cf.assert`)
/// by `cvc5-1.3.0`, grounded by `ObligationElisionSoundness` (`ActElideGuard` / `ActTrapFrontend` / `ActRetainGuard`).
/// Per-kind masks prevent site-mask aliasing when a single syntax node carries multiple obligations.
[<Struct>]
type SmtElisionResult =
    { DischargedObligationMask: uint64[]
      DischargedSiteMask: uint64[]
      DivisorSiteMask: uint64[]
      ArrayBoundsSiteMask: uint64[]
      RangeSiteMask: uint64[]
      BitwiseSiteMask: uint64[]
      RealRangeSiteMask: uint64[]
      SatTraps: SmtSatTrap[]
      Stats: SmtElisionStats }

    member this.HasFrontendSatTraps = this.SatTraps.Length > 0

    static member Empty =
        { DischargedObligationMask = Array.empty
          DischargedSiteMask = Array.empty
          DivisorSiteMask = Array.empty
          ArrayBoundsSiteMask = Array.empty
          RangeSiteMask = Array.empty
          BitwiseSiteMask = Array.empty
          RealRangeSiteMask = Array.empty
          SatTraps = Array.empty
          Stats = { Submitted = 0; ProvedUnsat = 0; CounterexamplesSat = 0; Unknown = 0 } }

/// Format Option A `CCS8350` front-end trap diagnostics for every decidably modeled `sat` obligation.
let formatFrontendSatTraps (traps: SmtSatTrap[]) : string =
    let lines =
        traps
        |> Array.map (fun t ->
            $"CCS8350: Front-end obligation counterexample (sat) at site #{t.SiteNodeId} ({PhgObligationKind.name t.Kind}, range=[{t.LoBound}, {t.HiBound}], aux={t.AuxBits}) — establish a guard or refinement before lowering.")
    System.String.Join("\n", lines)

/// Option A strict front-end gate (`obligation-elision-and-bootstrap.md` §1.3):
/// rejects compilation before backend lowering whenever any decidably modeled obligation returned `sat`.
/// Only `unknown` / unmodeled obligations retain runtime `cf.assert`.
let enforceFrontendSatTrap (elision: SmtElisionResult) : Result<SmtElisionResult, string> =
    if elision.SatTraps.Length > 0 then
        Error (formatFrontendSatTraps elision.SatTraps)
    else
        Ok elision

/// Returns true iff the obligation kind has a sound, non-vacuous SMT-LIB2 encoding in `PhgSmtEmitter`.
[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let isDecidableModeledObligation (kind: byte) : bool =
    match kind with
    | PhgObligationKind.DivisorNonZero
    | PhgObligationKind.RangeBounds
    | PhgObligationKind.ArrayIndexBounds
    | PhgObligationKind.BitwiseBounds
    | PhgObligationKind.RealRangeBounds -> true
    | _ -> false

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let isSiteSmtDischarged (elision: inref<SmtElisionResult>) (siteNodeId: int) : bool =
    let m = elision.DischargedSiteMask
    siteNodeId >= 0 && (siteNodeId >>> 6) < m.Length && Bitset.test m siteNodeId

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let isSiteKindSmtDischarged (elision: inref<SmtElisionResult>) (siteNodeId: int) (kind: byte) : bool =
    if siteNodeId < 0 then false
    else
        let m =
            match kind with
            | PhgObligationKind.DivisorNonZero   -> elision.DivisorSiteMask
            | PhgObligationKind.ArrayIndexBounds -> elision.ArrayBoundsSiteMask
            | PhgObligationKind.RangeBounds      -> elision.RangeSiteMask
            | PhgObligationKind.BitwiseBounds    -> elision.BitwiseSiteMask
            | PhgObligationKind.RealRangeBounds  -> elision.RealRangeSiteMask
            | _                                  -> elision.DischargedSiteMask
        if m.Length > 0 then (siteNodeId >>> 6) < m.Length && Bitset.test m siteNodeId
        else
            let fallback = elision.DischargedSiteMask
            (siteNodeId >>> 6) < fallback.Length && Bitset.test fallback siteNodeId

/// Batch-verify all modeled `PendingSolver` obligations in `rev.Obligations` via a single `cvc5-1.3.0`
/// invocation over deduplicated `PhgSmtEmitter.emitSubsetSmt2Bytes`, short-circuiting unmodeled kinds
/// (`MatchExhaustive`, unmodeled `RegionLifetime`) without spawning unnecessary `cvc5` round-trips
/// while preserving exact 1-to-1 obligation & site bitset indexing.
let runSmtElisionGate (rev: PhgRevision) : Result<SmtElisionResult, string> =
    let obs = rev.Obligations
    let sn = rev.SyntaxNodeCount
    let modeledIndices = ResizeArray<int>()
    let mutable unmodeledPending = 0
    for i = 0 to obs.Count - 1 do
        let ob = obs.Items.[i]
        if ob.Status = PhgObligationStatus.PendingSolver then
            if isDecidableModeledObligation ob.Kind then
                modeledIndices.Add(i)
            else
                unmodeledPending <- unmodeledPending + 1
    if modeledIndices.Count = 0 then
        if unmodeledPending = 0 then
            Ok SmtElisionResult.Empty
        else
            Ok { SmtElisionResult.Empty with
                   Stats = { Submitted = 0; ProvedUnsat = 0; CounterexamplesSat = 0; Unknown = unmodeledPending } }
    else
        // Deduplicate identical `(Kind, LoBound, HiBound, AuxBits)` SMT premises so large projects
        // only ask `cvc5` once per distinct premise shape and fan out verdicts 1-to-1!
        let uniqueKeyToSlot = System.Collections.Generic.Dictionary<struct (byte * int64 * int64 * int), int>()
        let uniqueIndices = ResizeArray<int>()
        let modeledToSlot = Array.zeroCreate<int> modeledIndices.Count
        for k = 0 to modeledIndices.Count - 1 do
            let obIdx = modeledIndices.[k]
            let ob = obs.Items.[obIdx]
            let key = struct (ob.Kind, ob.LoBound, ob.HiBound, ob.AuxBits)
            let mutable slot = 0
            if not (uniqueKeyToSlot.TryGetValue(key, &slot)) then
                slot <- uniqueIndices.Count
                uniqueKeyToSlot.[key] <- slot
                uniqueIndices.Add(obIdx)
            modeledToSlot.[k] <- slot

        let smtBytes = PhgSmtEmitter.emitSubsetSmt2Bytes obs (uniqueIndices.ToArray())
        match verifySmtWithCvc5 smtBytes with
        | Error e -> Error e
        | Ok verdicts ->
            let words = Bitset.wordCount (max 1 sn)
            let obMask = Array.zeroCreate<uint64> (Bitset.wordCount (max 1 obs.Count))
            let siteMask = Array.zeroCreate<uint64> words
            let divMask = Array.zeroCreate<uint64> words
            let arrMask = Array.zeroCreate<uint64> words
            let rngMask = Array.zeroCreate<uint64> words
            let bitMask = Array.zeroCreate<uint64> words
            let realMask = Array.zeroCreate<uint64> words
            let satTraps = ResizeArray<SmtSatTrap>()
            let mutable unsatCnt, satCnt, unkCnt = 0, 0, unmodeledPending
            for k = 0 to modeledIndices.Count - 1 do
                let slot = modeledToSlot.[k]
                let obIdx = modeledIndices.[k]
                let ob = obs.Items.[obIdx]
                let v = if slot < verdicts.Length then verdicts.[slot] else "unknown"
                match v with
                | "unsat" ->
                    unsatCnt <- unsatCnt + 1
                    obs.SetStatus(obIdx, PhgObligationStatus.DischargedBySolver)
                    Bitset.set obMask obIdx
                    if ob.SiteNodeId >= 0 && ob.SiteNodeId < sn then
                        Bitset.set siteMask ob.SiteNodeId
                        match ob.Kind with
                        | PhgObligationKind.DivisorNonZero   -> Bitset.set divMask ob.SiteNodeId
                        | PhgObligationKind.ArrayIndexBounds -> Bitset.set arrMask ob.SiteNodeId
                        | PhgObligationKind.RangeBounds      -> Bitset.set rngMask ob.SiteNodeId
                        | PhgObligationKind.BitwiseBounds    -> Bitset.set bitMask ob.SiteNodeId
                        | PhgObligationKind.RealRangeBounds  -> Bitset.set realMask ob.SiteNodeId
                        | _ -> ()
                | "sat" ->
                    satCnt <- satCnt + 1
                    obs.SetStatus(obIdx, PhgObligationStatus.Violated)
                    satTraps.Add(
                        { ObligationIndex = obIdx
                          SiteNodeId = ob.SiteNodeId
                          Kind = ob.Kind
                          LoBound = ob.LoBound
                          HiBound = ob.HiBound
                          AuxBits = ob.AuxBits })
                | _ ->
                    unkCnt <- unkCnt + 1
            Ok { DischargedObligationMask = obMask
                 DischargedSiteMask = siteMask
                 DivisorSiteMask = divMask
                 ArrayBoundsSiteMask = arrMask
                 RangeSiteMask = rngMask
                 BitwiseSiteMask = bitMask
                 RealRangeSiteMask = realMask
                 SatTraps = satTraps.ToArray()
                 Stats =
                     { Submitted = uniqueIndices.Count
                       ProvedUnsat = unsatCnt
                       CounterexamplesSat = satCnt
                       Unknown = unkCnt } }
