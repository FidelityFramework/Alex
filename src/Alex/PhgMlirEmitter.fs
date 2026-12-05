module Fidelity.PHG.Mlir.PhgMlirEmitter

open System
open System.Runtime.CompilerServices
open ClefArena.SyntaxKinds
open Fidelity.PHG.GeneratedBoundaryPlan
open Fidelity.PHG.PhgTypes
open Fidelity.PHG.PhgTypeStore
open Fidelity.PHG.PhgPhysicalStores
open Fidelity.PHG.PhgBehavioralStores
open Fidelity.PHG.PhgBoundaryStore
open Fidelity.PHG.PhgRevision
open ClefCompilerService.CompilerTypes
open Fidelity.PHG.Mlir.MlirByteWriter
open Fidelity.PHG.Mlir.FarscapeDescriptors
open Fidelity.PHG.Mlir.SmtElisionGate
open Fidelity.PHG.Mlir.RanvierMlirLowering
open Fidelity.PHG.Mlir.StorageAndCredMlirLowering

/// Canonical portable MLIR SSA value kind (1 byte) guaranteeing exact MLIR 22.1.8 operand type matching.
module MlirValKind =
    let [<Literal>] I1         = 0uy
    let [<Literal>] I8         = 1uy
    let [<Literal>] I16        = 2uy
    let [<Literal>] I32        = 3uy
    let [<Literal>] I64        = 4uy
    let [<Literal>] F32        = 5uy
    let [<Literal>] F64        = 6uy
    let [<Literal>] Index      = 7uy
    let [<Literal>] MemRefI8   = 8uy
    let [<Literal>] MemRefI64  = 9uy
    let [<Literal>] MemRefI32  = 10uy
    let [<Literal>] MemRefF64  = 11uy
    let [<Literal>] MemRefF32  = 12uy
    let [<Literal>] MemRefI16  = 13uy

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline private isIntKind (k: byte) : bool = k <= MlirValKind.I64

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline private isFloatKind (k: byte) : bool = k = MlirValKind.F32 || k = MlirValKind.F64

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline private isScalarKind (k: byte) : bool = k <= MlirValKind.Index

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline private elemKindOfMemRef (arrK: byte) : byte =
    match arrK with
    | MlirValKind.MemRefI64 -> MlirValKind.I64
    | MlirValKind.MemRefI32 -> MlirValKind.I32
    | MlirValKind.MemRefI16 -> MlirValKind.I16
    | MlirValKind.MemRefF64 -> MlirValKind.F64
    | MlirValKind.MemRefF32 -> MlirValKind.F32
    | _                     -> MlirValKind.I8

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline private intBitsOf (k: byte) : int =
    match k with
    | MlirValKind.I1  -> 1
    | MlirValKind.I8  -> 8
    | MlirValKind.I16 -> 16
    | MlirValKind.I32 -> 32
    | _               -> 64

let private writeValKind (w: MlirByteWriter) (k: byte) =
    match k with
    | MlirValKind.I1         -> w.WriteAscii("i1")
    | MlirValKind.I8         -> w.WriteAscii("i8")
    | MlirValKind.I16        -> w.WriteAscii("i16")
    | MlirValKind.I32        -> w.WriteAscii("i32")
    | MlirValKind.I64        -> w.WriteAscii("i64")
    | MlirValKind.F32        -> w.WriteAscii("f32")
    | MlirValKind.F64        -> w.WriteAscii("f64")
    | MlirValKind.Index      -> w.WriteAscii("index")
    | MlirValKind.MemRefI8   -> w.WriteAscii("memref<?xi8>")
    | MlirValKind.MemRefI16  -> w.WriteAscii("memref<?xi16>")
    | MlirValKind.MemRefI64  -> w.WriteAscii("memref<?xi64>")
    | MlirValKind.MemRefI32  -> w.WriteAscii("memref<?xi32>")
    | MlirValKind.MemRefF64  -> w.WriteAscii("memref<?xf64>")
    | MlirValKind.MemRefF32  -> w.WriteAscii("memref<?xf32>")
    | _                      -> w.WriteAscii("i64")

let private classifyPhgType (ts: PhgTypeStore) (regBits: int) (tyId: int) : byte =
    let r = ts.Find(tyId)
    let regKind = if regBits = 32 then MlirValKind.I32 else MlirValKind.I64
    let rec go (id: int) (depth: int) : byte =
        if depth > 8 then regKind
        else
            let cur = ts.Find(id)
            match ts.Kinds.[cur] with
            | PhgTypeKind.Bool -> MlirValKind.I1
            | PhgTypeKind.Int8 | PhgTypeKind.UInt8 -> MlirValKind.I8
            | PhgTypeKind.Int16 | PhgTypeKind.UInt16 -> MlirValKind.I16
            | PhgTypeKind.Int32 | PhgTypeKind.UInt32 | PhgTypeKind.Char | PhgTypeKind.Unit | PhgTypeKind.Void | PhgTypeKind.Enum | PhgTypeKind.ExprQuote -> MlirValKind.I32
            | PhgTypeKind.Int64 | PhgTypeKind.UInt64 | PhgTypeKind.FnPtr
            | PhgTypeKind.Incremental | PhgTypeKind.Signal | PhgTypeKind.Effect | PhgTypeKind.Store | PhgTypeKind.Owner -> MlirValKind.I64
            | PhgTypeKind.Int | PhgTypeKind.UInt -> regKind
            | PhgTypeKind.NativeInt | PhgTypeKind.UNativeInt | PhgTypeKind.CHandle -> MlirValKind.Index
            | PhgTypeKind.Float32 -> MlirValKind.F32
            | PhgTypeKind.Float64 | PhgTypeKind.Decimal -> MlirValKind.F64
            | PhgTypeKind.Measure -> go ts.Data0.[cur] (depth + 1)
            | PhgTypeKind.String | PhgTypeKind.ByteArray | PhgTypeKind.ReadOnlyView | PhgTypeKind.Record | PhgTypeKind.Union
            | PhgTypeKind.Tuple | PhgTypeKind.Option | PhgTypeKind.Result | PhgTypeKind.List | PhgTypeKind.Seq
            | PhgTypeKind.Map | PhgTypeKind.Set | PhgTypeKind.Async
            | PhgTypeKind.Fun ->
                MlirValKind.MemRefI8
            | PhgTypeKind.Multivector -> MlirValKind.MemRefF64
            | PhgTypeKind.Array | PhgTypeKind.View | PhgTypeKind.Arena ->
                match go ts.Data0.[cur] (depth + 1) with
                | MlirValKind.I64 | MlirValKind.MemRefI8 -> MlirValKind.MemRefI64
                | MlirValKind.I32 -> MlirValKind.MemRefI32
                | MlirValKind.I16 -> MlirValKind.MemRefI16
                | MlirValKind.F64 -> MlirValKind.MemRefF64
                | MlirValKind.F32 -> MlirValKind.MemRefF32
                | _ -> MlirValKind.MemRefI8
            | _ -> regKind
    go r 0

/// Consume settled PHG numeric width & array-cell coeffects (`SelectedWidth`, `ElemSelectedWidth`, `SelectedFlags`)
/// directly to select minimal native MLIR scalar (`i8/i16/i32/i64`) and `memref<?xi8/i16/i32/i64>` carriers!
let private classifyNodeMlirKind (rev: PhgRevision) (ts: PhgTypeStore) (regBits: int) (g: int) : byte =
    if g >= 0 && g < rev.SyntaxNodeCount then
        let fl = rev.SelectedFlags.[g]
        if (fl &&& PhgNumericFlags.Settled) <> 0uy then
            match rev.SelectedWidth.[g] with
            | 8uy  -> MlirValKind.I8
            | 16uy -> MlirValKind.I16
            | 32uy -> MlirValKind.I32
            | _    -> MlirValKind.I64
        elif (fl &&& PhgNumericFlags.ElemSettled) <> 0uy then
            match rev.ElemSelectedWidth.[g] with
            | 8uy  -> MlirValKind.MemRefI8
            | 16uy -> MlirValKind.MemRefI16
            | 32uy -> MlirValKind.MemRefI32
            | _    -> MlirValKind.MemRefI64
        else
            classifyPhgType ts regBits rev.NodeType.[g]
    else
        if regBits = 32 then MlirValKind.I32 else MlirValKind.I64

/// Returns true iff `tyId` resolves to an unsigned integer or `char` PHG type (requires `extui`/`ult`/`divui`/`remui`/`shrui`).
let private isUnsignedPhgType (ts: PhgTypeStore) (tyId: int) : bool =
    let rec go (id: int) (depth: int) : bool =
        if id < 0 || id >= ts.Count || depth > 8 then false
        else
            let cur = ts.Find(id)
            match ts.Kinds.[cur] with
            | PhgTypeKind.UInt8 | PhgTypeKind.UInt16 | PhgTypeKind.UInt32 | PhgTypeKind.UInt64
            | PhgTypeKind.UInt | PhgTypeKind.UNativeInt | PhgTypeKind.Char | PhgTypeKind.Bool -> true
            | PhgTypeKind.Measure -> go ts.Data0.[cur] (depth + 1)
            | _ -> false
    go tyId 0

/// Pure NTU range-driven unsignedness (`spec/ntu-types.md` §8): true iff `g`'s analysed range is provably non-negative (`RangeMin >= 0`) or unsigned primitive (`char`/`bool`).
[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let private isUnsignedNode (ts: PhgTypeStore) (rev: PhgRevision) (g: int) : bool =
    if g < 0 || g >= rev.SyntaxNodeCount then false
    else
        isUnsignedPhgType ts rev.NodeType.[g] ||
        (rev.SelectedFlags.[g] &&& PhgNumericFlags.Unsigned) <> 0uy ||
        (Bitset.test rev.RangeValid g && rev.RangeMin.[g] >= 0L)

/// Returns true iff array node `g`'s settled element range is provably non-negative (`[0..255]`, `[0..65535]`, etc.).
[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let private isUnsignedArrayElem (rev: PhgRevision) (g: int) : bool =
    g >= 0 && g < rev.SyntaxNodeCount && (rev.SelectedFlags.[g] &&& PhgNumericFlags.ElemUnsigned) <> 0uy

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let private spanEq (s: ReadOnlySpan<byte>) (lit: string) : bool =
    if s.Length <> lit.Length then false
    else
        let mutable i = 0
        let mutable ok = true
        while i < lit.Length && ok do
            if s.[i] <> byte lit.[i] then ok <- false
            i <- i + 1
        ok

let private hasEntryPointAttr (a: inref<ParseArena>) (attrsId: int) : bool =
    if attrsId < 0 || attrsId >= a.NodeCount then false
    else
        let an = a.Nodes.[attrsId]
        let mutable found = false
        let mutable i = 0
        while i < an.Right && not found do
            let attrN = a.Extra.[an.Left + i]
            if attrN >= 0 && attrN < a.NodeCount then
                let tok = a.Nodes.[attrN].Token
                if tok >= 0 && tok < a.TokenCount then
                    let sp = a.TokenSpan(tok)
                    if spanEq sp "EntryPoint" || spanEq sp "EntryPointAttribute" then found <- true
            i <- i + 1
        found

/// Extract extern symbol name from `[<FidelityExtern("lib", "sym")>]` attribute if present on a Binding.
let private tryExtractFidelityExternSymbol (a: inref<ParseArena>) (attrsId: int) : string option =
    match tryExtractFidelityExtern &a attrsId with
    | Some (struct (_, sym)) -> Some sym
    | None -> None

let private abiTypeToMlirKind (t: AbiTypeKind) : byte =
    match t with
    | AbiTypeKind.Bool -> MlirValKind.I1
    | AbiTypeKind.SignedInt b | AbiTypeKind.UnsignedInt b ->
        if b <= 8 then MlirValKind.I8
        elif b <= 16 then MlirValKind.I16
        elif b <= 32 then MlirValKind.I32
        else MlirValKind.I64
    | AbiTypeKind.Float b ->
        if b <= 32 then MlirValKind.F32 else MlirValKind.F64
    | AbiTypeKind.Pointer _ | AbiTypeKind.Entry _ -> MlirValKind.Index
    | AbiTypeKind.Void -> MlirValKind.I32
    | AbiTypeKind.Named _ -> MlirValKind.Index
    | AbiTypeKind.StructByValue _ -> MlirValKind.I64

let private writeAbiFnTypeSig (w: MlirByteWriter) (ps: AbiParam[]) (retTy: AbiTypeKind) =
    w.WriteByte('('B)
    for k = 0 to ps.Length - 1 do
        if k > 0 then w.WriteAscii(", ")
        writeValKind w (abiTypeToMlirKind ps.[k].Type)
    w.WriteAscii(") -> ")
    if retTy = AbiTypeKind.Void then w.WriteAscii("()")
    else writeValKind w (abiTypeToMlirKind retTy)

let private abiFnSigKey (ps: AbiParam[]) (retTy: AbiTypeKind) : string =
    let sb = System.Text.StringBuilder()
    for k = 0 to ps.Length - 1 do
        if k > 0 then sb.Append(',') |> ignore
        sb.Append(abiTypeToMlirKind ps.[k].Type) |> ignore
    sb.Append("->") |> ignore
    if retTy = AbiTypeKind.Void then sb.Append("void") |> ignore
    else sb.Append(abiTypeToMlirKind retTy) |> ignore
    sb.ToString()

let private tryParseInt64Lit (src: byte[]) (start: int) (len: int) (outVal: outref<int64>) : bool =
    if len <= 0 || start < 0 || start + len > src.Length then outVal <- 0L; false
    else
        let mutable endIdx = start + len
        while endIdx > start && (
            let c = src.[endIdx - 1]
            c = 'y'B || c = 'u'B || c = 'U'B || c = 's'B || c = 'l'B || c = 'L'B || c = 'n'B || c = 'I'B) do
            endIdx <- endIdx - 1
        if endIdx <= start then outVal <- 0L; false
        else
            let mutable i = start
            let mutable rad = 10L
            if endIdx - i >= 2 && src.[i] = '0'B then
                let c1 = src.[i + 1]
                if c1 = 'x'B || c1 = 'X'B then rad <- 16L; i <- i + 2
                elif c1 = 'b'B || c1 = 'B'B then rad <- 2L; i <- i + 2
                elif c1 = 'o'B || c1 = 'O'B then rad <- 8L; i <- i + 2
            let mutable acc = 0L
            let mutable ok = i < endIdx
            let mutable any = false
            while i < endIdx && ok do
                let c = src.[i]
                if c = '_'B then i <- i + 1
                else
                    let d =
                        if c >= '0'B && c <= '9'B then int64 (c - '0'B)
                        elif rad = 16L && c >= 'a'B && c <= 'f'B then int64 (c - 'a'B + 10uy)
                        elif rad = 16L && c >= 'A'B && c <= 'F'B then int64 (c - 'A'B + 10uy)
                        else -1L
                    if d < 0L || d >= rad then ok <- false
                    else
                        any <- true
                        acc <- acc * rad + d
                        i <- i + 1
            if ok && any then outVal <- acc; true else outVal <- 0L; false

let private tryParseFloat64Lit (src: byte[]) (start: int) (len: int) (outVal: outref<float>) : bool =
    if len <= 0 || start < 0 || start + len > src.Length then outVal <- 0.0; false
    else
        let mutable endIdx = start + len
        while endIdx > start && (let c = src.[endIdx - 1] in c = 'f'B || c = 'F'B || c = 'm'B || c = 'M'B) do
            endIdx <- endIdx - 1
        let mutable consumed = 0
        if System.Buffers.Text.Utf8Parser.TryParse(ReadOnlySpan<byte>(src, start, endIdx - start), &outVal, &consumed) then
            true
        else
            outVal <- 0.0; false

/// Summary statistics for a direct postorder MLIR emission pass.
[<Struct>]
type MlirEmitStats =
    val EmittedBytes: int
    val EmittedFunctions: int
    val EmittedGlobals: int
    val EmittedSsaValues: int
    val HasEntryPoint: bool
    new(emittedBytes, emittedFunctions, emittedGlobals, emittedSsaValues, hasEntryPoint) =
        { EmittedBytes = emittedBytes; EmittedFunctions = emittedFunctions
          EmittedGlobals = emittedGlobals; EmittedSsaValues = emittedSsaValues
          HasEntryPoint = hasEntryPoint }

/// Reusable pooled workspace for direct postorder `Fidelity.PHG` -> Portable MLIR emission (`0.000 B/srcB` pooled!).
[<Sealed>]
type MlirEmitterWorkspace(?initialNodes: int, ?initialBytes: int) =
    let initN = max 512 (defaultArg initialNodes 4096)
    let writer = MlirByteWriter(defaultArg initialBytes 32768)
    let mutable defSsa = GC.AllocateUninitializedArray<int> initN
    let mutable defKind = GC.AllocateUninitializedArray<byte> initN
    let mutable defIsSlot = GC.AllocateUninitializedArray<byte> initN // 0=SSA, 1=0D local alloca, 2=module global memref<1xT>, 3=1D local memref<1xmemref<?xi8>>
    let mutable defTypeOverride = GC.AllocateUninitializedArray<int> initN
    let mutable defRetKindOverride = GC.AllocateUninitializedArray<byte> initN
    let mutable fnParamStart = GC.AllocateUninitializedArray<int> initN
    let mutable fnParamCount = GC.AllocateUninitializedArray<int> initN
    let mutable fnRetKind = GC.AllocateUninitializedArray<byte> initN
    let mutable fnIsTop = GC.AllocateUninitializedArray<byte> initN // 1=top fn/val, 2=top mutable global, 3=lifted local fn
    let mutable fnParamKinds = GC.AllocateUninitializedArray<byte> 512
    let mutable fnParamKindsCount = 0
    let mutable topFuncs = GC.AllocateUninitializedArray<int> 256
    let mutable mutGlobals = GC.AllocateUninitializedArray<int> 128
    let mutable argSsaScratch = GC.AllocateUninitializedArray<int> 256
    let mutable argKindScratch = GC.AllocateUninitializedArray<byte> 256
    let mutable argLocalScratch = GC.AllocateUninitializedArray<int> 256
    let mutable matchPlanByNode = GC.AllocateUninitializedArray<int> initN
    let mutable collOpByNode = GC.AllocateUninitializedArray<int> initN
    let switchCaseScratch = GC.AllocateUninitializedArray<int> 64
    let seqInitBinds = GC.AllocateUninitializedArray<int> 16
    let seqPreStmts = GC.AllocateUninitializedArray<int> 16
    let seqPostStmts = GC.AllocateUninitializedArray<int> 16
    let seqLocalSlots = GC.AllocateUninitializedArray<int> 16
    let seqLocalKinds = GC.AllocateUninitializedArray<byte> 16

    // Phase 5 zero-alloc lifted entity tables (closures, local fns, lazy thunks, seq state machines, param-use flags)
    let mutable localFnIds = GC.AllocateUninitializedArray<int> 128
    let mutable localFnCapStart = GC.AllocateUninitializedArray<int> initN
    let mutable localFnCapCount = GC.AllocateUninitializedArray<int> initN
    let mutable closureIds = GC.AllocateUninitializedArray<int> 128
    let mutable closureIdByNode = GC.AllocateUninitializedArray<int> initN
    let mutable lazyIds = GC.AllocateUninitializedArray<int> 128
    let mutable lazyIdByNode = GC.AllocateUninitializedArray<int> initN
    let mutable seqIds = GC.AllocateUninitializedArray<int> 128
    let mutable seqIdByNode = GC.AllocateUninitializedArray<int> initN
    let mutable liftedCapDefs = GC.AllocateUninitializedArray<int> 512
    let mutable liftedCapKinds = GC.AllocateUninitializedArray<byte> 512
    let mutable liftedCapCount = 0
    let mutable nodeRefCount = GC.AllocateUninitializedArray<int> initN
    let mutable nodeIsCapturedMut = GC.AllocateUninitializedArray<byte> initN
    let mutable recordFieldDefNodes = GC.AllocateUninitializedArray<int> 256
    let mutable recordFieldDefCount = 0
    let mutable unionCaseDefNodes = GC.AllocateUninitializedArray<int> 256
    let mutable unionCaseDefCount = 0
    let unsupportedDiagnostics = ResizeArray<string>()
    let externLibraries = ResizeArray<string>()
    let mutable cachedCtx : obj = null

    member _.Writer = writer
    member _.UnsupportedDiagnostics = unsupportedDiagnostics
    member _.ExternLibraries = externLibraries
    member _.CachedCtx with get() = cachedCtx and set v = cachedCtx <- v
    member _.DefSsa = defSsa
    member _.DefKind = defKind
    member _.DefIsSlot = defIsSlot
    member _.DefTypeOverride = defTypeOverride
    member _.DefRetKindOverride = defRetKindOverride
    member _.FnParamStart = fnParamStart
    member _.FnParamCount = fnParamCount
    member _.FnRetKind = fnRetKind
    member _.FnIsTop = fnIsTop
    member _.FnParamKinds = fnParamKinds
    member _.FnParamKindsCount with get() = fnParamKindsCount and set v = fnParamKindsCount <- v
    member _.TopFuncs = topFuncs
    member _.MutGlobals = mutGlobals
    member _.ArgSsaScratch = argSsaScratch
    member _.ArgKindScratch = argKindScratch
    member _.ArgLocalScratch = argLocalScratch
    member _.MatchPlanByNode = matchPlanByNode
    member _.CollOpByNode = collOpByNode
    member _.SwitchCaseScratch = switchCaseScratch
    member _.SeqInitBinds = seqInitBinds
    member _.SeqPreStmts = seqPreStmts
    member _.SeqPostStmts = seqPostStmts
    member _.SeqLocalSlots = seqLocalSlots
    member _.SeqLocalKinds = seqLocalKinds
    member _.LocalFnIds = localFnIds
    member _.LocalFnCapStart = localFnCapStart
    member _.LocalFnCapCount = localFnCapCount
    member _.ClosureIds = closureIds
    member _.ClosureIdByNode = closureIdByNode
    member _.LazyIds = lazyIds
    member _.LazyIdByNode = lazyIdByNode
    member _.SeqIds = seqIds
    member _.SeqIdByNode = seqIdByNode
    member _.LiftedCapDefs = liftedCapDefs
    member _.LiftedCapKinds = liftedCapKinds
    member _.LiftedCapCount with get() = liftedCapCount and set v = liftedCapCount <- v
    member _.NodeRefCount = nodeRefCount
    member _.NodeIsCapturedMut = nodeIsCapturedMut
    member _.RecordFieldDefNodes = recordFieldDefNodes
    member _.RecordFieldDefCount with get() = recordFieldDefCount and set v = recordFieldDefCount <- v
    member _.UnionCaseDefNodes = unionCaseDefNodes
    member _.UnionCaseDefCount with get() = unionCaseDefCount and set v = unionCaseDefCount <- v

    member _.EnsureNodes(n: int) =
        if defSsa.Length < n then
            let cap = max n (defSsa.Length * 2)
            defSsa <- GC.AllocateUninitializedArray<int> cap
            defKind <- GC.AllocateUninitializedArray<byte> cap
            defIsSlot <- GC.AllocateUninitializedArray<byte> cap
            defTypeOverride <- GC.AllocateUninitializedArray<int> cap
            defRetKindOverride <- GC.AllocateUninitializedArray<byte> cap
            fnParamStart <- GC.AllocateUninitializedArray<int> cap
            fnParamCount <- GC.AllocateUninitializedArray<int> cap
            fnRetKind <- GC.AllocateUninitializedArray<byte> cap
            fnIsTop <- GC.AllocateUninitializedArray<byte> cap
            matchPlanByNode <- GC.AllocateUninitializedArray<int> cap
            collOpByNode <- GC.AllocateUninitializedArray<int> cap
            localFnCapStart <- GC.AllocateUninitializedArray<int> cap
            localFnCapCount <- GC.AllocateUninitializedArray<int> cap
            closureIdByNode <- GC.AllocateUninitializedArray<int> cap
            lazyIdByNode <- GC.AllocateUninitializedArray<int> cap
            seqIdByNode <- GC.AllocateUninitializedArray<int> cap
            nodeRefCount <- GC.AllocateUninitializedArray<int> cap
            nodeIsCapturedMut <- GC.AllocateUninitializedArray<byte> cap

    member _.EnsureTopFuncs(need: int) =
        if topFuncs.Length < need then
            let cap = max need (topFuncs.Length * 2)
            let next = GC.AllocateUninitializedArray<int> cap
            Array.Copy(topFuncs, 0, next, 0, topFuncs.Length)
            topFuncs <- next

    member _.EnsureMutGlobals(need: int) =
        if mutGlobals.Length < need then
            let cap = max need (mutGlobals.Length * 2)
            let next = GC.AllocateUninitializedArray<int> cap
            Array.Copy(mutGlobals, 0, next, 0, mutGlobals.Length)
            mutGlobals <- next

    member _.EnsureLocalFns(need: int) =
        if localFnIds.Length < need then
            let cap = max need (localFnIds.Length * 2)
            let next = GC.AllocateUninitializedArray<int> cap
            Array.Copy(localFnIds, 0, next, 0, localFnIds.Length)
            localFnIds <- next

    member _.EnsureClosures(need: int) =
        if closureIds.Length < need then
            let cap = max need (closureIds.Length * 2)
            let next = GC.AllocateUninitializedArray<int> cap
            Array.Copy(closureIds, 0, next, 0, closureIds.Length)
            closureIds <- next

    member _.EnsureLazys(need: int) =
        if lazyIds.Length < need then
            let cap = max need (lazyIds.Length * 2)
            let next = GC.AllocateUninitializedArray<int> cap
            Array.Copy(lazyIds, 0, next, 0, lazyIds.Length)
            lazyIds <- next

    member _.EnsureSeqs(need: int) =
        if seqIds.Length < need then
            let cap = max need (seqIds.Length * 2)
            let next = GC.AllocateUninitializedArray<int> cap
            Array.Copy(seqIds, 0, next, 0, seqIds.Length)
            seqIds <- next

    member _.EnsureLiftedCaps(need: int) =
        if liftedCapDefs.Length < need then
            let cap = max need (liftedCapDefs.Length * 2)
            let nd = GC.AllocateUninitializedArray<int> cap
            let nk = GC.AllocateUninitializedArray<byte> cap
            Array.Copy(liftedCapDefs, 0, nd, 0, liftedCapCount)
            Array.Copy(liftedCapKinds, 0, nk, 0, liftedCapCount)
            liftedCapDefs <- nd
            liftedCapKinds <- nk

    member _.EnsureParamKinds(need: int) =
        if fnParamKinds.Length < need then
            let cap = max need (fnParamKinds.Length * 2)
            let next = GC.AllocateUninitializedArray<byte> cap
            Array.Copy(fnParamKinds, 0, next, 0, fnParamKindsCount)
            fnParamKinds <- next

    member _.EnsureArgScratch(need: int) =
        if argSsaScratch.Length < need then
            let cap = max need (argSsaScratch.Length * 2)
            let ns = GC.AllocateUninitializedArray<int> cap
            let nk = GC.AllocateUninitializedArray<byte> cap
            let nl = GC.AllocateUninitializedArray<int> cap
            Array.Copy(argSsaScratch, 0, ns, 0, argSsaScratch.Length)
            Array.Copy(argKindScratch, 0, nk, 0, argKindScratch.Length)
            Array.Copy(argLocalScratch, 0, nl, 0, argLocalScratch.Length)
            argSsaScratch <- ns
            argKindScratch <- nk
            argLocalScratch <- nl

    member _.EnsureRecordFields(need: int) =
        if recordFieldDefNodes.Length < need then
            let cap = max need (recordFieldDefNodes.Length * 2)
            let next = GC.AllocateUninitializedArray<int> cap
            Array.Copy(recordFieldDefNodes, 0, next, 0, recordFieldDefCount)
            recordFieldDefNodes <- next

    member _.EnsureUnionCases(need: int) =
        if unionCaseDefNodes.Length < need then
            let cap = max need (unionCaseDefNodes.Length * 2)
            let next = GC.AllocateUninitializedArray<int> cap
            Array.Copy(unionCaseDefNodes, 0, next, 0, unionCaseDefCount)
            unionCaseDefNodes <- next

/// Internal direct postorder MLIR emitter context (zero Map, zero PSG, zero zipper, 0.000 B/srcB pooled!).
[<Sealed>]
type private EmitterCtx(ws: MlirEmitterWorkspace) =
    let w = ws.Writer
    let mutable rev : PhgRevision = Unchecked.defaultof<PhgRevision>
    let mutable arenas : ParseArena[] = Array.empty
    let mutable ts : PhgTypeStore = Unchecked.defaultof<PhgTypeStore>
    let mutable layouts : PhgLayoutStore = Unchecked.defaultof<PhgLayoutStore>
    let mutable smtElision : SmtElisionResult = SmtElisionResult.Empty
    let mutable sn = 0
    let mutable regBits = 64
    let mutable regKind = MlirValKind.I64

    let mutable nextSsa = 0
    let mutable totalSsa = 0
    let mutable emittedFns = 0
    let mutable topFuncCount = 0
    let mutable mutGlobalCount = 0
    let mutable localFnCount = 0
    let mutable closureCount = 0
    let mutable lazyCount = 0
    let mutable seqCount = 0
    let mutable entryBindingG = -1
    let mutable usesStdout = false
    let mutable usesStderr = false
    let mutable usesArgv = false
    let mutable usesFreeRaw = false
    let mutable usesRefBoxing = false
    let mutable usesRef16Boxing = false
    let mutable usesRef32Boxing = false
    let mutable usesRef64Boxing = false
    let mutable usesSignals = false
    let mutable usesSignalClosures = false
    let mutable usesSignalsExtended = false
    let mutable usesAtomicFence = false
    let mutable usesSha1 = false
    let mutable usesBase64 = false
    let mutable usesMbs = false
    let mutable usesNss = false
    let mutable usesCredAuth = false
    let outlinedInvokeSigs = System.Collections.Generic.Dictionary<string, struct (byte[] * byte * bool)>(System.StringComparer.Ordinal)
    let outlinedInvokeOrder = ResizeArray<string>()
    let mutable emittingOutlinedInvoke = false
    let needsDivGuardSites = System.Collections.Generic.HashSet<int>()
    let mutable inIncrComp = false
    let incrCompSet = System.Collections.Generic.HashSet<int>()
    let mutable usesSeqRuntime = false
    let mutable usesFormatInt = false
    let mutable usesFormatFloat = false
    let mutable usesStrConcat2 = false
    let mutable usesStrEq = false
    let mutable usesStdin = false
    let mutable usesStrContains = false
    let mutable usesParseInt = false
    let mutable usesParseFloat = false
    let mutable usesTimeRuntime = false
    let mutable usesListRuntime = false
    let mutable usesMapRuntime = false
    let mutable usesSetRuntime = false
    let mutable usesStrConcat = false
    let mutable usesBitsEq = false
    let mutable usesAsyncRuntime = false
    let mutable usesCstrZeroCopy = false
    let mutable usesViewFromRaw = false
    let asyncIds = ResizeArray<int>(16)
    let escapingTopFuncs = System.Collections.Generic.HashSet<int>()
    let externDescByKey = System.Collections.Generic.Dictionary<string, Result<FarscapeFunctionDesc, string>>(StringComparer.Ordinal)
    let callbackContractByName = System.Collections.Generic.Dictionary<string, FarscapeCallbackContract>(StringComparer.Ordinal)
    let callbackContractBySlot = System.Collections.Generic.Dictionary<string, FarscapeCallbackContract>(StringComparer.Ordinal)
    let readOnlyBufBySlot = System.Collections.Generic.Dictionary<string, FarscapeReadOnlyBufferDesc>(StringComparer.Ordinal)
    let borrowedResultByBinding = System.Collections.Generic.Dictionary<string, FarscapeBorrowedResultDesc>(StringComparer.Ordinal)
    let bindingByShortKey = System.Collections.Generic.Dictionary<string, int>(StringComparer.Ordinal)
    let fnPtrSymByBinding = System.Collections.Generic.Dictionary<int, string>()
    let fnPtrTargetByBinding = System.Collections.Generic.Dictionary<int, int>()
    let fnPtrTargetSet = System.Collections.Generic.HashSet<int>()
    let arenaPosSsa = System.Collections.Generic.Dictionary<int, int>()
    let mutable usedPartialIntrinsics = 0UL
    let mutable usedSeqPartials = 0u
    let mutable lastEmittedRetKind = 255uy
    let mutable curFnRootG = -1
    let mutable argTop = 0

    member _.Bind(res: CheckResult, platform: PlatformProfile, smt: inref<SmtElisionResult>) =
        rev <- res.Revision
        arenas <- res.FileArenas
        ts <- rev.Types
        layouts <- rev.Layouts
        smtElision <- smt
        sn <- rev.SyntaxNodeCount
        regBits <- if platform.IsValid then platform.RegisterBits else 64
        regKind <- if regBits = 32 then MlirValKind.I32 else MlirValKind.I64
        nextSsa <- 0
        totalSsa <- 0
        emittedFns <- 0
        topFuncCount <- 0
        mutGlobalCount <- 0
        localFnCount <- 0
        closureCount <- 0
        lazyCount <- 0
        seqCount <- 0
        entryBindingG <- -1
        usesStdout <- false
        usesStderr <- false
        usesArgv <- false
        usesFreeRaw <- false
        usesRefBoxing <- false
        usesRef16Boxing <- false
        usesRef32Boxing <- false
        usesRef64Boxing <- false
        usesSignals <- false
        usesSignalClosures <- false
        usesSignalsExtended <- false
        usesAtomicFence <- false
        usesSha1 <- false
        usesBase64 <- false
        usesMbs <- false
        usesNss <- false
        usesCredAuth <- false
        outlinedInvokeSigs.Clear()
        outlinedInvokeOrder.Clear()
        emittingOutlinedInvoke <- false
        needsDivGuardSites.Clear()
        inIncrComp <- false
        incrCompSet.Clear()
        usesSeqRuntime <- false
        usesFormatInt <- false
        usesFormatFloat <- false
        usesStrConcat2 <- false
        usesStrEq <- false
        usesStdin <- false
        usesStrContains <- false
        usesParseInt <- false
        usesParseFloat <- false
        usesTimeRuntime <- false
        usesListRuntime <- false
        usesMapRuntime <- false
        usesSetRuntime <- false
        usesStrConcat <- false
        usesBitsEq <- false
        usesAsyncRuntime <- false
        usesCstrZeroCopy <- false
        usesViewFromRaw <- false
        asyncIds.Clear()
        escapingTopFuncs.Clear()
        externDescByKey.Clear()
        callbackContractByName.Clear()
        callbackContractBySlot.Clear()
        readOnlyBufBySlot.Clear()
        borrowedResultByBinding.Clear()
        bindingByShortKey.Clear()
        fnPtrSymByBinding.Clear()
        fnPtrTargetByBinding.Clear()
        fnPtrTargetSet.Clear()
        arenaPosSsa.Clear()
        usedPartialIntrinsics <- 0UL
        usedSeqPartials <- 0u
        lastEmittedRetKind <- 255uy
        curFnRootG <- -1
        argTop <- 0

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member private _.FreshSsa() : int =
        let s = nextSsa
        nextSsa <- s + 1
        totalSsa <- totalSsa + 1
        s

    /// Record a fail-closed witnessing diagnostic (`clef-lang-spec/spec/conformance.md §5`):
    /// unsupported constructs must NEVER silently miscompile to zero values!
    member private _.RecordUnsupported(g: int, detail: string) =
        if ws.UnsupportedDiagnostics.Count < 32 then
            let msg = $"PHG_WITNESS_UNSUPPORTED: {detail} (node {g})"
            let mutable dup = false
            for i = 0 to ws.UnsupportedDiagnostics.Count - 1 do
                if ws.UnsupportedDiagnostics.[i] = msg then dup <- true
            if not dup then ws.UnsupportedDiagnostics.Add(msg)

    /// Check whether global node `g` lies inside the syntax subtree rooted at `rootG` (O(depth), 0 alloc).
    member private _.IsDescendantOf(g: int, rootG: int) : bool =
        let mutable cur = g
        let mutable found = false
        let mutable steps = 0
        while cur >= 0 && cur < sn && not found && steps < 64 do
            if cur = rootG then found <- true
            else cur <- rev.Parent.[cur]
            steps <- steps + 1
        found

    member private _.ResolveArenaPosSsa(exprG: int) : int =
        let mutable cur = exprG
        let mutable pos = -1
        let mutable hops = 0
        while cur >= 0 && cur < sn && pos < 0 && hops < 12 do
            hops <- hops + 1
            match arenaPosSsa.TryGetValue(cur) with
            | true, s -> pos <- s
            | false, _ ->
                let f = int rev.NodeFile.[cur]
                let a = arenas.[f]
                let n = a.Nodes.[rev.SyntaxOrigin.[cur]]
                match rev.NodeKind.[cur] with
                | NodeKind.ExprAddressOf | NodeKind.ExprParen | NodeKind.ExprTyped when n.Left >= 0 && n.Left < a.NodeCount ->
                    cur <- rev.FileNodeBases.[f] + n.Left
                | NodeKind.ExprIdent | NodeKind.ExprLongIdent ->
                    cur <- rev.RefTarget.[cur]
                | _ -> cur <- -1
        pos

    /// Allocate a packed `memref<?xf64>` holding exactly `|beta|` slots (`spec/grade-discipline.md` §5.1, §7.6).
    member private this.EmitPackedMvAlloc(indent: int, slotCount: int) : int =
        let nSlots = max 1 slotCount
        let cN = this.FreshSsa()
        w.WriteIndent(indent); w.WriteSsa(cN); w.WriteAscii(" = arith.constant "); w.WriteInt(nSlots); w.WriteAscii(" : index\n")
        let dst = this.FreshSsa()
        w.WriteIndent(indent); w.WriteSsa(dst); w.WriteAscii(" = memref.alloc("); w.WriteSsa(cN); w.WriteAscii(") : memref<?xf64>\n")
        dst

    /// Emit sparse packed multivector addition (`isSub = false`) or subtraction (`isSub = true`) over settled supports.
    member private this.EmitPackedMvAddSub(indent: int, aS: int, betaA: uint64, bS: int, betaB: uint64, betaOut: uint64, isSub: bool) : int =
        let outCount = PhgGradeMath.popcount64 betaOut
        let dst = this.EmitPackedMvAlloc(indent, outCount)
        for blade = 0 to 63 do
            if ((betaOut >>> blade) &&& 1UL) <> 0UL then
                let sOut = PhgGradeMath.packedSlotOf betaOut blade
                let sA = PhgGradeMath.packedSlotOf betaA blade
                let sB = PhgGradeMath.packedSlotOf betaB blade
                let v =
                    if sA >= 0 && sB >= 0 then
                        let ia = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(ia); w.WriteAscii(" = arith.constant "); w.WriteInt(sA); w.WriteAscii(" : index\n")
                        let va = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(va); w.WriteAscii(" = memref.load "); w.WriteSsa(aS); w.WriteByte('['B); w.WriteSsa(ia); w.WriteAscii("] : memref<?xf64>\n")
                        let ib = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(ib); w.WriteAscii(" = arith.constant "); w.WriteInt(sB); w.WriteAscii(" : index\n")
                        let vb = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(vb); w.WriteAscii(" = memref.load "); w.WriteSsa(bS); w.WriteByte('['B); w.WriteSsa(ib); w.WriteAscii("] : memref<?xf64>\n")
                        let r = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(if isSub then " = arith.subf " else " = arith.addf ")
                        w.WriteSsa(va); w.WriteAscii(", "); w.WriteSsa(vb); w.WriteAscii(" : f64\n")
                        r
                    elif sA >= 0 then
                        let ia = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(ia); w.WriteAscii(" = arith.constant "); w.WriteInt(sA); w.WriteAscii(" : index\n")
                        let va = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(va); w.WriteAscii(" = memref.load "); w.WriteSsa(aS); w.WriteByte('['B); w.WriteSsa(ia); w.WriteAscii("] : memref<?xf64>\n")
                        va
                    elif sB >= 0 then
                        let ib = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(ib); w.WriteAscii(" = arith.constant "); w.WriteInt(sB); w.WriteAscii(" : index\n")
                        let vb = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(vb); w.WriteAscii(" = memref.load "); w.WriteSsa(bS); w.WriteByte('['B); w.WriteSsa(ib); w.WriteAscii("] : memref<?xf64>\n")
                        if isSub then
                            let neg = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(neg); w.WriteAscii(" = arith.negf "); w.WriteSsa(vb); w.WriteAscii(" : f64\n")
                            neg
                        else vb
                    else
                        this.EmitZeroValue(indent, MlirValKind.F64)
                let io = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(io); w.WriteAscii(" = arith.constant "); w.WriteInt(sOut); w.WriteAscii(" : index\n")
                w.WriteIndent(indent); w.WriteAscii("memref.store "); w.WriteSsa(v); w.WriteAscii(", "); w.WriteSsa(dst); w.WriteByte('['B); w.WriteSsa(io); w.WriteAscii("] : memref<?xf64>\n")
        dst

    /// Emit sparse compile-time Cayley-elaborated multivector product (`prodKind`: 0=gp, 1=outer, 2=inner, 3=regressive).
    member private this.EmitPackedMvProduct(indent: int, algId: int, aS: int, betaA: uint64, bS: int, betaB: uint64, betaOut: uint64, prodKind: int) : int =
        let outCount = PhgGradeMath.popcount64 betaOut
        let dst = this.EmitPackedMvAlloc(indent, outCount)
        if outCount = 0 || algId < 0 || algId >= rev.Grades.AlgebraCount then
            let z = this.EmitZeroValue(indent, MlirValKind.F64)
            let c0 = this.EmitZeroValue(indent, MlirValKind.Index)
            w.WriteIndent(indent); w.WriteAscii("memref.store "); w.WriteSsa(z); w.WriteAscii(", "); w.WriteSsa(dst); w.WriteByte('['B); w.WriteSsa(c0); w.WriteAscii("] : memref<?xf64>\n")
            dst
        else
            let alg = rev.Grades.Algebras.[algId]
            let lim = alg.BladeCount
            let full = lim - 1
            // Preload packed operand slots once (zero redundant loads!)
            let nA = PhgGradeMath.popcount64 betaA
            let nB = PhgGradeMath.popcount64 betaB
            let aLoaded = Array.create nA -1
            let bLoaded = Array.create nB -1
            for s = 0 to nA - 1 do
                let idx = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(idx); w.WriteAscii(" = arith.constant "); w.WriteInt(s); w.WriteAscii(" : index\n")
                let lv = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(lv); w.WriteAscii(" = memref.load "); w.WriteSsa(aS); w.WriteByte('['B); w.WriteSsa(idx); w.WriteAscii("] : memref<?xf64>\n")
                aLoaded.[s] <- lv
            for s = 0 to nB - 1 do
                let idx = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(idx); w.WriteAscii(" = arith.constant "); w.WriteInt(s); w.WriteAscii(" : index\n")
                let lv = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(lv); w.WriteAscii(" = memref.load "); w.WriteSsa(bS); w.WriteByte('['B); w.WriteSsa(idx); w.WriteAscii("] : memref<?xf64>\n")
                bLoaded.[s] <- lv
            let outAcc = Array.create outCount -1
            for ba = 0 to lim - 1 do
                if ((betaA >>> ba) &&& 1UL) <> 0UL then
                    let sA = PhgGradeMath.packedSlotOf betaA ba
                    for bb = 0 to lim - 1 do
                        if ((betaB >>> bb) &&& 1UL) <> 0UL then
                            let sB = PhgGradeMath.packedSlotOf betaB bb
                            let struct (admit, outBlade, sgn) =
                                if prodKind = 3 then
                                    let ca, cb = full ^^^ ba, full ^^^ bb
                                    if (ca &&& cb) = 0 then
                                        let sg = PhgGradeMath.cayleySign &alg ca cb
                                        struct (sg <> 0, full ^^^ (ca ^^^ cb), sg)
                                    else struct (false, 0, 0)
                                else
                                    let okRule =
                                        if prodKind = 1 then (ba &&& bb) = 0
                                        elif prodKind = 2 then let c = ba &&& bb in (c = ba || c = bb)
                                        else true
                                    if okRule then
                                        let sg = PhgGradeMath.cayleySign &alg ba bb
                                        struct (sg <> 0, ba ^^^ bb, sg)
                                    else struct (false, 0, 0)
                            if admit then
                                let sOut = PhgGradeMath.packedSlotOf betaOut outBlade
                                if sOut >= 0 && sOut < outCount then
                                    let prod = this.FreshSsa()
                                    w.WriteIndent(indent); w.WriteSsa(prod); w.WriteAscii(" = arith.mulf ")
                                    w.WriteSsa(aLoaded.[sA]); w.WriteAscii(", "); w.WriteSsa(bLoaded.[sB]); w.WriteAscii(" : f64\n")
                                    let term =
                                        if sgn < 0 then
                                            let ng = this.FreshSsa()
                                            w.WriteIndent(indent); w.WriteSsa(ng); w.WriteAscii(" = arith.negf "); w.WriteSsa(prod); w.WriteAscii(" : f64\n")
                                            ng
                                        else prod
                                    if outAcc.[sOut] < 0 then
                                        outAcc.[sOut] <- term
                                    else
                                        let acc = this.FreshSsa()
                                        w.WriteIndent(indent); w.WriteSsa(acc); w.WriteAscii(" = arith.addf ")
                                        w.WriteSsa(outAcc.[sOut]); w.WriteAscii(", "); w.WriteSsa(term); w.WriteAscii(" : f64\n")
                                        outAcc.[sOut] <- acc
            for s = 0 to outCount - 1 do
                let v = if outAcc.[s] >= 0 then outAcc.[s] else this.EmitZeroValue(indent, MlirValKind.F64)
                let idx = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(idx); w.WriteAscii(" = arith.constant "); w.WriteInt(s); w.WriteAscii(" : index\n")
                w.WriteIndent(indent); w.WriteAscii("memref.store "); w.WriteSsa(v); w.WriteAscii(", "); w.WriteSsa(dst); w.WriteByte('['B); w.WriteSsa(idx); w.WriteAscii("] : memref<?xf64>\n")
            dst

    member private _.ExtractBindingNameSpan(bG: int) : ReadOnlySpan<byte> =
        let f = int rev.NodeFile.[bG]
        let a = arenas.[f]
        let bn = a.Nodes.[rev.SyntaxOrigin.[bG]]
        if bn.Right >= 1 then
            let hp = a.Extra.[bn.Left]
            if hp >= 0 && hp < a.NodeCount then
                let pn = a.Nodes.[hp]
                let tokIdx =
                    match byte (pn.Header &&& 0xFF) with
                    | NodeKind.PatNamed -> pn.Token
                    | NodeKind.PatLongIdent ->
                        let fl = byte ((pn.Header >>> 8) &&& 0xFF)
                        if fl = 0uy && pn.Right >= 1 then a.Extra.[pn.Left + pn.Right - 1]
                        elif (fl = 1uy || fl = 2uy) && pn.Right >= 1 then
                            let h = a.Extra.[pn.Left]
                            if h >= 0 && h < a.NodeCount then a.Nodes.[h].Token else -1
                        else pn.Token
                    | _ -> -1
                if tokIdx >= 0 && tokIdx < a.TokenCount then a.TokenSpan(tokIdx)
                else ReadOnlySpan<byte>.Empty
            else ReadOnlySpan<byte>.Empty
        else ReadOnlySpan<byte>.Empty

    member private this.WriteBindingSymbol(bG: int) =
        w.WriteByte('@'B)
        let sp = this.ExtractBindingNameSpan(bG)
        if sp.Length > 0 then w.WriteEscapedSymbol(sp) else w.WriteAscii("fn")
        w.WriteByte('_'B)
        w.WriteInt(bG)

    /// Look up an active in-scope SSA variable by UTF-8 name span (for `p.Field` `ExprLongIdent` receivers).
    member private _.FindActiveDefByName(f: int, nameSpan: ReadOnlySpan<byte>) : int =
        let a = arenas.[f]
        let baseId = rev.FileNodeBases.[f]
        let mutable found = -1
        let mutable loc = a.NodeCount - 1
        while loc >= 0 && found < 0 do
            let g = baseId + loc
            if ws.DefSsa.[g] >= 0 then
                let nd = a.Nodes.[loc]
                let nk = byte (nd.Header &&& 0xFF)
                let tok =
                    if nk = NodeKind.PatNamed then nd.Token
                    elif nk = NodeKind.PatLongIdent && byte ((nd.Header >>> 8) &&& 0xFF) = 0uy && nd.Right >= 1 then a.Extra.[nd.Left + nd.Right - 1]
                    else -1
                if tok >= 0 && tok < a.TokenCount && a.TokenSpan(tok).SequenceEqual(nameSpan) then
                    found <- g
            loc <- loc - 1
        found

    /// Resolve a record field name span to its exact `(byteOffset, valKind, fieldPhgType)` from `PhgLayoutStore`.
    member private _.ResolveRecordFieldFull(recordTyId: int, fieldName: ReadOnlySpan<byte>) : struct (int * byte * int) =
        let rTy = ts.Find(recordTyId)
        let fStart = if rTy >= 0 && rTy < layouts.TypeCount then layouts.FieldStart.[rTy] else 0
        let fCnt = if rTy >= 0 && rTy < layouts.TypeCount then layouts.FieldCount.[rTy] else 0
        let mutable exactIdx = -1
        let mutable exactRfG = -1
        let mutable fallbackIdx = -1
        let mutable fallbackRfG = -1
        let mutable fallbackFieldTy = -1
        let mutable fallbackParentTy = -1
        let mutable i = 0
        while i < ws.RecordFieldDefCount && exactIdx < 0 do
            let rfG = ws.RecordFieldDefNodes.[i]
            let f = int rev.NodeFile.[rfG]
            let a = arenas.[f]
            let rfn = a.Nodes.[rev.SyntaxOrigin.[rfG]]
            let fNameTok = rfn.Header >>> 16
            let tok = if fNameTok > 0 && fNameTok < a.TokenCount then fNameTok else rfn.Token
            if tok >= 0 && tok < a.TokenCount && a.TokenSpan(tok).SequenceEqual(fieldName) then
                let pG = rev.Parent.[rfG]
                if pG >= 0 && pG < sn then
                    let pn = a.Nodes.[rev.SyntaxOrigin.[pG]]
                    let rfLoc = rev.SyntaxOrigin.[rfG]
                    let mutable ord = -1
                    for j = 0 to pn.Right - 1 do
                        if a.Extra.[pn.Left + j] = rfLoc then ord <- j
                    if ord >= 0 then
                        let pTy = ts.Find(rev.NodeType.[pG])
                        // Prefer user-defined records (later files) over prelude records when falling back on a TypeVar receiver!
                        fallbackIdx <- ord
                        fallbackRfG <- rfG
                        fallbackFieldTy <- rev.NodeType.[rfG]
                        fallbackParentTy <- pTy
                        if rTy >= 0 && pTy = rTy then
                            exactIdx <- ord
                            exactRfG <- rfG
            i <- i + 1
        let matchedIdx = if exactIdx >= 0 then exactIdx else fallbackIdx
        let matchedRfG = if exactIdx >= 0 then exactRfG else fallbackRfG
        let fieldKindOf (fTy: int) : byte =
            if matchedRfG >= 0 && matchedRfG < sn && (rev.SelectedFlags.[matchedRfG] &&& PhgNumericFlags.ElemSettled) <> 0uy then
                classifyNodeMlirKind rev ts regBits matchedRfG
            else
                classifyPhgType ts regBits fTy
        if matchedIdx >= 0 && matchedIdx < fCnt then
            let off = layouts.FieldOffsets.[fStart + matchedIdx]
            let fTy = layouts.FieldTypes.[fStart + matchedIdx]
            let fk = fieldKindOf fTy
            struct (off, fk, fTy)
        elif matchedIdx >= 0 && fallbackParentTy >= 0 && fallbackParentTy < layouts.TypeCount && matchedIdx < layouts.FieldCount.[fallbackParentTy] then
            let fbStart = layouts.FieldStart.[fallbackParentTy]
            let off = layouts.FieldOffsets.[fbStart + matchedIdx]
            let fTy = layouts.FieldTypes.[fbStart + matchedIdx]
            let fk = fieldKindOf fTy
            struct (off, fk, fTy)
        elif matchedIdx >= 0 then
            let fk = if fallbackFieldTy >= 0 then fieldKindOf fallbackFieldTy else regKind
            struct (matchedIdx * 8, fk, fallbackFieldTy)
        else
            struct (0, regKind, -1)

    /// Resolve a record field name span to its exact `(byteOffset, valKind)` from `PhgLayoutStore`.
    member private this.ResolveRecordField(recordTyId: int, fieldName: ReadOnlySpan<byte>) : struct (int * byte) =
        let struct (off, fk, _) = this.ResolveRecordFieldFull(recordTyId, fieldName)
        struct (off, fk)

    /// Resolve a union case constructor name span to its 0-based tag ordinal (or `-1` if not found).
    member private _.ResolveUnionCaseTag(caseName: ReadOnlySpan<byte>) : int =
        if spanEq caseName "None" || spanEq caseName "Ok" then 0
        elif spanEq caseName "Some" || spanEq caseName "Error" then 1
        else
            let mutable tag = -1
            let mutable i = ws.UnionCaseDefCount - 1
            while i >= 0 && tag < 0 do
                let ucG = ws.UnionCaseDefNodes.[i]
                let f = int rev.NodeFile.[ucG]
                let a = arenas.[f]
                let ucn = a.Nodes.[rev.SyntaxOrigin.[ucG]]
                if ucn.Token >= 0 && ucn.Token < a.TokenCount && a.TokenSpan(ucn.Token).SequenceEqual(caseName) then
                    let pG = rev.Parent.[ucG]
                    if pG >= 0 && pG < sn then
                        let pn = a.Nodes.[rev.SyntaxOrigin.[pG]]
                        let ucLoc = rev.SyntaxOrigin.[ucG]
                        for j = 0 to pn.Right - 1 do
                            if a.Extra.[pn.Left + j] = ucLoc then tag <- j
                i <- i - 1
            tag

    member private this.EmitZeroValue(indent: int, k: byte) : int =
        let s = this.FreshSsa()
        w.WriteIndent(indent)
        w.WriteSsa(s)
        match k with
        | MlirValKind.I1 -> w.WriteAscii(" = arith.constant false\n"); s
        | MlirValKind.I8 -> w.WriteAscii(" = arith.constant 0 : i8\n"); s
        | MlirValKind.I16 -> w.WriteAscii(" = arith.constant 0 : i16\n"); s
        | MlirValKind.I32 -> w.WriteAscii(" = arith.constant 0 : i32\n"); s
        | MlirValKind.I64 -> w.WriteAscii(" = arith.constant 0 : i64\n"); s
        | MlirValKind.F32 -> w.WriteAscii(" = arith.constant 0.000000e+00 : f32\n"); s
        | MlirValKind.F64 -> w.WriteAscii(" = arith.constant 0.000000e+00 : f64\n"); s
        | MlirValKind.Index -> w.WriteAscii(" = arith.constant 0 : index\n"); s
        | MlirValKind.MemRefI8 ->
            let tmp = this.FreshSsa()
            w.WriteAscii(" = memref.alloca() : memref<1xi8>\n")
            w.WriteIndent(indent); w.WriteSsa(tmp); w.WriteAscii(" = memref.cast "); w.WriteSsa(s); w.WriteAscii(" : memref<1xi8> to memref<?xi8>\n")
            tmp
        | MlirValKind.MemRefI16 ->
            let tmp = this.FreshSsa()
            w.WriteAscii(" = memref.alloca() : memref<1xi16>\n")
            w.WriteIndent(indent); w.WriteSsa(tmp); w.WriteAscii(" = memref.cast "); w.WriteSsa(s); w.WriteAscii(" : memref<1xi16> to memref<?xi16>\n")
            tmp
        | MlirValKind.MemRefI64 ->
            let tmp = this.FreshSsa()
            w.WriteAscii(" = memref.alloca() : memref<1xi64>\n")
            w.WriteIndent(indent); w.WriteSsa(tmp); w.WriteAscii(" = memref.cast "); w.WriteSsa(s); w.WriteAscii(" : memref<1xi64> to memref<?xi64>\n")
            tmp
        | MlirValKind.MemRefI32 ->
            let tmp = this.FreshSsa()
            w.WriteAscii(" = memref.alloca() : memref<1xi32>\n")
            w.WriteIndent(indent); w.WriteSsa(tmp); w.WriteAscii(" = memref.cast "); w.WriteSsa(s); w.WriteAscii(" : memref<1xi32> to memref<?xi32>\n")
            tmp
        | MlirValKind.MemRefF64 ->
            let tmp = this.FreshSsa()
            w.WriteAscii(" = memref.alloca() : memref<1xf64>\n")
            w.WriteIndent(indent); w.WriteSsa(tmp); w.WriteAscii(" = memref.cast "); w.WriteSsa(s); w.WriteAscii(" : memref<1xf64> to memref<?xf64>\n")
            tmp
        | MlirValKind.MemRefF32 ->
            let tmp = this.FreshSsa()
            w.WriteAscii(" = memref.alloca() : memref<1xf32>\n")
            w.WriteIndent(indent); w.WriteSsa(tmp); w.WriteAscii(" = memref.cast "); w.WriteSsa(s); w.WriteAscii(" : memref<1xf32> to memref<?xf32>\n")
            tmp
        | _ -> w.WriteAscii(" = arith.constant 0 : i64\n"); s

    /// Guarantee exact MLIR 22.1.8 operand type match via portable `arith.*` conversions,
    /// honoring unsigned zero-extension (`arith.extui` / `arith.uitofp`) when `isUnsigned = true`.
    member private this.CoerceSigned(indent: int, ssaId: int, actualK: byte, expectedK: byte, isUnsigned: bool) : int =
        if actualK = expectedK then ssaId
        elif isIntKind actualK && isIntKind expectedK then
            let ab = intBitsOf actualK
            let eb = intBitsOf expectedK
            let dst = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(dst)
            if eb > ab then
                if actualK = MlirValKind.I1 || isUnsigned then w.WriteAscii(" = arith.extui ")
                else w.WriteAscii(" = arith.extsi ")
            else
                w.WriteAscii(" = arith.trunci ")
            w.WriteSsa(ssaId); w.WriteAscii(" : "); writeValKind w actualK; w.WriteAscii(" to "); writeValKind w expectedK; w.WriteByte('\n'B)
            dst
        elif isFloatKind actualK && isFloatKind expectedK then
            let dst = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(dst)
            if expectedK = MlirValKind.F64 then w.WriteAscii(" = arith.extf ") else w.WriteAscii(" = arith.truncf ")
            w.WriteSsa(ssaId); w.WriteAscii(" : "); writeValKind w actualK; w.WriteAscii(" to "); writeValKind w expectedK; w.WriteByte('\n'B)
            dst
        elif isIntKind actualK && isFloatKind expectedK then
            let dst = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(dst)
            if isUnsigned then w.WriteAscii(" = arith.uitofp ") else w.WriteAscii(" = arith.sitofp ")
            w.WriteSsa(ssaId); w.WriteAscii(" : "); writeValKind w actualK; w.WriteAscii(" to "); writeValKind w expectedK; w.WriteByte('\n'B)
            dst
        elif isFloatKind actualK && isIntKind expectedK then
            let dst = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(dst)
            if isUnsigned then w.WriteAscii(" = arith.fptoui ") else w.WriteAscii(" = arith.fptosi ")
            w.WriteSsa(ssaId); w.WriteAscii(" : "); writeValKind w actualK; w.WriteAscii(" to "); writeValKind w expectedK; w.WriteByte('\n'B)
            dst
        elif isIntKind actualK && expectedK = MlirValKind.Index then
            let dst = this.FreshSsa()
            if isUnsigned && actualK <> MlirValKind.I64 then
                let ext = this.CoerceSigned(indent, ssaId, actualK, MlirValKind.I64, true)
                w.WriteIndent(indent); w.WriteSsa(dst); w.WriteAscii(" = arith.index_cast ")
                w.WriteSsa(ext); w.WriteAscii(" : i64 to index\n")
            else
                w.WriteIndent(indent); w.WriteSsa(dst); w.WriteAscii(" = arith.index_cast ")
                w.WriteSsa(ssaId); w.WriteAscii(" : "); writeValKind w actualK; w.WriteAscii(" to index\n")
            dst
        elif actualK = MlirValKind.Index && isIntKind expectedK then
            let dst = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(dst); w.WriteAscii(" = arith.index_cast ")
            w.WriteSsa(ssaId); w.WriteAscii(" : index to "); writeValKind w expectedK; w.WriteByte('\n'B)
            dst
        elif actualK >= MlirValKind.MemRefI8 && expectedK >= MlirValKind.MemRefI8 then
            // Sound element-converting MemRef copy when two distinct array widths cross an opaque boundary!
            let srcElemK = elemKindOfMemRef actualK
            let dstElemK = elemKindOfMemRef expectedK
            let c0 = this.EmitZeroValue(indent, MlirValKind.Index)
            let c1 = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : index\n")
            let lenIdx = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(lenIdx); w.WriteAscii(" = memref.dim "); w.WriteSsa(ssaId); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : "); writeValKind w actualK; w.WriteByte('\n'B)
            let dst = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(dst); w.WriteAscii(" = memref.alloc("); w.WriteSsa(lenIdx); w.WriteAscii(") : "); writeValKind w expectedK; w.WriteByte('\n'B)
            let iv = this.FreshSsa()
            w.WriteIndent(indent); w.WriteAscii("scf.for "); w.WriteSsa(iv); w.WriteAscii(" = "); w.WriteSsa(c0); w.WriteAscii(" to "); w.WriteSsa(lenIdx); w.WriteAscii(" step "); w.WriteSsa(c1); w.WriteAscii(" {\n")
            let ev = this.FreshSsa()
            w.WriteIndent(indent + 1); w.WriteSsa(ev); w.WriteAscii(" = memref.load "); w.WriteSsa(ssaId); w.WriteByte('['B); w.WriteSsa(iv); w.WriteAscii("] : "); writeValKind w actualK; w.WriteByte('\n'B)
            let cv = this.CoerceSigned(indent + 1, ev, srcElemK, dstElemK, isUnsigned)
            w.WriteIndent(indent + 1); w.WriteAscii("memref.store "); w.WriteSsa(cv); w.WriteAscii(", "); w.WriteSsa(dst); w.WriteByte('['B); w.WriteSsa(iv); w.WriteAscii("] : "); writeValKind w expectedK; w.WriteByte('\n'B)
            w.WriteIndent(indent); w.WriteAscii("}\n")
            dst
        else
            this.EmitZeroValue(indent, expectedK)

    member private this.Coerce(indent: int, ssaId: int, actualK: byte, expectedK: byte) : int =
        this.CoerceSigned(indent, ssaId, actualK, expectedK, false)

    /// Bind pattern parameter/variable NodeIds to an SSA value (handles PatNamed, PatParen, PatTyped, PatAs, PatLongIdent).
    member private this.BindPatternToSsa(f: int, patLocal: int, ssaId: int, valK: byte, isSlot: byte) =
        let a = arenas.[f]
        if patLocal >= 0 && patLocal < a.NodeCount then
            let baseId = rev.FileNodeBases.[f]
            let g = baseId + patLocal
            let p = a.Nodes.[patLocal]
            match byte (p.Header &&& 0xFF) with
            | NodeKind.PatNamed ->
                ws.DefSsa.[g] <- ssaId
                ws.DefKind.[g] <- valK
                ws.DefIsSlot.[g] <- isSlot
            | NodeKind.PatParen | NodeKind.PatTyped ->
                this.BindPatternToSsa(f, p.Left, ssaId, valK, isSlot)
            | NodeKind.PatAttrib ->
                this.BindPatternToSsa(f, p.Right, ssaId, valK, isSlot)
            | NodeKind.PatAs ->
                this.BindPatternToSsa(f, p.Left, ssaId, valK, isSlot)
                this.BindPatternToSsa(f, p.Right, ssaId, valK, isSlot)
            | NodeKind.PatLongIdent ->
                let fl = byte ((p.Header >>> 8) &&& 0xFF)
                if fl = 0uy then
                    ws.DefSsa.[g] <- ssaId
                    ws.DefKind.[g] <- valK
                    ws.DefIsSlot.[g] <- isSlot
                elif p.Right >= 2 then
                    for j = 1 to p.Right - 1 do
                        let argLocal = a.Extra.[p.Left + j]
                        this.BindPatternToSsa(f, argLocal, ssaId, valK, 0uy)
            | _ -> ()

    /// Bind pattern including `PatTuple` destructuring (emitting portable loads at `indent` for tuple elements!).
    member private this.BindPatternWithIndent(indent: int, f: int, patLocal: int, ssaId: int, valK: byte, isSlot: byte) =
        let a = arenas.[f]
        if patLocal >= 0 && patLocal < a.NodeCount then
            let baseId = rev.FileNodeBases.[f]
            let p = a.Nodes.[patLocal]
            match byte (p.Header &&& 0xFF) with
            | NodeKind.PatTuple ->
                if valK = MlirValKind.MemRefI8 && p.Right >= 1 then
                    for j = 0 to p.Right - 1 do
                        let elPat = a.Extra.[p.Left + j]
                        if elPat >= 0 && elPat < a.NodeCount then
                            let elTy = ts.Find(rev.NodeType.[baseId + elPat])
                            let elK = classifyPhgType ts regBits elTy
                            let elS = this.LoadBytesPortable(indent, ssaId, j * 8, elK)
                            this.BindPatternWithIndent(indent, f, elPat, elS, elK, 0uy)
            | NodeKind.PatParen | NodeKind.PatTyped ->
                this.BindPatternWithIndent(indent, f, p.Left, ssaId, valK, isSlot)
            | NodeKind.PatAttrib ->
                this.BindPatternWithIndent(indent, f, p.Right, ssaId, valK, isSlot)
            | NodeKind.PatLongIdent when byte ((p.Header >>> 8) &&& 0xFF) <> 0uy && p.Right >= 2 ->
                for j = 1 to p.Right - 1 do
                    this.BindPatternWithIndent(indent, f, a.Extra.[p.Left + j], ssaId, valK, 0uy)
            | _ -> this.BindPatternToSsa(f, patLocal, ssaId, valK, isSlot)

    /// Bind pattern parameter/variable NodeIds to a lifted global mutable `memref<1xT>` (`defIsSlot = 2uy`).
    member private this.BindPatternToGlobal(f: int, patLocal: int, globalNodeG: int, valK: byte) =
        let a = arenas.[f]
        if patLocal >= 0 && patLocal < a.NodeCount then
            let baseId = rev.FileNodeBases.[f]
            let g = baseId + patLocal
            let p = a.Nodes.[patLocal]
            match byte (p.Header &&& 0xFF) with
            | NodeKind.PatNamed ->
                ws.DefSsa.[g] <- globalNodeG
                ws.DefKind.[g] <- valK
                ws.DefIsSlot.[g] <- 2uy
            | NodeKind.PatParen | NodeKind.PatTyped ->
                this.BindPatternToGlobal(f, p.Left, globalNodeG, valK)
            | NodeKind.PatAttrib ->
                this.BindPatternToGlobal(f, p.Right, globalNodeG, valK)
            | NodeKind.PatLongIdent ->
                if byte ((p.Header >>> 8) &&& 0xFF) = 0uy then
                    ws.DefSsa.[g] <- globalNodeG
                    ws.DefKind.[g] <- valK
                    ws.DefIsSlot.[g] <- 2uy
            | _ -> ()

    /// Portable aligned scalar or boxed-handle (`MemRefI8`) store into `bufSsa : memref<?xi8>` at `byteOffset`!
    member private this.StoreBytesPortable(indent: int, bufSsa: int, byteOffset: int, valSsa: int, valK: byte) =
        if isScalarKind valK then
            let memK, storeSsa =
                if valK = MlirValKind.I1 then MlirValKind.I8, this.Coerce(indent, valSsa, MlirValKind.I1, MlirValKind.I8)
                elif valK = MlirValKind.Index then MlirValKind.I64, this.Coerce(indent, valSsa, MlirValKind.Index, MlirValKind.I64)
                else valK, valSsa
            let offIdx = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(offIdx); w.WriteAscii(" = arith.constant "); w.WriteInt(byteOffset); w.WriteAscii(" : index\n")
            let c0 = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(c0); w.WriteAscii(" = arith.constant 0 : index\n")
            let view = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(view); w.WriteAscii(" = memref.view "); w.WriteSsa(bufSsa); w.WriteByte('['B); w.WriteSsa(offIdx)
            w.WriteAscii("][] : memref<?xi8> to memref<1x"); writeValKind w memK; w.WriteAscii(">\n")
            w.WriteIndent(indent); w.WriteAscii("memref.store "); w.WriteSsa(storeSsa); w.WriteAscii(", "); w.WriteSsa(view)
            w.WriteByte('['B); w.WriteSsa(c0); w.WriteAscii("] : memref<1x"); writeValKind w memK; w.WriteAscii(">\n")
        elif valK = MlirValKind.MemRefI8 then
            usesRefBoxing <- true
            let hid = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(hid); w.WriteAscii(" = func.call @__phg_box_ref("); w.WriteSsa(valSsa); w.WriteAscii(") : (memref<?xi8>) -> i64\n")
            this.StoreBytesPortable(indent, bufSsa, byteOffset, hid, MlirValKind.I64)
        elif valK = MlirValKind.MemRefI16 then
            usesRef16Boxing <- true
            let hid = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(hid); w.WriteAscii(" = func.call @__phg_box_ref16("); w.WriteSsa(valSsa); w.WriteAscii(") : (memref<?xi16>) -> i64\n")
            this.StoreBytesPortable(indent, bufSsa, byteOffset, hid, MlirValKind.I64)
        elif valK = MlirValKind.MemRefI32 then
            usesRef32Boxing <- true
            let hid = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(hid); w.WriteAscii(" = func.call @__phg_box_ref32("); w.WriteSsa(valSsa); w.WriteAscii(") : (memref<?xi32>) -> i64\n")
            this.StoreBytesPortable(indent, bufSsa, byteOffset, hid, MlirValKind.I64)
        elif valK = MlirValKind.MemRefI64 then
            usesRef64Boxing <- true
            let hid = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(hid); w.WriteAscii(" = func.call @__phg_box_ref64("); w.WriteSsa(valSsa); w.WriteAscii(") : (memref<?xi64>) -> i64\n")
            this.StoreBytesPortable(indent, bufSsa, byteOffset, hid, MlirValKind.I64)

    /// Portable aligned scalar or boxed-handle (`MemRefI8`/`I16`/`I32`/`I64`) load of `expectedK` from `bufSsa : memref<?xi8>` at `byteOffset`!
    member private this.LoadBytesPortable(indent: int, bufSsa: int, byteOffset: int, expectedK: byte) : int =
        if expectedK = MlirValKind.MemRefI8 then
            usesRefBoxing <- true
            let hid = this.LoadBytesPortable(indent, bufSsa, byteOffset, MlirValKind.I64)
            let refS = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(refS); w.WriteAscii(" = func.call @__phg_unbox_ref("); w.WriteSsa(hid); w.WriteAscii(") : (i64) -> memref<?xi8>\n")
            refS
        elif expectedK = MlirValKind.MemRefI16 then
            usesRef16Boxing <- true
            let hid = this.LoadBytesPortable(indent, bufSsa, byteOffset, MlirValKind.I64)
            let refS = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(refS); w.WriteAscii(" = func.call @__phg_unbox_ref16("); w.WriteSsa(hid); w.WriteAscii(") : (i64) -> memref<?xi16>\n")
            refS
        elif expectedK = MlirValKind.MemRefI32 then
            usesRef32Boxing <- true
            let hid = this.LoadBytesPortable(indent, bufSsa, byteOffset, MlirValKind.I64)
            let refS = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(refS); w.WriteAscii(" = func.call @__phg_unbox_ref32("); w.WriteSsa(hid); w.WriteAscii(") : (i64) -> memref<?xi32>\n")
            refS
        elif expectedK = MlirValKind.MemRefI64 then
            usesRef64Boxing <- true
            let hid = this.LoadBytesPortable(indent, bufSsa, byteOffset, MlirValKind.I64)
            let refS = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(refS); w.WriteAscii(" = func.call @__phg_unbox_ref64("); w.WriteSsa(hid); w.WriteAscii(") : (i64) -> memref<?xi64>\n")
            refS
        elif not (isScalarKind expectedK) then this.EmitZeroValue(indent, expectedK)
        else
            let memK =
                if expectedK = MlirValKind.I1 then MlirValKind.I8
                elif expectedK = MlirValKind.Index then MlirValKind.I64
                else expectedK
            let offIdx = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(offIdx); w.WriteAscii(" = arith.constant "); w.WriteInt(byteOffset); w.WriteAscii(" : index\n")
            let c0 = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(c0); w.WriteAscii(" = arith.constant 0 : index\n")
            let view = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(view); w.WriteAscii(" = memref.view "); w.WriteSsa(bufSsa); w.WriteByte('['B); w.WriteSsa(offIdx)
            w.WriteAscii("][] : memref<?xi8> to memref<1x"); writeValKind w memK; w.WriteAscii(">\n")
            let ld = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(ld); w.WriteAscii(" = memref.load "); w.WriteSsa(view)
            w.WriteByte('['B); w.WriteSsa(c0); w.WriteAscii("] : memref<1x"); writeValKind w memK; w.WriteAscii(">\n")
            if expectedK = MlirValKind.I1 then this.Coerce(indent, ld, MlirValKind.I8, MlirValKind.I1)
            elif expectedK = MlirValKind.Index then this.Coerce(indent, ld, MlirValKind.I64, MlirValKind.Index)
            else ld

    /// Universal lossless conversion of any MLIR SSA value (`i1..i64`, `f32`, `f64`, `index`, `memref<?xi8>`) to raw `i64` bits.
    member private this.EmitToBits64(indent: int, valSsa: int, valK: byte) : int =
        match valK with
        | MlirValKind.I64 -> valSsa
        | MlirValKind.F64 ->
            let bc = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(bc); w.WriteAscii(" = arith.bitcast "); w.WriteSsa(valSsa); w.WriteAscii(" : f64 to i64\n")
            bc
        | MlirValKind.F32 ->
            let f64 = this.Coerce(indent, valSsa, MlirValKind.F32, MlirValKind.F64)
            let bc = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(bc); w.WriteAscii(" = arith.bitcast "); w.WriteSsa(f64); w.WriteAscii(" : f64 to i64\n")
            bc
        | MlirValKind.MemRefI8 ->
            usesRefBoxing <- true
            let h = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(h); w.WriteAscii(" = func.call @__phg_box_ref("); w.WriteSsa(valSsa); w.WriteAscii(") : (memref<?xi8>) -> i64\n")
            h
        | MlirValKind.MemRefI16 ->
            usesRef16Boxing <- true
            let h = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(h); w.WriteAscii(" = func.call @__phg_box_ref16("); w.WriteSsa(valSsa); w.WriteAscii(") : (memref<?xi16>) -> i64\n")
            h
        | MlirValKind.MemRefI32 ->
            usesRef32Boxing <- true
            let h = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(h); w.WriteAscii(" = func.call @__phg_box_ref32("); w.WriteSsa(valSsa); w.WriteAscii(") : (memref<?xi32>) -> i64\n")
            h
        | MlirValKind.MemRefI64 ->
            usesRef64Boxing <- true
            let h = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(h); w.WriteAscii(" = func.call @__phg_box_ref64("); w.WriteSsa(valSsa); w.WriteAscii(") : (memref<?xi64>) -> i64\n")
            h
        | _ -> this.Coerce(indent, valSsa, valK, MlirValKind.I64)

    /// Universal lossless conversion from raw `i64` bits back to `targetK` (`i1..i64`, `f32`, `f64`, `index`, `memref<?xi8|i16|i32|i64>`).
    member private this.EmitFromBits64(indent: int, bitsSsa: int, targetK: byte) : int =
        match targetK with
        | MlirValKind.I64 -> bitsSsa
        | MlirValKind.F64 ->
            let bc = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(bc); w.WriteAscii(" = arith.bitcast "); w.WriteSsa(bitsSsa); w.WriteAscii(" : i64 to f64\n")
            bc
        | MlirValKind.F32 ->
            let bc = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(bc); w.WriteAscii(" = arith.bitcast "); w.WriteSsa(bitsSsa); w.WriteAscii(" : i64 to f64\n")
            this.Coerce(indent, bc, MlirValKind.F64, MlirValKind.F32)
        | MlirValKind.MemRefI8 ->
            usesRefBoxing <- true
            let r = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__phg_unbox_ref("); w.WriteSsa(bitsSsa); w.WriteAscii(") : (i64) -> memref<?xi8>\n")
            r
        | MlirValKind.MemRefI16 ->
            usesRef16Boxing <- true
            let r = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__phg_unbox_ref16("); w.WriteSsa(bitsSsa); w.WriteAscii(") : (i64) -> memref<?xi16>\n")
            r
        | MlirValKind.MemRefI32 ->
            usesRef32Boxing <- true
            let r = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__phg_unbox_ref32("); w.WriteSsa(bitsSsa); w.WriteAscii(") : (i64) -> memref<?xi32>\n")
            r
        | MlirValKind.MemRefI64 ->
            usesRef64Boxing <- true
            let r = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__phg_unbox_ref64("); w.WriteSsa(bitsSsa); w.WriteAscii(") : (i64) -> memref<?xi64>\n")
            r
        | _ -> this.Coerce(indent, bitsSsa, MlirValKind.I64, targetK)

    /// Emit portable heap-bump allocation `memref.alloc() : memref<sz xi8>` cast to `memref<?xi8>`.
    member private this.AllocHeapBytes(indent: int, sz: int) : int =
        let n = max 8 sz
        let raw = this.FreshSsa()
        w.WriteIndent(indent); w.WriteSsa(raw); w.WriteAscii(" = memref.alloc() : memref<"); w.WriteInt(n); w.WriteAscii("xi8>\n")
        let cast = this.FreshSsa()
        w.WriteIndent(indent); w.WriteSsa(cast); w.WriteAscii(" = memref.cast "); w.WriteSsa(raw)
        w.WriteAscii(" : memref<"); w.WriteInt(n); w.WriteAscii("xi8> to memref<?xi8>\n")
        cast

    /// Copy `countBytes` from `srcBuf` to `dstBuf` via portable `scf.for`.
    member private this.EmitByteCopy(indent: int, srcBuf: int, dstBuf: int, countBytes: int) =
        let c0 = this.FreshSsa()
        w.WriteIndent(indent); w.WriteSsa(c0); w.WriteAscii(" = arith.constant 0 : index\n")
        let cN = this.FreshSsa()
        w.WriteIndent(indent); w.WriteSsa(cN); w.WriteAscii(" = arith.constant "); w.WriteInt(countBytes); w.WriteAscii(" : index\n")
        let c1 = this.FreshSsa()
        w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : index\n")
        let iv = this.FreshSsa()
        w.WriteIndent(indent); w.WriteAscii("scf.for "); w.WriteSsa(iv); w.WriteAscii(" = "); w.WriteSsa(c0)
        w.WriteAscii(" to "); w.WriteSsa(cN); w.WriteAscii(" step "); w.WriteSsa(c1); w.WriteAscii(" {\n")
        let bv = this.FreshSsa()
        w.WriteIndent(indent + 1); w.WriteSsa(bv); w.WriteAscii(" = memref.load "); w.WriteSsa(srcBuf); w.WriteByte('['B); w.WriteSsa(iv); w.WriteAscii("] : memref<?xi8>\n")
        w.WriteIndent(indent + 1); w.WriteAscii("memref.store "); w.WriteSsa(bv); w.WriteAscii(", "); w.WriteSsa(dstBuf); w.WriteByte('['B); w.WriteSsa(iv); w.WriteAscii("] : memref<?xi8>\n")
        w.WriteIndent(indent); w.WriteAscii("}\n")

    /// Emit portable stdout/stderr write via `@__phg_write_stdout`/`@__phg_write_stderr` + optional `\n`.
    member private this.EmitWriteStream(indent: int, strSsa: int, strK: byte, appendNewline: bool, isStderr: bool) : struct (int * byte) =
        let fnSym = if isStderr then "@__phg_write_stderr(" else "@__phg_write_stdout("
        let buf = this.Coerce(indent, strSsa, strK, MlirValKind.MemRefI8)
        let c0 = this.FreshSsa()
        w.WriteIndent(indent); w.WriteSsa(c0); w.WriteAscii(" = arith.constant 0 : index\n")
        let dimS = this.FreshSsa()
        w.WriteIndent(indent); w.WriteSsa(dimS); w.WriteAscii(" = memref.dim "); w.WriteSsa(buf); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : memref<?xi8>\n")
        let len64 = this.Coerce(indent, dimS, MlirValKind.Index, MlirValKind.I64)
        let rc = this.FreshSsa()
        w.WriteIndent(indent); w.WriteSsa(rc); w.WriteAscii(" = func.call "); w.WriteAscii(fnSym); w.WriteSsa(buf); w.WriteAscii(", "); w.WriteSsa(len64); w.WriteAscii(") : (memref<?xi8>, i64) -> i32\n")
        if appendNewline then
            let nlRaw = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(nlRaw); w.WriteAscii(" = memref.get_global @__phg_nl : memref<1xi8>\n")
            let nlCast = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(nlCast); w.WriteAscii(" = memref.cast "); w.WriteSsa(nlRaw); w.WriteAscii(" : memref<1xi8> to memref<?xi8>\n")
            let c1 = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : i64\n")
            let rc2 = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(rc2); w.WriteAscii(" = func.call "); w.WriteAscii(fnSym); w.WriteSsa(nlCast); w.WriteAscii(", "); w.WriteSsa(c1); w.WriteAscii(") : (memref<?xi8>, i64) -> i32\n")
            struct (rc2, MlirValKind.I32)
        else
            struct (rc, MlirValKind.I32)

    member private this.EmitWriteStdout(indent: int, strSsa: int, strK: byte, appendNewline: bool) : struct (int * byte) =
        this.EmitWriteStream(indent, strSsa, strK, appendNewline, false)

    /// Read a variable binding `defG` (handles SSA, local 0D alloca slot, and module-level global `memref<1xT>`).
    member private this.ReadDefSsa(indent: int, defG: int) : struct (int * byte) =
        let dk = ws.DefKind.[defG]
        match ws.DefIsSlot.[defG] with
        | 1uy ->
            let ld = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(ld); w.WriteAscii(" = memref.load ")
            w.WriteSsa(ws.DefSsa.[defG]); w.WriteAscii("[] : memref<"); writeValKind w dk; w.WriteAscii(">\n")
            struct (ld, dk)
        | 2uy ->
            let globG = ws.DefSsa.[defG]
            let gRef = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(gRef); w.WriteAscii(" = memref.get_global @gmut_"); w.WriteInt(globG)
            w.WriteAscii(" : memref<1x"); writeValKind w dk; w.WriteAscii(">\n")
            let c0 = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(c0); w.WriteAscii(" = arith.constant 0 : index\n")
            let ld = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(ld); w.WriteAscii(" = memref.load "); w.WriteSsa(gRef); w.WriteByte('['B); w.WriteSsa(c0); w.WriteAscii("] : memref<1x"); writeValKind w dk; w.WriteAscii(">\n")
            struct (ld, dk)
        | 3uy ->
            let c0 = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(c0); w.WriteAscii(" = arith.constant 0 : index\n")
            let ld = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(ld); w.WriteAscii(" = memref.load ")
            w.WriteSsa(ws.DefSsa.[defG]); w.WriteByte('['B); w.WriteSsa(c0); w.WriteAscii("] : memref<1x"); writeValKind w dk; w.WriteAscii(">\n")
            struct (ld, dk)
        | _ ->
            struct (ws.DefSsa.[defG], dk)

    /// Collect all outer-scope variable definitions captured inside subtree `rootG` in strict O(|subtree|) via contiguous postorder!
    member private this.CollectCaptures(rootG: int, onlyScalars: bool) : struct (int * int) =
        let start = ws.LiftedCapCount
        let mutable cnt = 0
        let f = int rev.NodeFile.[rootG]
        let fStart = rev.FileNodeBases.[f]
        let mutable u = rootG - 1
        while u >= fStart && this.IsDescendantOf(u, rootG) do
            let uk = rev.NodeKind.[u]
            if uk = NodeKind.ExprIdent || uk = NodeKind.ExprLongIdent then
                let mutable tgt = rev.RefTarget.[u]
                let mutable isRecordRecv = false
                if uk = NodeKind.ExprLongIdent && tgt >= 0 && tgt < sn then
                    let aU = arenas.[f]
                    let nU = aU.Nodes.[rev.SyntaxOrigin.[u]]
                    if nU.Right >= 2 then
                        if rev.NodeKind.[tgt] = NodeKind.RecordField then
                            // Record field projection `r.Field`: resolve outer receiver binding `r` so it gets captured as `MemRefI8`!
                            let recvTok = aU.Extra.[nU.Left]
                            if recvTok >= 0 && recvTok < aU.TokenCount then
                                let rSpan = aU.TokenSpan(recvTok)
                                let mutable scan = rootG - 1
                                let mutable foundR = -1
                                while scan >= fStart && foundR < 0 do
                                    if not (this.IsDescendantOf(scan, rootG)) then
                                        let sk = rev.NodeKind.[scan]
                                        let sLoc = rev.SyntaxOrigin.[scan]
                                        let sTok =
                                            if sk = NodeKind.PatNamed then aU.Nodes.[sLoc].Token
                                            elif sk = NodeKind.PatLongIdent && byte ((aU.Nodes.[sLoc].Header >>> 8) &&& 0xFF) = 0uy && aU.Nodes.[sLoc].Right >= 1 then
                                                aU.Extra.[aU.Nodes.[sLoc].Left + aU.Nodes.[sLoc].Right - 1]
                                            else -1
                                        if sTok >= 0 && sTok < aU.TokenCount && aU.TokenSpan(sTok).SequenceEqual(rSpan) then
                                            foundR <- scan
                                    scan <- scan - 1
                                if foundR >= 0 then
                                    tgt <- foundR
                                    isRecordRecv <- true
                        elif ws.FnIsTop.[tgt] = 0uy then
                            isRecordRecv <- true
                if tgt >= 0 && tgt < sn && not (this.IsDescendantOf(tgt, rootG)) then
                    // Ignore top-level functions/globals and lifted local functions
                    if ws.FnIsTop.[tgt] = 0uy then
                        // Check if tgt is a captured mutable local (walking PatTyped/PatParen/etc. up to Binding) -> lift to `memref.global @gmut_<tgtBind>`!
                        let mutable tgtBind = -1
                        let mutable curP = tgt
                        let mutable pSteps = 0
                        while curP >= 0 && curP < sn && tgtBind < 0 && pSteps < 8 do
                            let pk = rev.NodeKind.[curP]
                            if pk = NodeKind.Binding then tgtBind <- curP
                            elif pk = NodeKind.PatNamed || pk = NodeKind.PatTyped || pk = NodeKind.PatParen || pk = NodeKind.PatAttrib || pk = NodeKind.PatAs || pk = NodeKind.PatLongIdent then
                                curP <- rev.Parent.[curP]
                            else pSteps <- 8
                            pSteps <- pSteps + 1
                        let isMutLocal =
                            tgtBind >= 0 &&
                            (let a2 = arenas.[int rev.NodeFile.[tgtBind]]
                             (byte ((a2.Nodes.[rev.SyntaxOrigin.[tgtBind]].Header >>> 8) &&& 0xFF) &&& 2uy) <> 0uy)
                        if isMutLocal then
                            ws.NodeIsCapturedMut.[tgtBind] <- 1uy
                            ws.NodeIsCapturedMut.[tgt] <- 1uy
                        else
                            let tk = if isRecordRecv then MlirValKind.MemRefI8 else classifyNodeMlirKind rev ts regBits tgt
                            if not onlyScalars || isScalarKind tk || tk >= MlirValKind.MemRefI8 then
                                // Deduplicate within `[start .. start + cnt - 1]`
                                let mutable dup = false
                                for ci = 0 to cnt - 1 do
                                    if ws.LiftedCapDefs.[start + ci] = tgt then dup <- true
                                if not dup then
                                    ws.EnsureLiftedCaps(start + cnt + 1)
                                    ws.LiftedCapDefs.[start + cnt] <- tgt
                                    ws.LiftedCapKinds.[start + cnt] <- tk
                                    cnt <- cnt + 1
            u <- u - 1
        ws.LiftedCapCount <- start + cnt
        struct (start, cnt)

    /// Check if node `g` is a `Console.writeln` / `Console.write` / `Console.ewriteln` / `Console.ewrite` call target:
    /// returns `4` for ewriteln, `3` for ewrite, `2` for writeln, `1` for write, `0` otherwise.
    member private _.ClassifyStdoutCallee(a: inref<ParseArena>, headLocal: int) : int =
        if headLocal < 0 || headLocal >= a.NodeCount then 0
        else
            let hn = a.Nodes.[headLocal]
            let tokIdx =
                match byte (hn.Header &&& 0xFF) with
                | NodeKind.ExprDotGet -> hn.Token
                | NodeKind.ExprLongIdent when hn.Right >= 1 -> a.Extra.[hn.Left + hn.Right - 1]
                | NodeKind.ExprIdent -> hn.Token
                | _ -> -1
            if tokIdx >= 0 && tokIdx < a.TokenCount then
                let sp = a.TokenSpan(tokIdx)
                if spanEq sp "ewriteln" || spanEq sp "ewriteLine" || spanEq sp "EWriteLine" then 4
                elif spanEq sp "ewrite" || spanEq sp "EWrite" then 3
                elif spanEq sp "writeln" || spanEq sp "writeLine" || spanEq sp "WriteLine" then 2
                elif spanEq sp "write" || spanEq sp "Write" then 1
                else 0
            else 0

    /// Check if node `headLocal` is `Module.op` (unwrapping `ExprTypeApp`, e.g. `Region.alloc<int>`, `Array.*`, `Lazy.force`, `Option.*`, `Result.*`).
    member private _.ClassifyQualifiedCall(a: inref<ParseArena>, headLocal: int) : int =
        // 1=Array.zeroCreate, 2=Array.get, 3=Array.set, 4=Array.length, 5=Lazy.force,
        // 6=Option.defaultValue, 7=Option.defaultWith, 8=Option.orElse, 9=Option.orElseWith,
        // 10=Option.isSome, 11=Option.isNone, 12=Option.get, 13=Option.map, 14=Option.bind,
        // 15=Option.filter, 16=Option.iter, 17=Option.fold, 18=Option.foldBack, 19=Option.exists, 20=Option.forall, 21=Option.count,
        // 30=Result.isOk, 31=Result.isError, 32=Result.defaultValue, 33=Result.defaultWith,
        // 34=Result.map, 35=Result.mapError, 36=Result.bind, 37=Result.iter, 38=Result.fold,
        // 40=Region.create, 41=Region.alloc, 42=Region.copyOut, 43=Region.copyTo, 44=Region.release
        let mutable cur = headLocal
        while cur >= 0 && cur < a.NodeCount && byte (a.Nodes.[cur].Header &&& 0xFF) = NodeKind.ExprTypeApp && a.Nodes.[cur].Right >= 1 do
            cur <- a.Extra.[a.Nodes.[cur].Left]
        if cur < 0 || cur >= a.NodeCount then 0
        else
            let hn = a.Nodes.[cur]
            let mutable rootTok = -1
            let mutable modTok = -1
            let mutable opTok = -1
            match byte (hn.Header &&& 0xFF) with
            | NodeKind.ExprDotGet ->
                opTok <- if hn.Right >= 0 && hn.Right < a.NodeCount then a.Nodes.[hn.Right].Token else hn.Token
                if hn.Left >= 0 && hn.Left < a.NodeCount then modTok <- a.Nodes.[hn.Left].Token
            | NodeKind.ExprLongIdent when hn.Right >= 2 ->
                if hn.Right >= 3 then rootTok <- a.Extra.[hn.Left]
                modTok <- a.Extra.[hn.Left + hn.Right - 2]
                opTok <- a.Extra.[hn.Left + hn.Right - 1]
            | _ -> ()
            if modTok >= 0 && modTok < a.TokenCount && opTok >= 0 && opTok < a.TokenCount then
                let ms = a.TokenSpan(modTok)
                let os = a.TokenSpan(opTok)
                if spanEq ms "Array" then
                    if spanEq os "zeroCreate" || spanEq os "create" then 1
                    elif spanEq os "get" then 2
                    elif spanEq os "set" then 3
                    elif spanEq os "length" then 4
                    elif spanEq os "blit" then 76
                    elif spanEq os "init" then 90
                    elif spanEq os "copy" then 91
                    elif spanEq os "sub" then 171
                    else 0
                elif spanEq ms "Lazy" && spanEq os "force" then 5
                elif spanEq ms "Option" then
                    if spanEq os "defaultValue" then 6
                    elif spanEq os "defaultWith" then 7
                    elif spanEq os "orElse" then 8
                    elif spanEq os "orElseWith" then 9
                    elif spanEq os "isSome" then 10
                    elif spanEq os "isNone" then 11
                    elif spanEq os "get" then 12
                    elif spanEq os "map" then 13
                    elif spanEq os "bind" then 14
                    elif spanEq os "filter" then 15
                    elif spanEq os "iter" then 16
                    elif spanEq os "fold" then 17
                    elif spanEq os "foldBack" then 18
                    elif spanEq os "exists" then 19
                    elif spanEq os "forall" then 20
                    elif spanEq os "count" then 21
                    else 0
                elif spanEq ms "Result" then
                    if spanEq os "isOk" then 30
                    elif spanEq os "isError" then 31
                    elif spanEq os "defaultValue" then 32
                    elif spanEq os "defaultWith" then 33
                    elif spanEq os "map" then 34
                    elif spanEq os "mapError" then 35
                    elif spanEq os "bind" then 36
                    elif spanEq os "iter" then 37
                    elif spanEq os "fold" then 38
                    else 0
                elif spanEq ms "Region" then
                    if spanEq os "create" then 40
                    elif spanEq os "alloc" then 41
                    elif spanEq os "copyOut" then 42
                    elif spanEq os "copyTo" then 43
                    elif spanEq os "release" then 44
                    else 0
                elif spanEq ms "Signal" then
                    if spanEq os "create" then 50
                    elif spanEq os "get" then 51
                    elif spanEq os "set" then 52
                    elif spanEq os "update" then 238
                    else 0
                elif spanEq ms "Effect" then
                    if spanEq os "create" then 53
                    elif spanEq os "createOn" then 232
                    elif spanEq os "createWithCleanup" then 239
                    elif spanEq os "detach" then 240
                    else 0
                elif spanEq ms "Memo" || spanEq ms "Incremental" then
                    if spanEq os "create" then 54
                    elif spanEq os "createOn" then 231
                    elif spanEq os "get" then 55
                    else 0
                elif spanEq ms "Store" then
                    if spanEq os "create" then 241
                    elif spanEq os "state" then 242
                    elif spanEq os "setState" then 243
                    elif spanEq os "subscribe" then 244
                    else 0
                elif spanEq ms "Batch" then
                    if spanEq os "run" then 56 else 0
                elif spanEq ms "Untrack" then
                    if spanEq os "run" then 220 else 0
                elif spanEq ms "Owner" then
                    if spanEq os "createRoot" then 221
                    elif spanEq os "dispose" then 222
                    elif spanEq os "onCleanup" then 223
                    else 0
                elif spanEq ms "AsyncSource" then
                    if spanEq os "create" then 224
                    elif spanEq os "get" then 225
                    elif spanEq os "setPending" then 226
                    elif spanEq os "setReady" then 227
                    elif spanEq os "setFailed" then 228
                    else 0
                elif spanEq ms "Boundary" then
                    if spanEq os "create" then 229
                    elif spanEq os "get" then 230
                    else 0
                elif spanEq ms "MemoTable" then
                    if spanEq os "create" then 233
                    elif spanEq os "get" then 234
                    elif spanEq os "remove" then 235
                    elif spanEq os "count" then 236
                    elif spanEq os "residentCount" then 237
                    else 0
                elif spanEq ms "Ranvier" then
                    if spanEq os "signal" || spanEq os "createSignal" then 50
                    elif spanEq os "get" then 51
                    elif spanEq os "set" then 52
                    elif spanEq os "update" then 238
                    elif spanEq os "effect" || spanEq os "createEffect" then 53
                    elif spanEq os "effectOn" || spanEq os "createEffectOn" then 232
                    elif spanEq os "effectWithCleanup" then 239
                    elif spanEq os "detach" then 240
                    elif spanEq os "memo" || spanEq os "createMemo" || spanEq os "incremental" then 54
                    elif spanEq os "memoOn" || spanEq os "createMemoOn" then 231
                    elif spanEq os "memoGet" then 55
                    elif spanEq os "store" then 241
                    elif spanEq os "storeState" then 242
                    elif spanEq os "storeSetState" then 243
                    elif spanEq os "storeSubscribe" then 244
                    elif spanEq os "batch" then 56
                    elif spanEq os "untrack" then 220
                    elif spanEq os "createRoot" then 221
                    elif spanEq os "dispose" then 222
                    elif spanEq os "onCleanup" then 223
                    elif spanEq os "asyncSource" || spanEq os "createAsyncSource" then 224
                    elif spanEq os "asyncGet" then 225
                    elif spanEq os "setPending" then 226
                    elif spanEq os "setReady" then 227
                    elif spanEq os "setFailed" then 228
                    elif spanEq os "boundary" || spanEq os "createBoundary" then 229
                    elif spanEq os "boundaryGet" then 230
                    elif spanEq os "memoTable" || spanEq os "createMemoTable" then 233
                    elif spanEq os "memoTableGet" then 234
                    elif spanEq os "memoTableRemove" then 235
                    elif spanEq os "memoTableCount" then 236
                    elif spanEq os "memoTableResidentCount" then 237
                    else 0
                elif spanEq ms "Atomic" || (rootTok >= 0 && rootTok < a.TokenCount && spanEq (a.TokenSpan(rootTok)) "Atomic") then
                    if spanEq os "load" then 250
                    elif spanEq os "store" then 251
                    elif spanEq os "exchange" then 252
                    elif spanEq os "compareExchange" then 253
                    elif spanEq os "fetchAdd" then 254
                    elif spanEq os "fetchSub" then 255
                    elif spanEq os "fetchAnd" then 256
                    elif spanEq os "fetchOr" then 257
                    elif spanEq os "fetchXor" then 258
                    elif spanEq os "fenceAcquire" || spanEq os "fenceRelease" || spanEq os "fenceSeqCst" then 259
                    else 0
                elif spanEq ms "Cryptography" || spanEq ms "Crypto" then
                    if spanEq os "sha1" then 265
                    elif spanEq os "base64Encode" then 266
                    elif spanEq os "base64Decode" then 267
                    else 0
                elif spanEq ms "Mmio" then
                    if spanEq os "bind8" then 270
                    elif spanEq os "bind16" then 271
                    elif spanEq os "bind32" then 272
                    else 0
                elif spanEq ms "Mbs" then
                    if spanEq os "create" then 275
                    elif spanEq os "put" then 276
                    elif spanEq os "get" then 277
                    elif spanEq os "evict" then 278
                    elif spanEq os "count" then 279
                    else 0
                elif spanEq ms "Nss" then
                    if spanEq os "create" then 280
                    elif spanEq os "append" then 281
                    elif spanEq os "verify" then 282
                    elif spanEq os "latest" then 283
                    elif spanEq os "checkpoint" then 284
                    elif spanEq os "count" then 285
                    elif spanEq os "tamper" then 286
                    else 0
                elif spanEq ms "CredAuth" then
                    if spanEq os "mintRoot" then 290
                    elif spanEq os "attenuate" then 291
                    elif spanEq os "verifyScope" then 292
                    elif spanEq os "isValid" then 293
                    elif spanEq os "scopeOf" then 294
                    elif spanEq os "epochOf" then 295
                    else 0
                elif spanEq ms "FnPtr" then
                    if spanEq os "ofFunction" || spanEq os "ofExtern" then 57
                    elif spanEq os "fromSymbol" then 58
                    elif spanEq os "invoke" then 59
                    else 0
                elif spanEq ms "Bits" then
                    if spanEq os "float32ToInt32Bits" then 160
                    elif spanEq os "int32BitsToFloat32" then 161
                    elif spanEq os "float64ToInt64Bits" then 162
                    elif spanEq os "int64BitsToFloat64" then 163
                    elif spanEq os "shrUnsigned" then 172
                    elif spanEq os "divUnsigned" then 173
                    elif spanEq os "remUnsigned" then 174
                    elif spanEq os "ltUnsigned" then 175
                    elif spanEq os "leUnsigned" then 176
                    elif spanEq os "gtUnsigned" then 177
                    elif spanEq os "geUnsigned" then 178
                    elif spanEq os "htons" || spanEq os "ntohs" then 268
                    elif spanEq os "htonl" || spanEq os "ntohl" then 269
                    else 0
                elif spanEq ms "NativeDefault" then
                    if spanEq os "zeroed" then 90 else 0
                elif spanEq ms "ReadOnlyView" || spanEq ms "BorrowedView" then
                    if spanEq os "ofString" then 91
                    elif spanEq os "ofArray" then 92
                    elif spanEq os "length" then 93
                    elif spanEq os "get" || spanEq os "item" then 94
                    elif spanEq os "slice" then 95
                    else 0
                elif spanEq ms "View" then
                    if spanEq os "ofArray" then 180
                    elif spanEq os "asReadOnly" || spanEq os "asWriteOnly" || spanEq os "asReadWrite" then 181
                    elif spanEq os "length" then 182
                    elif spanEq os "get" || spanEq os "item" then 183
                    elif spanEq os "set" then 184
                    elif spanEq os "slice" then 185
                    else 0
                elif spanEq ms "Arena" then
                    if spanEq os "fromArray" then 190
                    elif spanEq os "alloc" then 191
                    elif spanEq os "allocAligned" then 192
                    elif spanEq os "remaining" then 193
                    elif spanEq os "reset" then 194
                    else 0
                elif spanEq ms "Clifford" then
                    if spanEq os "scalar" then 200
                    elif spanEq os "basis" then 201
                    elif spanEq os "add" then 202
                    elif spanEq os "sub" then 203
                    elif spanEq os "gp" then 204
                    elif spanEq os "outer" then 205
                    elif spanEq os "inner" then 206
                    elif spanEq os "regressive" then 207
                    elif spanEq os "rev" then 208
                    elif spanEq os "involute" then 209
                    elif spanEq os "dual" then 210
                    elif spanEq os "scale" then 211
                    elif spanEq os "grade" then 212
                    elif spanEq os "coeff" then 213
                    elif spanEq os "expectSupport" then 214
                    else 0
                elif spanEq ms "Seq" then
                    if spanEq os "map" then 60
                    elif spanEq os "filter" then 61
                    elif spanEq os "take" then 62
                    elif spanEq os "append" then 63
                    elif spanEq os "collect" then 64
                    elif spanEq os "fold" then 65
                    elif spanEq os "iter" then 66
                    elif spanEq os "exists" then 67
                    elif spanEq os "forall" then 68
                    elif spanEq os "tryHead" then 69
                    elif spanEq os "tryPick" then 70
                    elif spanEq os "toList" then 140
                    elif spanEq os "max" then 141
                    elif spanEq os "minBy" then 142
                    else 0
                elif spanEq ms "List" then
                    if spanEq os "length" then 100
                    elif spanEq os "head" then 101
                    elif spanEq os "tail" then 102
                    elif spanEq os "isEmpty" then 103
                    elif spanEq os "rev" then 104
                    elif spanEq os "map" then 105
                    elif spanEq os "filter" then 106
                    elif spanEq os "fold" then 107
                    elif spanEq os "contains" then 108
                    elif spanEq os "exists" then 109
                    elif spanEq os "forall" then 110
                    elif spanEq os "forall2" then 111
                    elif spanEq os "sumBy" then 112
                    elif spanEq os "toSeq" then 113
                    elif spanEq os "append" then 114
                    else 0
                elif spanEq ms "Map" then
                    if spanEq os "isEmpty" then 120
                    elif spanEq os "add" then 121
                    elif spanEq os "tryFind" then 122
                    elif spanEq os "containsKey" then 123
                    elif spanEq os "remove" then 124
                    elif spanEq os "keys" then 125
                    elif spanEq os "values" then 126
                    elif spanEq os "forall" then 127
                    elif spanEq os "count" then 128
                    else 0
                elif spanEq ms "Set" then
                    if spanEq os "isEmpty" then 130
                    elif spanEq os "count" then 131
                    elif spanEq os "add" then 132
                    elif spanEq os "contains" then 133
                    elif spanEq os "remove" then 134
                    elif spanEq os "union" then 135
                    elif spanEq os "intersect" then 136
                    else 0
                elif spanEq ms "Format" then
                    if spanEq os "int" || spanEq os "int64" || spanEq os "int32" then 71
                    elif spanEq os "float" || spanEq os "float64" then 72
                    else 0
                elif spanEq ms "String" then
                    if spanEq os "concat2" then 73
                    elif spanEq os "length" then 74
                    elif spanEq os "contains" then 78
                    elif spanEq os "concat" then 145
                    elif spanEq os "charAt" then 146
                    elif spanEq os "toBytes" then 164
                    elif spanEq os "fromBytes" then 165
                    elif spanEq os "substring" then 166
                    elif spanEq os "startsWith" then 167
                    elif spanEq os "endsWith" then 168
                    elif spanEq os "indexOf" then 169
                    elif spanEq os "trim" then 170
                    else 0
                elif spanEq ms "Math" then
                    if spanEq os "truncate" then 75
                    else 0
                elif spanEq ms "Console" then
                    if spanEq os "readln" || spanEq os "readLine" then 77
                    else 0
                elif spanEq ms "Parse" then
                    if spanEq os "int" || spanEq os "int64" || spanEq os "int32" then 79
                    elif spanEq os "float" || spanEq os "float64" then 80
                    else 0
                elif spanEq ms "DateTime" then
                    if spanEq os "now" then 81
                    elif spanEq os "utcOffset" then 82
                    elif spanEq os "toLocal" then 83
                    elif spanEq os "hour" then 84
                    elif spanEq os "minute" then 85
                    elif spanEq os "second" then 86
                    elif spanEq os "millisecond" then 87
                    else 0
                elif spanEq ms "Sys" then
                    if spanEq os "nanosleep" then 88
                    else 0
                elif spanEq ms "Async" then
                    if spanEq os "RunSynchronously" then 150
                    elif spanEq os "Parallel" then 151
                    elif spanEq os "Return" then 152
                    else 0
                else 0
            else 0

    /// Classify `headLocal` in file `f`, following both top-level and local `let` aliases (e.g. `let choose = Option.defaultValue`, `let mapOperation = Seq.map`).
    member private this.ClassifyQualifiedCallDeep(f: int, headLocal: int) : int =
        let q = this.ClassifyQualifiedCall(&arenas.[f], headLocal)
        if q > 0 then q
        else
            let a = arenas.[f]
            let mutable cur = headLocal
            while cur >= 0 && cur < a.NodeCount && (byte (a.Nodes.[cur].Header &&& 0xFF) = NodeKind.ExprTypeApp || byte (a.Nodes.[cur].Header &&& 0xFF) = NodeKind.ExprParen) do
                if byte (a.Nodes.[cur].Header &&& 0xFF) = NodeKind.ExprTypeApp && a.Nodes.[cur].Right >= 1 then cur <- a.Extra.[a.Nodes.[cur].Left]
                else cur <- a.Nodes.[cur].Left
            if cur >= 0 && cur < a.NodeCount && byte (a.Nodes.[cur].Header &&& 0xFF) = NodeKind.ExprIdent then
                let tgt = rev.RefTarget.[rev.FileNodeBases.[f] + cur]
                if tgt >= 0 && tgt < sn then
                    let mutable bG = -1
                    if ws.FnIsTop.[tgt] = 1uy && ws.FnParamCount.[tgt] = 0 then bG <- tgt
                    elif ws.FnIsTop.[tgt] = 0uy then
                        let mutable cp = tgt
                        let mutable st = 0
                        while cp >= 0 && cp < sn && bG < 0 && st < 6 do
                            let pk = rev.NodeKind.[cp]
                            if pk = NodeKind.Binding then bG <- cp
                            elif pk = NodeKind.PatNamed || pk = NodeKind.PatTyped || pk = NodeKind.PatParen || pk = NodeKind.PatAttrib || pk = NodeKind.PatLongIdent then
                                cp <- rev.Parent.[cp]
                            else st <- 6
                            st <- st + 1
                    if bG >= 0 then
                        let tf = int rev.NodeFile.[bG]
                        let ta = arenas.[tf]
                        let tbn = ta.Nodes.[rev.SyntaxOrigin.[bG]]
                        if tbn.Right >= 2 && (byte ((tbn.Header >>> 8) &&& 0xFF) &&& 2uy) = 0uy then
                            this.ClassifyQualifiedCall(&arenas.[tf], ta.Extra.[tbn.Left + 1])
                        else 0
                    else 0
                else 0
            else 0

    /// Return true if type `tyId` contains any polymorphic `TypeVar`.
    member private this.TypeHasTypeVar(tyId: int, depth: int) : bool =
        if depth > 8 || tyId < 0 then false
        else
            let r = ts.Find(tyId)
            match ts.Kinds.[r] with
            | PhgTypeKind.TypeVar -> true
            | PhgTypeKind.Fun | PhgTypeKind.Result ->
                this.TypeHasTypeVar(ts.Data0.[r], depth + 1) || this.TypeHasTypeVar(ts.Data1.[r], depth + 1)
            | PhgTypeKind.Option | PhgTypeKind.Array | PhgTypeKind.List | PhgTypeKind.Seq | PhgTypeKind.Measure ->
                this.TypeHasTypeVar(ts.Data0.[r], depth + 1)
            | _ -> false

    /// Return true if top-level binding `fnG` is a small polymorphic non-recursive function safe to monomorphize inline at call sites.
    member private this.IsPolymorphicNonRecursiveFn(fnG: int) : bool =
        if fnG < 0 || fnG >= sn || ws.FnIsTop.[fnG] <> 1uy || ws.FnParamCount.[fnG] = 0 || fnG = entryBindingG then false
        elif not (this.TypeHasTypeVar(rev.NodeType.[fnG], 0)) then false
        else
            let f = int rev.NodeFile.[fnG]
            let a = arenas.[f]
            let bn = a.Nodes.[rev.SyntaxOrigin.[fnG]]
            let isRec = (byte ((bn.Header >>> 8) &&& 0xFF) &&& 1uy) <> 0uy
            if isRec || bn.Right < 2 then false
            else
                // Also ensure it is not an `[<FidelityExtern>]` function
                let attrsId = if bn.Right >= 4 then a.Extra.[bn.Left + 3] else -1
                (tryExtractFidelityExternSymbol &arenas.[f] attrsId).IsNone

    /// Bind type override on pattern nodes (for inline monomorphization of polymorphic helpers like `isOk`/`isError`/`invoke`).
    member private this.BindPatternTypeOverride(f: int, patLocal: int, tyId: int) =
        let a = arenas.[f]
        if patLocal >= 0 && patLocal < a.NodeCount then
            let baseId = rev.FileNodeBases.[f]
            let g = baseId + patLocal
            let p = a.Nodes.[patLocal]
            match byte (p.Header &&& 0xFF) with
            | NodeKind.PatNamed -> ws.DefTypeOverride.[g] <- tyId
            | NodeKind.PatParen | NodeKind.PatTyped ->
                this.BindPatternTypeOverride(f, p.Left, tyId)
            | NodeKind.PatAttrib ->
                this.BindPatternTypeOverride(f, p.Right, tyId)
            | NodeKind.PatAs ->
                this.BindPatternTypeOverride(f, p.Left, tyId)
                this.BindPatternTypeOverride(f, p.Right, tyId)
            | NodeKind.PatLongIdent when byte ((p.Header >>> 8) &&& 0xFF) = 0uy ->
                ws.DefTypeOverride.[g] <- tyId
            | _ -> ()

    /// Bind return-kind override on pattern nodes (for partial apps like `let selectFunction = Option.defaultValue fallbackFunction`).
    member private this.BindPatternRetKindOverride(f: int, patLocal: int, retK: byte) =
        let a = arenas.[f]
        if patLocal >= 0 && patLocal < a.NodeCount then
            let baseId = rev.FileNodeBases.[f]
            let g = baseId + patLocal
            let p = a.Nodes.[patLocal]
            match byte (p.Header &&& 0xFF) with
            | NodeKind.PatNamed -> ws.DefRetKindOverride.[g] <- retK
            | NodeKind.PatParen | NodeKind.PatTyped ->
                this.BindPatternRetKindOverride(f, p.Left, retK)
            | NodeKind.PatAttrib ->
                this.BindPatternRetKindOverride(f, p.Right, retK)
            | NodeKind.PatAs ->
                this.BindPatternRetKindOverride(f, p.Left, retK)
                this.BindPatternRetKindOverride(f, p.Right, retK)
            | NodeKind.PatLongIdent when byte ((p.Header >>> 8) &&& 0xFF) = 0uy ->
                ws.DefRetKindOverride.[g] <- retK
            | _ -> ()

    /// Infer concrete MLIR return kind of a callback argument expression (`ExprLambda`, top/local fn, or typed `Fun` expr).
    member private this.InferCallbackRetKind(f: int, fnArgLoc: int, fallbackK: byte) : byte =
        let a = arenas.[f]
        let baseId = rev.FileNodeBases.[f]
        let mutable cur = fnArgLoc
        while cur >= 0 && cur < a.NodeCount && byte (a.Nodes.[cur].Header &&& 0xFF) = NodeKind.ExprParen && a.Nodes.[cur].Left >= 0 do
            cur <- a.Nodes.[cur].Left
        if cur >= 0 && cur < a.NodeCount then
            let g2 = baseId + cur
            if byte (a.Nodes.[cur].Header &&& 0xFF) = NodeKind.ExprLambda then
                ws.FnRetKind.[g2]
            else
                let tgt = rev.RefTarget.[g2]
                if tgt >= 0 && tgt < sn && (ws.FnIsTop.[tgt] = 1uy || ws.FnIsTop.[tgt] = 3uy) && ws.FnParamCount.[tgt] >= 1 then
                    ws.FnRetKind.[tgt]
                else
                    let ft = ts.Find(rev.NodeType.[g2])
                    if ts.Kinds.[ft] = PhgTypeKind.Fun then
                        let rt = ts.Find(ts.Data1.[ft])
                        if ts.Kinds.[rt] <> PhgTypeKind.TypeVar then classifyPhgType ts regBits rt
                        else fallbackK
                    else fallbackK
        else fallbackK

    /// Structural fallback to infer the payload `MlirValKind` of an `Option<'a>` expression even when HM left a `TypeVar` (e.g. partial `Option.orElse`/`Option.orElseWith`).
    member private this.InferOptionPayloadKind(f: int, exprLoc: int, depth: int) : byte =
        let a = arenas.[f]
        if depth > 6 || exprLoc < 0 || exprLoc >= a.NodeCount then 255uy
        else
            let baseId = rev.FileNodeBases.[f]
            let mutable cur = exprLoc
            while cur >= 0 && cur < a.NodeCount && (byte (a.Nodes.[cur].Header &&& 0xFF) = NodeKind.ExprParen || byte (a.Nodes.[cur].Header &&& 0xFF) = NodeKind.ExprTyped) do
                cur <- a.Nodes.[cur].Left
            if cur < 0 || cur >= a.NodeCount then 255uy
            else
                let g2 = baseId + cur
                let ty = ts.Find(rev.NodeType.[g2])
                if ts.Kinds.[ty] = PhgTypeKind.Option && ts.Kinds.[ts.Find(ts.Data0.[ty])] <> PhgTypeKind.TypeVar then
                    classifyPhgType ts regBits ts.Data0.[ty]
                else
                    let nd = a.Nodes.[cur]
                    match byte (nd.Header &&& 0xFF) with
                    | NodeKind.ExprSeq -> this.InferOptionPayloadKind(f, nd.Right, depth + 1)
                    | NodeKind.ExprLetOrUse when nd.Right >= 1 -> this.InferOptionPayloadKind(f, a.Extra.[nd.Left + nd.Right - 1], depth + 1)
                    | NodeKind.ExprLambda when nd.Right >= 2 -> this.InferOptionPayloadKind(f, a.Extra.[nd.Left + nd.Right - 1], depth + 1)
                    | NodeKind.ExprApp ->
                        let mutable h = cur
                        let mutable args = Array.zeroCreate<int> 4
                        let mutable ac = 0
                        while h >= 0 && h < a.NodeCount && byte (a.Nodes.[h].Header &&& 0xFF) = NodeKind.ExprApp && ac < 4 do
                            args.[ac] <- a.Nodes.[h].Right
                            ac <- ac + 1
                            h <- a.Nodes.[h].Left
                        // args are in reverse order: args.[ac-1] is first arg, args.[0] is last arg
                        if h >= 0 && h < a.NodeCount && ac = 1 && byte (a.Nodes.[h].Header &&& 0xFF) = NodeKind.ExprIdent &&
                           a.Nodes.[h].Token >= 0 && spanEq (a.TokenSpan(a.Nodes.[h].Token)) "Some" then
                            let payL = args.[0]
                            if payL >= 0 && payL < a.NodeCount then
                                let pk = byte (a.Nodes.[payL].Header &&& 0xFF)
                                if pk = NodeKind.ExprLambda || pk = NodeKind.ExprRecord || pk = NodeKind.ExprTuple then MlirValKind.MemRefI8
                                elif pk = NodeKind.ExprIdent && a.Nodes.[payL].Token >= 0 && spanEq (a.TokenSpan(a.Nodes.[payL].Token)) "None" then MlirValKind.MemRefI8
                                else
                                    let pTy = ts.Find(rev.NodeType.[baseId + payL])
                                    if ts.Kinds.[pTy] <> PhgTypeKind.TypeVar then classifyPhgType ts regBits pTy
                                    else
                                        let pDef = rev.RefTarget.[baseId + payL]
                                        if pDef >= 0 && pDef < sn && ws.DefSsa.[pDef] >= 0 then ws.DefKind.[pDef] else 255uy
                            else 255uy
                        else
                            let q = this.ClassifyQualifiedCallDeep(f, h)
                            if q = 8 && ac >= 1 then // Option.orElse a0 [a1]
                                let k0 = this.InferOptionPayloadKind(f, args.[ac - 1], depth + 1)
                                if k0 <> 255uy then k0 elif ac >= 2 then this.InferOptionPayloadKind(f, args.[ac - 2], depth + 1) else 255uy
                            elif q = 9 && ac >= 1 then // Option.orElseWith thunk [a1]
                                let k1 = if ac >= 2 then this.InferOptionPayloadKind(f, args.[ac - 2], depth + 1) else 255uy
                                if k1 <> 255uy then k1 else this.InferOptionPayloadKind(f, args.[ac - 1], depth + 1)
                            elif q = 0 && ac = 1 then
                                let kArg = this.InferOptionPayloadKind(f, args.[0], depth + 1)
                                if kArg <> 255uy then kArg else this.InferOptionPayloadKind(f, h, depth + 1)
                            else 255uy
                    | NodeKind.ExprIdent ->
                        let defG = rev.RefTarget.[g2]
                        if defG >= 0 && defG < sn then
                            // Walk up PatNamed -> Binding to inspect its RHS!
                            let mutable bG = -1
                            let mutable cp = defG
                            let mutable st = 0
                            while cp >= 0 && cp < sn && bG < 0 && st < 6 do
                                if rev.NodeKind.[cp] = NodeKind.Binding then bG <- cp
                                else cp <- rev.Parent.[cp]
                                st <- st + 1
                            if bG >= 0 then
                                let bf = int rev.NodeFile.[bG]
                                let ba = arenas.[bf]
                                let bnd = ba.Nodes.[rev.SyntaxOrigin.[bG]]
                                if bnd.Right >= 2 then this.InferOptionPayloadKind(bf, ba.Extra.[bnd.Left + 1], depth + 1)
                                else 255uy
                            else 255uy
                        else 255uy
                    | _ -> 255uy

    /// Infer `(okOrSomePayloadKind, errPayloadKind)` from a PHG `Option<'a>` or `Result<'a, 'e>` node type.
    member private _.InferContainerPayloadKinds(nodeG: int, fallbackOkK: byte, fallbackErrK: byte) : struct (byte * byte) =
        if nodeG >= 0 && nodeG < sn then
            let ty = ts.Find(rev.NodeType.[nodeG])
            match ts.Kinds.[ty] with
            | PhgTypeKind.Option ->
                let okK = classifyPhgType ts regBits ts.Data0.[ty]
                struct (okK, fallbackErrK)
            | PhgTypeKind.Result ->
                let okK = classifyPhgType ts regBits ts.Data0.[ty]
                let errK = classifyPhgType ts regBits ts.Data1.[ty]
                struct (okK, errK)
            | _ -> struct (fallbackOkK, fallbackErrK)
        else struct (fallbackOkK, fallbackErrK)

    /// Allocate a 16-byte Option (`tag = 0` None, `tag = 1` Some) with optional payload at offset 8.
    member private this.EmitOptionAlloc(indent: int, isSome: bool, paySsa: int, payK: byte) : int =
        let buf = this.AllocHeapBytes(indent, 16)
        let tagS = this.FreshSsa()
        w.WriteIndent(indent); w.WriteSsa(tagS); w.WriteAscii(" = arith.constant "); w.WriteInt(if isSome then 1 else 0); w.WriteAscii(" : i8\n")
        this.StoreBytesPortable(indent, buf, 0, tagS, MlirValKind.I8)
        if isSome then this.StoreBytesPortable(indent, buf, 8, paySsa, payK)
        buf

    /// True iff `tyId` is `option<ReadOnlyView<byte>>`, which uses zero-alloc null-niche representation
    /// (`None` = null-aligned `memref<?xi8>` via `@__phg_view_from_raw(0, 0)`, `Some v` = `v` directly).
    member private _.IsNullNicheViewOptionTy(tyId: int) : bool =
        if tyId < 0 then false
        else
            let t = ts.Find(tyId)
            ts.Kinds.[t] = PhgTypeKind.Option && ts.KindOf(ts.Data0.[t]) = PhgTypeKind.ReadOnlyView

    member private this.IsNullNicheViewOptionNode(nodeG: int) : bool =
        if nodeG < 0 || nodeG >= sn then false
        else
            if this.IsNullNicheViewOptionTy(rev.NodeType.[nodeG]) then true
            else
                let defG = rev.RefTarget.[nodeG]
                defG >= 0 && defG < sn && ws.DefTypeOverride.[defG] >= 0 && this.IsNullNicheViewOptionTy(ws.DefTypeOverride.[defG])

    member private this.EmitNullViewNone(indent: int) : int =
        usesViewFromRaw <- true
        let zIdx = this.EmitZeroValue(indent, MlirValKind.Index)
        let zLen = this.EmitZeroValue(indent, MlirValKind.I64)
        let v = this.FreshSsa()
        w.WriteIndent(indent); w.WriteSsa(v); w.WriteAscii(" = func.call @__phg_view_from_raw("); w.WriteSsa(zIdx); w.WriteAscii(", "); w.WriteSsa(zLen); w.WriteAscii(") : (index, i64) -> memref<?xi8>\n")
        v

    member private this.EmitNullViewIsSome(indent: int, viewSsa: int) : int =
        let ptrIdx = this.FreshSsa()
        w.WriteIndent(indent); w.WriteSsa(ptrIdx); w.WriteAscii(" = memref.extract_aligned_pointer_as_index "); w.WriteSsa(viewSsa); w.WriteAscii(" : memref<?xi8> -> index\n")
        let zIdx = this.EmitZeroValue(indent, MlirValKind.Index)
        let isSome = this.FreshSsa()
        w.WriteIndent(indent); w.WriteSsa(isSome); w.WriteAscii(" = arith.cmpi ne, "); w.WriteSsa(ptrIdx); w.WriteAscii(", "); w.WriteSsa(zIdx); w.WriteAscii(" : index\n")
        isSome

    member private _.RecordExternLibrary(lib: string) =
        if not (String.IsNullOrWhiteSpace(lib)) then
            let mutable dup = false
            for i = 0 to ws.ExternLibraries.Count - 1 do
                if ws.ExternLibraries.[i] = lib then dup <- true
            if not dup then ws.ExternLibraries.Add(lib)

    /// Marshal a Clef UTF-8 string (`memref<?xi8>`) to a call-scoped NUL-terminated C string address (`index`),
    /// using 100% portable `memref` + `scf` + `arith` ops (zero `llvm.*` ops!).
    member private this.EmitNullTerminatedCStringAsIndex(indent: int, strSsa: int) : int =
        usesCstrZeroCopy <- true
        let c0 = this.FreshSsa()
        w.WriteIndent(indent); w.WriteSsa(c0); w.WriteAscii(" = arith.constant 0 : index\n")
        let zc = this.FreshSsa()
        w.WriteIndent(indent); w.WriteSsa(zc); w.WriteAscii(" = func.call @__phg_cstr_try_zero_copy("); w.WriteSsa(strSsa); w.WriteAscii(") : (memref<?xi8>) -> index\n")
        let needCopy = this.FreshSsa()
        w.WriteIndent(indent); w.WriteSsa(needCopy); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(zc); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : index\n")
        let resPtr = this.FreshSsa()
        w.WriteIndent(indent); w.WriteSsa(resPtr); w.WriteAscii(" = scf.if "); w.WriteSsa(needCopy); w.WriteAscii(" -> (index) {\n")
        let c1 = this.FreshSsa()
        w.WriteIndent(indent + 1); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : index\n")
        let lenIdx = this.FreshSsa()
        w.WriteIndent(indent + 1); w.WriteSsa(lenIdx); w.WriteAscii(" = memref.dim "); w.WriteSsa(strSsa); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : memref<?xi8>\n")
        let lenPlus1 = this.FreshSsa()
        w.WriteIndent(indent + 1); w.WriteSsa(lenPlus1); w.WriteAscii(" = arith.addi "); w.WriteSsa(lenIdx); w.WriteAscii(", "); w.WriteSsa(c1); w.WriteAscii(" : index\n")
        let zbuf = this.FreshSsa()
        w.WriteIndent(indent + 1); w.WriteSsa(zbuf); w.WriteAscii(" = memref.alloca("); w.WriteSsa(lenPlus1); w.WriteAscii(") : memref<?xi8>\n")
        let iv = this.FreshSsa()
        w.WriteIndent(indent + 1); w.WriteAscii("scf.for "); w.WriteSsa(iv); w.WriteAscii(" = "); w.WriteSsa(c0); w.WriteAscii(" to "); w.WriteSsa(lenIdx); w.WriteAscii(" step "); w.WriteSsa(c1); w.WriteAscii(" {\n")
        let b = this.FreshSsa()
        w.WriteIndent(indent + 2); w.WriteSsa(b); w.WriteAscii(" = memref.load "); w.WriteSsa(strSsa); w.WriteByte('['B); w.WriteSsa(iv); w.WriteAscii("] : memref<?xi8>\n")
        w.WriteIndent(indent + 2); w.WriteAscii("memref.store "); w.WriteSsa(b); w.WriteAscii(", "); w.WriteSsa(zbuf); w.WriteByte('['B); w.WriteSsa(iv); w.WriteAscii("] : memref<?xi8>\n")
        w.WriteIndent(indent + 1); w.WriteAscii("}\n")
        let nul8 = this.FreshSsa()
        w.WriteIndent(indent + 1); w.WriteSsa(nul8); w.WriteAscii(" = arith.constant 0 : i8\n")
        w.WriteIndent(indent + 1); w.WriteAscii("memref.store "); w.WriteSsa(nul8); w.WriteAscii(", "); w.WriteSsa(zbuf); w.WriteByte('['B); w.WriteSsa(lenIdx); w.WriteAscii("] : memref<?xi8>\n")
        let ptrIdx = this.FreshSsa()
        w.WriteIndent(indent + 1); w.WriteSsa(ptrIdx); w.WriteAscii(" = memref.extract_aligned_pointer_as_index "); w.WriteSsa(zbuf); w.WriteAscii(" : memref<?xi8> -> index\n")
        w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(ptrIdx); w.WriteAscii(" : index\n")
        w.WriteIndent(indent); w.WriteAscii("} else {\n")
        w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(zc); w.WriteAscii(" : index\n")
        w.WriteIndent(indent); w.WriteAscii("}\n")
        resPtr

    /// Marshal a Clef `Option<CHandle<'T>>` / `Option<FnPtr<'F>>` / `Option<string>` / `Option<nativeint>` to C pointer word (`index`):
    /// `None` -> `0 : index`, `Some v` -> handle/string address (`ffi-boundary.md §4.1`).
    member private this.EmitOptionToIndex(indent: int, optSsa: int, innerTy: int) : int =
        let optBuf = optSsa
        let tag8 = this.LoadBytesPortable(indent, optBuf, 0, MlirValKind.I8)
        let c1 = this.FreshSsa()
        w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : i8\n")
        let isSome = this.FreshSsa()
        w.WriteIndent(indent); w.WriteSsa(isSome); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(c1); w.WriteAscii(" : i8\n")
        let innerK = if innerTy >= 0 then ts.KindOf(innerTy) else PhgTypeKind.Unknown
        let resIdx = this.FreshSsa()
        w.WriteIndent(indent); w.WriteSsa(resIdx); w.WriteAscii(" = scf.if "); w.WriteSsa(isSome); w.WriteAscii(" -> (index) {\n")
        if innerK = PhgTypeKind.String then
            usesRefBoxing <- true
            let strH = this.LoadBytesPortable(indent + 1, optBuf, 8, MlirValKind.I64)
            let strRef = this.FreshSsa()
            w.WriteIndent(indent + 1); w.WriteSsa(strRef); w.WriteAscii(" = func.call @__phg_unbox_ref("); w.WriteSsa(strH); w.WriteAscii(") : (i64) -> memref<?xi8>\n")
            let ptrIdx = this.EmitNullTerminatedCStringAsIndex(indent + 1, strRef)
            w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(ptrIdx); w.WriteAscii(" : index\n")
        else
            let rawIdx = this.LoadBytesPortable(indent + 1, optBuf, 8, MlirValKind.Index)
            w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(rawIdx); w.WriteAscii(" : index\n")
        w.WriteIndent(indent); w.WriteAscii("} else {\n")
        let zIdx = this.EmitZeroValue(indent + 1, MlirValKind.Index)
        w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(zIdx); w.WriteAscii(" : index\n")
        w.WriteIndent(indent); w.WriteAscii("}\n")
        resIdx

    /// Marshal a C nullable pointer word (`index`) into Clef `Option<CHandle<'T>>` / `Option<FnPtr<'F>>` (`ffi-boundary.md §4.2`).
    member private this.EmitIndexToOptionHandle(indent: int, rawPtrSsa: int) : int =
        let zIdx = this.EmitZeroValue(indent, MlirValKind.Index)
        let isNull = this.FreshSsa()
        w.WriteIndent(indent); w.WriteSsa(isNull); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(rawPtrSsa); w.WriteAscii(", "); w.WriteSsa(zIdx); w.WriteAscii(" : index\n")
        let optRes = this.FreshSsa()
        w.WriteIndent(indent); w.WriteSsa(optRes); w.WriteAscii(" = scf.if "); w.WriteSsa(isNull); w.WriteAscii(" -> (memref<?xi8>) {\n")
        let noneB = this.EmitOptionAlloc(indent + 1, false, 0, MlirValKind.I8)
        w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(noneB); w.WriteAscii(" : memref<?xi8>\n")
        w.WriteIndent(indent); w.WriteAscii("} else {\n")
        let someB = this.EmitOptionAlloc(indent + 1, true, rawPtrSsa, MlirValKind.Index)
        w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(someB); w.WriteAscii(" : memref<?xi8>\n")
        w.WriteIndent(indent); w.WriteAscii("}\n")
        optRes

    /// Marshal one Clef argument value (`argSsa`, `argK`, `clefArgTy`) to its target C ABI portable MLIR kind (`targetAbiK`).
    member private this.EmitExternArgMarshal(indent: int, argSsa: int, argK: byte, clefArgTy: int, targetAbiK: byte) : int =
        let rTy = if clefArgTy >= 0 then ts.Find(clefArgTy) else -1
        let tk = if rTy >= 0 then ts.Kinds.[rTy] else PhgTypeKind.Unknown
        if targetAbiK = MlirValKind.Index then
            if tk = PhgTypeKind.Option && argK = MlirValKind.MemRefI8 then
                this.EmitOptionToIndex(indent, argSsa, ts.Data0.[rTy])
            elif tk = PhgTypeKind.String && argK = MlirValKind.MemRefI8 then
                this.EmitNullTerminatedCStringAsIndex(indent, argSsa)
            elif argK >= MlirValKind.MemRefI8 then
                // ReadOnlyView / Array / Record / ByteArray -> portable aligned pointer as index
                let ptrIdx = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(ptrIdx); w.WriteAscii(" = memref.extract_aligned_pointer_as_index "); w.WriteSsa(argSsa); w.WriteAscii(" : "); writeValKind w argK; w.WriteAscii(" -> index\n")
                ptrIdx
            else
                this.Coerce(indent, argSsa, argK, MlirValKind.Index)
        else
            this.Coerce(indent, argSsa, argK, targetAbiK)

    /// Allocate a 16-byte Result (`tag = 0` Ok, `tag = 1` Error) with payload at offset 8.
    member private this.EmitResultAlloc(indent: int, isError: bool, paySsa: int, payK: byte) : int =
        let buf = this.AllocHeapBytes(indent, 16)
        let tagS = this.FreshSsa()
        w.WriteIndent(indent); w.WriteSsa(tagS); w.WriteAscii(" = arith.constant "); w.WriteInt(if isError then 1 else 0); w.WriteAscii(" : i8\n")
        this.StoreBytesPortable(indent, buf, 0, tagS, MlirValKind.I8)
        this.StoreBytesPortable(indent, buf, 8, paySsa, payK)
        buf

    /// Allocate a fresh typed array of `countIdx` elements and copy from `srcArr` via portable `scf.for`.
    member private this.EmitTypedArrayCopy(indent: int, srcArr: int, arrK: byte, countIdx: int) : struct (int * byte) =
        let ak = if arrK >= MlirValKind.MemRefI8 then arrK else MlirValKind.MemRefI64
        let elemK = elemKindOfMemRef ak
        let dst = this.FreshSsa()
        w.WriteIndent(indent); w.WriteSsa(dst); w.WriteAscii(" = memref.alloc("); w.WriteSsa(countIdx); w.WriteAscii(") : "); writeValKind w ak; w.WriteByte('\n'B)
        let c0 = this.EmitZeroValue(indent, MlirValKind.Index)
        let c1 = this.FreshSsa()
        w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : index\n")
        let iv = this.FreshSsa()
        w.WriteIndent(indent); w.WriteAscii("scf.for "); w.WriteSsa(iv); w.WriteAscii(" = "); w.WriteSsa(c0)
        w.WriteAscii(" to "); w.WriteSsa(countIdx); w.WriteAscii(" step "); w.WriteSsa(c1); w.WriteAscii(" {\n")
        let v = this.FreshSsa()
        w.WriteIndent(indent + 1); w.WriteSsa(v); w.WriteAscii(" = memref.load "); w.WriteSsa(srcArr); w.WriteByte('['B); w.WriteSsa(iv); w.WriteAscii("] : "); writeValKind w ak; w.WriteByte('\n'B)
        w.WriteIndent(indent + 1); w.WriteAscii("memref.store "); w.WriteSsa(v); w.WriteAscii(", "); w.WriteSsa(dst); w.WriteByte('['B); w.WriteSsa(iv); w.WriteAscii("] : "); writeValKind w ak; w.WriteByte('\n'B)
        w.WriteIndent(indent); w.WriteAscii("}\n")
        struct (dst, ak)

    /// Invoke a runtime closure handle (`envSsa : memref<?xi8>`):
    /// `[0] = tag`: `1..closureCount` (lambdas), `10000+fi` (top fns), `20000+li` (local fns), `30000+qOp` (partial/first-class Option/Result intrinsics).
    member private this.EmitInvokeClosure(indent: int, envSsa: int, argBase: int, argCnt: int, resK: byte) : struct (int * byte) =
        this.EmitInvokeClosureImpl(indent, envSsa, argBase, argCnt, resK, true)

    member private this.EmitInvokeClosureImpl(indent: int, envSsa: int, argBase: int, argCnt: int, resK: byte, allowIntrinsics: bool) : struct (int * byte) =
        // O(S + C) scaling optimization: when there are > 4 dispatchable closures/functions, outline the
        // `scf.index_switch` into a single shared `@__phg_inv_<sig>` helper per unique signature instead
        // of repeating all `closureCount` switch cases inline at every indirect call site!
        if not emittingOutlinedInvoke && (closureCount + escapingTopFuncs.Count + localFnCount > 4) then
            let sbKey = System.Text.StringBuilder(32)
            sbKey.Append(if allowIntrinsics then 'i' else 'n') |> ignore
            sbKey.Append(int resK) |> ignore
            sbKey.Append('_') |> ignore
            let argKinds = Array.zeroCreate<byte> argCnt
            for j = 0 to argCnt - 1 do
                let k = ws.ArgKindScratch.[argBase + j]
                argKinds.[j] <- k
                sbKey.Append('a') |> ignore
                sbKey.Append(int k) |> ignore
            let sigKey = sbKey.ToString()
            if not (outlinedInvokeSigs.ContainsKey(sigKey)) then
                outlinedInvokeSigs.[sigKey] <- struct (argKinds, resK, allowIntrinsics)
                outlinedInvokeOrder.Add(sigKey)
            let callS = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(callS); w.WriteAscii(" = func.call @__phg_inv_"); w.WriteAscii(sigKey)
            w.WriteByte('('B); w.WriteSsa(envSsa)
            for j = 0 to argCnt - 1 do w.WriteAscii(", "); w.WriteSsa(ws.ArgSsaScratch.[argBase + j])
            w.WriteAscii(") : (memref<?xi8>")
            for j = 0 to argCnt - 1 do w.WriteAscii(", "); writeValKind w argKinds.[j]
            w.WriteAscii(") -> "); writeValKind w resK; w.WriteByte('\n'B)
            struct (callS, resK)
        else
        let tagIdx = this.LoadBytesPortable(indent, envSsa, 0, MlirValKind.Index)
        let resS = this.FreshSsa()
        w.WriteIndent(indent); w.WriteSsa(resS); w.WriteAscii(" = scf.index_switch "); w.WriteSsa(tagIdx); w.WriteAscii(" -> "); writeValKind w resK; w.WriteByte('\n'B)
        let coerced = Array.zeroCreate<int> (max 1 argCnt)
        // 1. Lambda closures (`case ci + 1`)
        for ci = 0 to closureCount - 1 do
            let lamG = ws.ClosureIds.[ci]
            if ws.FnParamCount.[lamG] = argCnt then
                let pStart = ws.FnParamStart.[lamG]
                let rk = ws.FnRetKind.[lamG]
                w.WriteIndent(indent); w.WriteAscii("case "); w.WriteInt(ci + 1); w.WriteAscii(" {\n")
                for j = 0 to argCnt - 1 do
                    coerced.[j] <- this.Coerce(indent + 1, ws.ArgSsaScratch.[argBase + j], ws.ArgKindScratch.[argBase + j], ws.FnParamKinds.[pStart + j])
                let callS = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(callS); w.WriteAscii(" = func.call @__clos_"); w.WriteInt(lamG)
                w.WriteByte('('B); w.WriteSsa(envSsa)
                for j = 0 to argCnt - 1 do w.WriteAscii(", "); w.WriteSsa(coerced.[j])
                w.WriteAscii(") : (memref<?xi8>")
                for j = 0 to argCnt - 1 do w.WriteAscii(", "); writeValKind w ws.FnParamKinds.[pStart + j]
                w.WriteAscii(") -> "); writeValKind w rk; w.WriteByte('\n'B)
                let cv = this.Coerce(indent + 1, callS, rk, resK)
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(cv); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("}\n")
        // 2. First-class top-level functions (`case 10000 + fi`) — filtered to functions that actually escape as values!
        for fi = 0 to topFuncCount - 1 do
            let fnG = ws.TopFuncs.[fi]
            if fnG <> entryBindingG && ws.FnParamCount.[fnG] = argCnt && escapingTopFuncs.Contains(fnG) then
                let pStart = ws.FnParamStart.[fnG]
                let rk = ws.FnRetKind.[fnG]
                w.WriteIndent(indent); w.WriteAscii("case "); w.WriteInt(10000 + fi); w.WriteAscii(" {\n")
                for j = 0 to argCnt - 1 do
                    coerced.[j] <- this.Coerce(indent + 1, ws.ArgSsaScratch.[argBase + j], ws.ArgKindScratch.[argBase + j], ws.FnParamKinds.[pStart + j])
                let callS = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(callS); w.WriteAscii(" = func.call ")
                this.WriteBindingSymbol(fnG)
                w.WriteByte('('B)
                for j = 0 to argCnt - 1 do
                    if j > 0 then w.WriteAscii(", ")
                    w.WriteSsa(coerced.[j])
                w.WriteAscii(") : (")
                for j = 0 to argCnt - 1 do
                    if j > 0 then w.WriteAscii(", ")
                    writeValKind w ws.FnParamKinds.[pStart + j]
                w.WriteAscii(") -> "); writeValKind w rk; w.WriteByte('\n'B)
                let cv = this.Coerce(indent + 1, callS, rk, resK)
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(cv); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("}\n")
        // 3. First-class lifted local functions (`case 20000 + li`, captures stored in `envSsa[8 + ci*8]`)
        for li = 0 to localFnCount - 1 do
            let fnG = ws.LocalFnIds.[li]
            if ws.FnParamCount.[fnG] = argCnt then
                let capStart = ws.LocalFnCapStart.[fnG]
                let capCnt = ws.LocalFnCapCount.[fnG]
                let pStart = ws.FnParamStart.[fnG]
                let rk = ws.FnRetKind.[fnG]
                w.WriteIndent(indent); w.WriteAscii("case "); w.WriteInt(20000 + li); w.WriteAscii(" {\n")
                let capSsas = Array.zeroCreate<int> (max 1 capCnt)
                for ci = 0 to capCnt - 1 do
                    capSsas.[ci] <- this.LoadBytesPortable(indent + 1, envSsa, 8 + ci * 8, ws.LiftedCapKinds.[capStart + ci])
                for j = 0 to argCnt - 1 do
                    coerced.[j] <- this.Coerce(indent + 1, ws.ArgSsaScratch.[argBase + j], ws.ArgKindScratch.[argBase + j], ws.FnParamKinds.[pStart + j])
                let callS = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(callS); w.WriteAscii(" = func.call @__local_"); w.WriteInt(fnG)
                w.WriteByte('('B)
                let mutable emitted = 0
                for ci = 0 to capCnt - 1 do
                    if emitted > 0 then w.WriteAscii(", ")
                    w.WriteSsa(capSsas.[ci]); emitted <- emitted + 1
                for j = 0 to argCnt - 1 do
                    if emitted > 0 then w.WriteAscii(", ")
                    w.WriteSsa(coerced.[j]); emitted <- emitted + 1
                w.WriteAscii(") : (")
                emitted <- 0
                for ci = 0 to capCnt - 1 do
                    if emitted > 0 then w.WriteAscii(", ")
                    writeValKind w ws.LiftedCapKinds.[capStart + ci]; emitted <- emitted + 1
                for j = 0 to argCnt - 1 do
                    if emitted > 0 then w.WriteAscii(", ")
                    writeValKind w ws.FnParamKinds.[pStart + j]; emitted <- emitted + 1
                w.WriteAscii(") -> "); writeValKind w rk; w.WriteByte('\n'B)
                let cv = this.Coerce(indent + 1, callS, rk, resK)
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(cv); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("}\n")
        // 4. Partially-applied & first-class Option.*/Result.* intrinsic closures (`case 30000 + qOp`)
        if allowIntrinsics && argCnt = 1 && usedPartialIntrinsics <> 0UL then
            let a0S = ws.ArgSsaScratch.[argBase]
            let a0K = ws.ArgKindScratch.[argBase]
            let hasBit (q: int) = (usedPartialIntrinsics &&& (1UL <<< q)) <> 0UL
            if hasBit 6 then // Option.defaultValue defVal
                w.WriteIndent(indent); w.WriteAscii("case 30006 {\n")
                let optB = this.Coerce(indent + 1, a0S, a0K, MlirValKind.MemRefI8)
                let tag8 = this.LoadBytesPortable(indent + 1, optB, 0, MlirValKind.I8)
                let c1 = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : i8\n")
                let isSome = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(isSome); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(c1); w.WriteAscii(" : i8\n")
                let rS = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(rS); w.WriteAscii(" = scf.if "); w.WriteSsa(isSome); w.WriteAscii(" -> ("); writeValKind w resK; w.WriteAscii(") {\n")
                let pay = this.LoadBytesPortable(indent + 2, optB, 8, resK)
                w.WriteIndent(indent + 2); w.WriteAscii("scf.yield "); w.WriteSsa(pay); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent + 1); w.WriteAscii("} else {\n")
                let dv = this.LoadBytesPortable(indent + 2, envSsa, 8, resK)
                w.WriteIndent(indent + 2); w.WriteAscii("scf.yield "); w.WriteSsa(dv); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent + 1); w.WriteAscii("}\n")
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(rS); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("}\n")
            if hasBit 7 then // Option.defaultWith thunk
                w.WriteIndent(indent); w.WriteAscii("case 30007 {\n")
                let optB = this.Coerce(indent + 1, a0S, a0K, MlirValKind.MemRefI8)
                let tag8 = this.LoadBytesPortable(indent + 1, optB, 0, MlirValKind.I8)
                let c1 = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : i8\n")
                let isSome = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(isSome); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(c1); w.WriteAscii(" : i8\n")
                let rS = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(rS); w.WriteAscii(" = scf.if "); w.WriteSsa(isSome); w.WriteAscii(" -> ("); writeValKind w resK; w.WriteAscii(") {\n")
                let pay = this.LoadBytesPortable(indent + 2, optB, 8, resK)
                w.WriteIndent(indent + 2); w.WriteAscii("scf.yield "); w.WriteSsa(pay); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent + 1); w.WriteAscii("} else {\n")
                let thunkB = this.LoadBytesPortable(indent + 2, envSsa, 8, MlirValKind.MemRefI8)
                let cb = argTop
                ws.EnsureArgScratch(cb + 2); argTop <- cb + 1
                ws.ArgSsaScratch.[cb] <- this.EmitZeroValue(indent + 2, MlirValKind.I32); ws.ArgKindScratch.[cb] <- MlirValKind.I32
                let struct (fbS, _) = this.EmitInvokeClosureImpl(indent + 2, thunkB, cb, 1, resK, false)
                argTop <- cb
                w.WriteIndent(indent + 2); w.WriteAscii("scf.yield "); w.WriteSsa(fbS); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent + 1); w.WriteAscii("}\n")
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(rS); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("}\n")
            if hasBit 8 then // Option.orElse ifNone
                w.WriteIndent(indent); w.WriteAscii("case 30008 {\n")
                let optB = this.Coerce(indent + 1, a0S, a0K, MlirValKind.MemRefI8)
                let ifNoneB = this.LoadBytesPortable(indent + 1, envSsa, 8, MlirValKind.MemRefI8)
                let tag8 = this.LoadBytesPortable(indent + 1, optB, 0, MlirValKind.I8)
                let c1 = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : i8\n")
                let isSome = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(isSome); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(c1); w.WriteAscii(" : i8\n")
                let rS = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(rS); w.WriteAscii(" = scf.if "); w.WriteSsa(isSome); w.WriteAscii(" -> (memref<?xi8>) {\n")
                w.WriteIndent(indent + 2); w.WriteAscii("scf.yield "); w.WriteSsa(optB); w.WriteAscii(" : memref<?xi8>\n")
                w.WriteIndent(indent + 1); w.WriteAscii("} else {\n")
                w.WriteIndent(indent + 2); w.WriteAscii("scf.yield "); w.WriteSsa(ifNoneB); w.WriteAscii(" : memref<?xi8>\n")
                w.WriteIndent(indent + 1); w.WriteAscii("}\n")
                let cv = this.Coerce(indent + 1, rS, MlirValKind.MemRefI8, resK)
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(cv); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("}\n")
            if hasBit 9 then // Option.orElseWith thunk
                w.WriteIndent(indent); w.WriteAscii("case 30009 {\n")
                let optB = this.Coerce(indent + 1, a0S, a0K, MlirValKind.MemRefI8)
                let tag8 = this.LoadBytesPortable(indent + 1, optB, 0, MlirValKind.I8)
                let c1 = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : i8\n")
                let isSome = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(isSome); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(c1); w.WriteAscii(" : i8\n")
                let rS = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(rS); w.WriteAscii(" = scf.if "); w.WriteSsa(isSome); w.WriteAscii(" -> (memref<?xi8>) {\n")
                w.WriteIndent(indent + 2); w.WriteAscii("scf.yield "); w.WriteSsa(optB); w.WriteAscii(" : memref<?xi8>\n")
                w.WriteIndent(indent + 1); w.WriteAscii("} else {\n")
                let thunkB = this.LoadBytesPortable(indent + 2, envSsa, 8, MlirValKind.MemRefI8)
                let cb = argTop
                ws.EnsureArgScratch(cb + 2); argTop <- cb + 1
                ws.ArgSsaScratch.[cb] <- this.EmitZeroValue(indent + 2, MlirValKind.I32); ws.ArgKindScratch.[cb] <- MlirValKind.I32
                let struct (fbS, _) = this.EmitInvokeClosureImpl(indent + 2, thunkB, cb, 1, MlirValKind.MemRefI8, false)
                argTop <- cb
                w.WriteIndent(indent + 2); w.WriteAscii("scf.yield "); w.WriteSsa(fbS); w.WriteAscii(" : memref<?xi8>\n")
                w.WriteIndent(indent + 1); w.WriteAscii("}\n")
                let cv = this.Coerce(indent + 1, rS, MlirValKind.MemRefI8, resK)
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(cv); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("}\n")
            if hasBit 10 || hasBit 11 || hasBit 30 || hasBit 31 then
                let emitTagPred (q: int) (matchTag: int) =
                    if hasBit q then
                        w.WriteIndent(indent); w.WriteAscii("case "); w.WriteInt(30000 + q); w.WriteAscii(" {\n")
                        let buf = this.Coerce(indent + 1, a0S, a0K, MlirValKind.MemRefI8)
                        let tag8 = this.LoadBytesPortable(indent + 1, buf, 0, MlirValKind.I8)
                        let cT = this.FreshSsa()
                        w.WriteIndent(indent + 1); w.WriteSsa(cT); w.WriteAscii(" = arith.constant "); w.WriteInt(matchTag); w.WriteAscii(" : i8\n")
                        let b = this.FreshSsa()
                        w.WriteIndent(indent + 1); w.WriteSsa(b); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(cT); w.WriteAscii(" : i8\n")
                        let cv = this.Coerce(indent + 1, b, MlirValKind.I1, resK)
                        w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(cv); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                        w.WriteIndent(indent); w.WriteAscii("}\n")
                emitTagPred 10 1; emitTagPred 11 0; emitTagPred 30 0; emitTagPred 31 1
            if hasBit 16 then // Option.iter fn
                w.WriteIndent(indent); w.WriteAscii("case 30016 {\n")
                let optB = this.Coerce(indent + 1, a0S, a0K, MlirValKind.MemRefI8)
                let tag8 = this.LoadBytesPortable(indent + 1, optB, 0, MlirValKind.I8)
                let c1 = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : i8\n")
                let isSome = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(isSome); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(c1); w.WriteAscii(" : i8\n")
                w.WriteIndent(indent + 1); w.WriteAscii("scf.if "); w.WriteSsa(isSome); w.WriteAscii(" {\n")
                let fnB = this.LoadBytesPortable(indent + 2, envSsa, 8, MlirValKind.MemRefI8)
                let pay = this.LoadBytesPortable(indent + 2, optB, 8, regKind)
                let cb = argTop
                ws.EnsureArgScratch(cb + 2); argTop <- cb + 1
                ws.ArgSsaScratch.[cb] <- pay; ws.ArgKindScratch.[cb] <- regKind
                this.EmitInvokeClosureImpl(indent + 2, fnB, cb, 1, MlirValKind.I32, false) |> ignore
                argTop <- cb
                w.WriteIndent(indent + 1); w.WriteAscii("}\n")
                let z = this.EmitZeroValue(indent + 1, resK)
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(z); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("}\n")
            if hasBit 17 then // Option.fold folder seed
                w.WriteIndent(indent); w.WriteAscii("case 30017 {\n")
                let optB = this.Coerce(indent + 1, a0S, a0K, MlirValKind.MemRefI8)
                let seedV = this.LoadBytesPortable(indent + 1, envSsa, 16, resK)
                let tag8 = this.LoadBytesPortable(indent + 1, optB, 0, MlirValKind.I8)
                let c1 = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : i8\n")
                let isSome = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(isSome); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(c1); w.WriteAscii(" : i8\n")
                let rS = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(rS); w.WriteAscii(" = scf.if "); w.WriteSsa(isSome); w.WriteAscii(" -> ("); writeValKind w resK; w.WriteAscii(") {\n")
                let fnB = this.LoadBytesPortable(indent + 2, envSsa, 8, MlirValKind.MemRefI8)
                let pay = this.LoadBytesPortable(indent + 2, optB, 8, regKind)
                let cb = argTop
                ws.EnsureArgScratch(cb + 3); argTop <- cb + 2
                ws.ArgSsaScratch.[cb] <- seedV; ws.ArgKindScratch.[cb] <- resK
                ws.ArgSsaScratch.[cb + 1] <- pay; ws.ArgKindScratch.[cb + 1] <- regKind
                let struct (fv, _) = this.EmitInvokeClosureImpl(indent + 2, fnB, cb, 2, resK, false)
                argTop <- cb
                w.WriteIndent(indent + 2); w.WriteAscii("scf.yield "); w.WriteSsa(fv); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent + 1); w.WriteAscii("} else {\n")
                w.WriteIndent(indent + 2); w.WriteAscii("scf.yield "); w.WriteSsa(seedV); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent + 1); w.WriteAscii("}\n")
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(rS); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("}\n")
            if hasBit 18 then // Option.foldBack folder opt
                w.WriteIndent(indent); w.WriteAscii("case 30018 {\n")
                let stateV = this.Coerce(indent + 1, a0S, a0K, resK)
                let optB = this.LoadBytesPortable(indent + 1, envSsa, 16, MlirValKind.MemRefI8)
                let tag8 = this.LoadBytesPortable(indent + 1, optB, 0, MlirValKind.I8)
                let c1 = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : i8\n")
                let isSome = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(isSome); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(c1); w.WriteAscii(" : i8\n")
                let rS = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(rS); w.WriteAscii(" = scf.if "); w.WriteSsa(isSome); w.WriteAscii(" -> ("); writeValKind w resK; w.WriteAscii(") {\n")
                let fnB = this.LoadBytesPortable(indent + 2, envSsa, 8, MlirValKind.MemRefI8)
                let pay = this.LoadBytesPortable(indent + 2, optB, 8, regKind)
                let cb = argTop
                ws.EnsureArgScratch(cb + 3); argTop <- cb + 2
                ws.ArgSsaScratch.[cb] <- pay; ws.ArgKindScratch.[cb] <- regKind
                ws.ArgSsaScratch.[cb + 1] <- stateV; ws.ArgKindScratch.[cb + 1] <- resK
                let struct (fv, _) = this.EmitInvokeClosureImpl(indent + 2, fnB, cb, 2, resK, false)
                argTop <- cb
                w.WriteIndent(indent + 2); w.WriteAscii("scf.yield "); w.WriteSsa(fv); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent + 1); w.WriteAscii("} else {\n")
                w.WriteIndent(indent + 2); w.WriteAscii("scf.yield "); w.WriteSsa(stateV); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent + 1); w.WriteAscii("}\n")
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(rS); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("}\n")
            if hasBit 32 then // Result.defaultValue defVal
                w.WriteIndent(indent); w.WriteAscii("case 30032 {\n")
                let resB = this.Coerce(indent + 1, a0S, a0K, MlirValKind.MemRefI8)
                let tag8 = this.LoadBytesPortable(indent + 1, resB, 0, MlirValKind.I8)
                let c0 = this.EmitZeroValue(indent + 1, MlirValKind.I8)
                let isOk = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(isOk); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : i8\n")
                let rS = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(rS); w.WriteAscii(" = scf.if "); w.WriteSsa(isOk); w.WriteAscii(" -> ("); writeValKind w resK; w.WriteAscii(") {\n")
                let pay = this.LoadBytesPortable(indent + 2, resB, 8, resK)
                w.WriteIndent(indent + 2); w.WriteAscii("scf.yield "); w.WriteSsa(pay); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent + 1); w.WriteAscii("} else {\n")
                let dv = this.LoadBytesPortable(indent + 2, envSsa, 8, resK)
                w.WriteIndent(indent + 2); w.WriteAscii("scf.yield "); w.WriteSsa(dv); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent + 1); w.WriteAscii("}\n")
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(rS); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("}\n")
            if hasBit 33 then // Result.defaultWith handler
                w.WriteIndent(indent); w.WriteAscii("case 30033 {\n")
                let resB = this.Coerce(indent + 1, a0S, a0K, MlirValKind.MemRefI8)
                let tag8 = this.LoadBytesPortable(indent + 1, resB, 0, MlirValKind.I8)
                let c0 = this.EmitZeroValue(indent + 1, MlirValKind.I8)
                let isOk = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(isOk); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : i8\n")
                let rS = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(rS); w.WriteAscii(" = scf.if "); w.WriteSsa(isOk); w.WriteAscii(" -> ("); writeValKind w resK; w.WriteAscii(") {\n")
                let pay = this.LoadBytesPortable(indent + 2, resB, 8, resK)
                w.WriteIndent(indent + 2); w.WriteAscii("scf.yield "); w.WriteSsa(pay); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent + 1); w.WriteAscii("} else {\n")
                let fnB = this.LoadBytesPortable(indent + 2, envSsa, 8, MlirValKind.MemRefI8)
                let errPay = this.LoadBytesPortable(indent + 2, resB, 8, regKind)
                let cb = argTop
                ws.EnsureArgScratch(cb + 2); argTop <- cb + 1
                ws.ArgSsaScratch.[cb] <- errPay; ws.ArgKindScratch.[cb] <- regKind
                let struct (fbS, _) = this.EmitInvokeClosureImpl(indent + 2, fnB, cb, 1, resK, false)
                argTop <- cb
                w.WriteIndent(indent + 2); w.WriteAscii("scf.yield "); w.WriteSsa(fbS); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent + 1); w.WriteAscii("}\n")
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(rS); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("}\n")
            if hasBit 34 || hasBit 35 || hasBit 36 then
                let emitResMap (q: int) =
                    if hasBit q then
                        w.WriteIndent(indent); w.WriteAscii("case "); w.WriteInt(30000 + q); w.WriteAscii(" {\n")
                        let resB = this.Coerce(indent + 1, a0S, a0K, MlirValKind.MemRefI8)
                        let tag8 = this.LoadBytesPortable(indent + 1, resB, 0, MlirValKind.I8)
                        let c0 = this.EmitZeroValue(indent + 1, MlirValKind.I8)
                        let isOk = this.FreshSsa()
                        w.WriteIndent(indent + 1); w.WriteSsa(isOk); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : i8\n")
                        let rS = this.FreshSsa()
                        w.WriteIndent(indent + 1); w.WriteSsa(rS); w.WriteAscii(" = scf.if "); w.WriteSsa(isOk); w.WriteAscii(" -> (memref<?xi8>) {\n")
                        if q = 35 then
                            w.WriteIndent(indent + 2); w.WriteAscii("scf.yield "); w.WriteSsa(resB); w.WriteAscii(" : memref<?xi8>\n")
                            w.WriteIndent(indent + 1); w.WriteAscii("} else {\n")
                            let fnB = this.LoadBytesPortable(indent + 2, envSsa, 8, MlirValKind.MemRefI8)
                            let pay = this.LoadBytesPortable(indent + 2, resB, 8, regKind)
                            let cb = argTop
                            ws.EnsureArgScratch(cb + 2); argTop <- cb + 1
                            ws.ArgSsaScratch.[cb] <- pay; ws.ArgKindScratch.[cb] <- regKind
                            let struct (mv, _) = this.EmitInvokeClosureImpl(indent + 2, fnB, cb, 1, regKind, false)
                            argTop <- cb
                            let eb = this.EmitResultAlloc(indent + 2, true, mv, regKind)
                            w.WriteIndent(indent + 2); w.WriteAscii("scf.yield "); w.WriteSsa(eb); w.WriteAscii(" : memref<?xi8>\n")
                            w.WriteIndent(indent + 1); w.WriteAscii("}\n")
                        else
                            let fnB = this.LoadBytesPortable(indent + 2, envSsa, 8, MlirValKind.MemRefI8)
                            let pay = this.LoadBytesPortable(indent + 2, resB, 8, regKind)
                            let cb = argTop
                            ws.EnsureArgScratch(cb + 2); argTop <- cb + 1
                            ws.ArgSsaScratch.[cb] <- pay; ws.ArgKindScratch.[cb] <- regKind
                            let retK2 = if q = 36 then MlirValKind.MemRefI8 else regKind
                            let struct (mv, _) = this.EmitInvokeClosureImpl(indent + 2, fnB, cb, 1, retK2, false)
                            argTop <- cb
                            let ob = if q = 36 then mv else this.EmitResultAlloc(indent + 2, false, mv, regKind)
                            w.WriteIndent(indent + 2); w.WriteAscii("scf.yield "); w.WriteSsa(ob); w.WriteAscii(" : memref<?xi8>\n")
                            w.WriteIndent(indent + 1); w.WriteAscii("} else {\n")
                            w.WriteIndent(indent + 2); w.WriteAscii("scf.yield "); w.WriteSsa(resB); w.WriteAscii(" : memref<?xi8>\n")
                            w.WriteIndent(indent + 1); w.WriteAscii("}\n")
                        let cv = this.Coerce(indent + 1, rS, MlirValKind.MemRefI8, resK)
                        w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(cv); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                        w.WriteIndent(indent); w.WriteAscii("}\n")
                emitResMap 34; emitResMap 35; emitResMap 36
            if hasBit 37 then // Result.iter fn
                w.WriteIndent(indent); w.WriteAscii("case 30037 {\n")
                let resB = this.Coerce(indent + 1, a0S, a0K, MlirValKind.MemRefI8)
                let tag8 = this.LoadBytesPortable(indent + 1, resB, 0, MlirValKind.I8)
                let c0 = this.EmitZeroValue(indent + 1, MlirValKind.I8)
                let isOk = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(isOk); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : i8\n")
                w.WriteIndent(indent + 1); w.WriteAscii("scf.if "); w.WriteSsa(isOk); w.WriteAscii(" {\n")
                let fnB = this.LoadBytesPortable(indent + 2, envSsa, 8, MlirValKind.MemRefI8)
                let pay = this.LoadBytesPortable(indent + 2, resB, 8, regKind)
                let cb = argTop
                ws.EnsureArgScratch(cb + 2); argTop <- cb + 1
                ws.ArgSsaScratch.[cb] <- pay; ws.ArgKindScratch.[cb] <- regKind
                this.EmitInvokeClosureImpl(indent + 2, fnB, cb, 1, MlirValKind.I32, false) |> ignore
                argTop <- cb
                w.WriteIndent(indent + 1); w.WriteAscii("}\n")
                let z = this.EmitZeroValue(indent + 1, resK)
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(z); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("}\n")
        // 5. Partially-applied & first-class Seq.* intrinsic closures (`case 30060..30071`)
        if allowIntrinsics && argCnt = 1 && usedSeqPartials <> 0u then
            let a0S = ws.ArgSsaScratch.[argBase]
            let a0K = ws.ArgKindScratch.[argBase]
            let hasSeqBit (q: int) = (usedSeqPartials &&& (1u <<< (q - 60))) <> 0u
            for q = 60 to 64 do // Seq.map / filter / take / append / collect (1-arg partial -> cold descriptor!)
                if hasSeqBit q then
                    w.WriteIndent(indent); w.WriteAscii("case "); w.WriteInt(30000 + q); w.WriteAscii(" {\n")
                    let tagS = this.FreshSsa()
                    w.WriteIndent(indent + 1); w.WriteSsa(tagS); w.WriteAscii(" = arith.constant "); w.WriteInt(1001 + (q - 60)); w.WriteAscii(" : i64\n")
                    let p0Bits = this.LoadBytesPortable(indent + 1, envSsa, 8, MlirValKind.I64)
                    let p1Bits = this.EmitToBits64(indent + 1, a0S, a0K)
                    let dS = this.FreshSsa()
                    w.WriteIndent(indent + 1); w.WriteSsa(dS); w.WriteAscii(" = func.call @__seq_make2(")
                    w.WriteSsa(tagS); w.WriteAscii(", "); w.WriteSsa(p0Bits); w.WriteAscii(", "); w.WriteSsa(p1Bits)
                    w.WriteAscii(") : (i64, i64, i64) -> memref<?xi8>\n")
                    let cv = this.Coerce(indent + 1, dS, MlirValKind.MemRefI8, resK)
                    w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(cv); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                    w.WriteIndent(indent); w.WriteAscii("}\n")
            if hasSeqBit 65 then
                // Stage 1: `afterFolder state` -> allocates Stage 2 partial (`30071`)!
                w.WriteIndent(indent); w.WriteAscii("case 30065 {\n")
                let env2 = this.AllocHeapBytes(indent + 1, 32)
                let t2 = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(t2); w.WriteAscii(" = arith.constant 30071 : i64\n")
                this.StoreBytesPortable(indent + 1, env2, 0, t2, MlirValKind.I64)
                let fnB = this.LoadBytesPortable(indent + 1, envSsa, 8, MlirValKind.I64)
                let stB = this.EmitToBits64(indent + 1, a0S, a0K)
                this.StoreBytesPortable(indent + 1, env2, 8, fnB, MlirValKind.I64)
                this.StoreBytesPortable(indent + 1, env2, 16, stB, MlirValKind.I64)
                let cv = this.Coerce(indent + 1, env2, MlirValKind.MemRefI8, resK)
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(cv); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("}\n")
                // Stage 2: `afterState src` -> runs `@__seq_fold`!
                w.WriteIndent(indent); w.WriteAscii("case 30071 {\n")
                let fnBits = this.LoadBytesPortable(indent + 1, envSsa, 8, MlirValKind.I64)
                let fnBuf = this.EmitFromBits64(indent + 1, fnBits, MlirValKind.MemRefI8)
                let stBits = this.LoadBytesPortable(indent + 1, envSsa, 16, MlirValKind.I64)
                let srcB = this.Coerce(indent + 1, a0S, a0K, MlirValKind.MemRefI8)
                let rBits = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(rBits); w.WriteAscii(" = func.call @__seq_fold(")
                w.WriteSsa(fnBuf); w.WriteAscii(", "); w.WriteSsa(stBits); w.WriteAscii(", "); w.WriteSsa(srcB)
                w.WriteAscii(") : (memref<?xi8>, i64, memref<?xi8>) -> i64\n")
                let rv = this.EmitFromBits64(indent + 1, rBits, resK)
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(rv); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("}\n")
            if hasSeqBit 66 then // Seq.iter fn
                w.WriteIndent(indent); w.WriteAscii("case 30066 {\n")
                let fnBits = this.LoadBytesPortable(indent + 1, envSsa, 8, MlirValKind.I64)
                let fnBuf = this.EmitFromBits64(indent + 1, fnBits, MlirValKind.MemRefI8)
                let srcB = this.Coerce(indent + 1, a0S, a0K, MlirValKind.MemRefI8)
                let rc = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(rc); w.WriteAscii(" = func.call @__seq_iter(")
                w.WriteSsa(fnBuf); w.WriteAscii(", "); w.WriteSsa(srcB); w.WriteAscii(") : (memref<?xi8>, memref<?xi8>) -> i32\n")
                let cv = this.Coerce(indent + 1, rc, MlirValKind.I32, resK)
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(cv); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("}\n")
            if hasSeqBit 67 || hasSeqBit 68 then
                let emitSeqPred (q: int) (fnName: string) =
                    if hasSeqBit q then
                        w.WriteIndent(indent); w.WriteAscii("case "); w.WriteInt(30000 + q); w.WriteAscii(" {\n")
                        let fnBits = this.LoadBytesPortable(indent + 1, envSsa, 8, MlirValKind.I64)
                        let fnBuf = this.EmitFromBits64(indent + 1, fnBits, MlirValKind.MemRefI8)
                        let srcB = this.Coerce(indent + 1, a0S, a0K, MlirValKind.MemRefI8)
                        let rc = this.FreshSsa()
                        w.WriteIndent(indent + 1); w.WriteSsa(rc); w.WriteAscii(" = func.call "); w.WriteAscii(fnName); w.WriteByte('('B)
                        w.WriteSsa(fnBuf); w.WriteAscii(", "); w.WriteSsa(srcB); w.WriteAscii(") : (memref<?xi8>, memref<?xi8>) -> i1\n")
                        let cv = this.Coerce(indent + 1, rc, MlirValKind.I1, resK)
                        w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(cv); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                        w.WriteIndent(indent); w.WriteAscii("}\n")
                emitSeqPred 67 "@__seq_exists"; emitSeqPred 68 "@__seq_forall"
            if hasSeqBit 69 then // Seq.tryHead
                w.WriteIndent(indent); w.WriteAscii("case 30069 {\n")
                let srcB = this.Coerce(indent + 1, a0S, a0K, MlirValKind.MemRefI8)
                let optS = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(optS); w.WriteAscii(" = func.call @__seq_try_head(")
                w.WriteSsa(srcB); w.WriteAscii(") : (memref<?xi8>) -> memref<?xi8>\n")
                let cv = this.Coerce(indent + 1, optS, MlirValKind.MemRefI8, resK)
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(cv); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("}\n")
            if hasSeqBit 70 then // Seq.tryPick chooser
                w.WriteIndent(indent); w.WriteAscii("case 30070 {\n")
                let fnBits = this.LoadBytesPortable(indent + 1, envSsa, 8, MlirValKind.I64)
                let fnBuf = this.EmitFromBits64(indent + 1, fnBits, MlirValKind.MemRefI8)
                let srcB = this.Coerce(indent + 1, a0S, a0K, MlirValKind.MemRefI8)
                let optS = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(optS); w.WriteAscii(" = func.call @__seq_try_pick(")
                w.WriteSsa(fnBuf); w.WriteAscii(", "); w.WriteSsa(srcB); w.WriteAscii(") : (memref<?xi8>, memref<?xi8>) -> memref<?xi8>\n")
                let cv = this.Coerce(indent + 1, optS, MlirValKind.MemRefI8, resK)
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(cv); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("}\n")
        w.WriteIndent(indent); w.WriteAscii("default {\n")
        let z = this.EmitZeroValue(indent + 1, resK)
        w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(z); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
        w.WriteIndent(indent); w.WriteAscii("}\n")
        struct (resS, resK)

    /// Invoke a callback passed to a higher-order intrinsic (`Option.map`, `Result.bind`, etc.) — direct call if known top/local fn, else closure dispatch!
    member private this.EmitInvokeCallback(f: int, indent: int, fnArgLocal: int, fnSsa: int, fnK: byte, callArgBase: int, argCnt: int, resK: byte) : struct (int * byte) =
        let a = arenas.[f]
        let baseId = rev.FileNodeBases.[f]
        let mutable cur = fnArgLocal
        while cur >= 0 && cur < a.NodeCount && byte (a.Nodes.[cur].Header &&& 0xFF) = NodeKind.ExprParen && a.Nodes.[cur].Left >= 0 do
            cur <- a.Nodes.[cur].Left
        let targetG = if cur >= 0 && cur < a.NodeCount then rev.RefTarget.[baseId + cur] else -1
        if targetG >= 0 && targetG < sn && ws.FnIsTop.[targetG] = 1uy && ws.FnParamCount.[targetG] = argCnt then
            let pStart = ws.FnParamStart.[targetG]
            let rk = ws.FnRetKind.[targetG]
            let coerced = Array.zeroCreate<int> (max 1 argCnt)
            for j = 0 to argCnt - 1 do
                coerced.[j] <- this.Coerce(indent, ws.ArgSsaScratch.[callArgBase + j], ws.ArgKindScratch.[callArgBase + j], ws.FnParamKinds.[pStart + j])
            let callS = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(callS); w.WriteAscii(" = func.call ")
            this.WriteBindingSymbol(targetG)
            w.WriteByte('('B)
            for j = 0 to argCnt - 1 do
                if j > 0 then w.WriteAscii(", ")
                w.WriteSsa(coerced.[j])
            w.WriteAscii(") : (")
            for j = 0 to argCnt - 1 do
                if j > 0 then w.WriteAscii(", ")
                writeValKind w ws.FnParamKinds.[pStart + j]
            w.WriteAscii(") -> "); writeValKind w rk; w.WriteByte('\n'B)
            let cv = this.Coerce(indent, callS, rk, resK)
            struct (cv, resK)
        elif targetG >= 0 && targetG < sn && ws.FnIsTop.[targetG] = 3uy && ws.FnParamCount.[targetG] = argCnt then
            let capStart = ws.LocalFnCapStart.[targetG]
            let capCnt = ws.LocalFnCapCount.[targetG]
            let pStart = ws.FnParamStart.[targetG]
            let rk = ws.FnRetKind.[targetG]
            let capSsas = Array.zeroCreate<int> (max 1 capCnt)
            for ci = 0 to capCnt - 1 do
                let capDef = ws.LiftedCapDefs.[capStart + ci]
                let capK = ws.LiftedCapKinds.[capStart + ci]
                capSsas.[ci] <-
                    if ws.DefSsa.[capDef] >= 0 then
                        let struct (ds, dk) = this.ReadDefSsa(indent, capDef)
                        this.Coerce(indent, ds, dk, capK)
                    else this.EmitZeroValue(indent, capK)
            let coerced = Array.zeroCreate<int> (max 1 argCnt)
            for j = 0 to argCnt - 1 do
                coerced.[j] <- this.Coerce(indent, ws.ArgSsaScratch.[callArgBase + j], ws.ArgKindScratch.[callArgBase + j], ws.FnParamKinds.[pStart + j])
            let callS = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(callS); w.WriteAscii(" = func.call @__local_"); w.WriteInt(targetG)
            w.WriteByte('('B)
            let mutable emitted = 0
            for ci = 0 to capCnt - 1 do
                if emitted > 0 then w.WriteAscii(", ")
                w.WriteSsa(capSsas.[ci]); emitted <- emitted + 1
            for j = 0 to argCnt - 1 do
                if emitted > 0 then w.WriteAscii(", ")
                w.WriteSsa(coerced.[j]); emitted <- emitted + 1
            w.WriteAscii(") : (")
            emitted <- 0
            for ci = 0 to capCnt - 1 do
                if emitted > 0 then w.WriteAscii(", ")
                writeValKind w ws.LiftedCapKinds.[capStart + ci]; emitted <- emitted + 1
            for j = 0 to argCnt - 1 do
                if emitted > 0 then w.WriteAscii(", ")
                writeValKind w ws.FnParamKinds.[pStart + j]; emitted <- emitted + 1
            w.WriteAscii(") -> "); writeValKind w rk; w.WriteByte('\n'B)
            let cv = this.Coerce(indent, callS, rk, resK)
            struct (cv, resK)
        else
            let envSsa = this.Coerce(indent, fnSsa, fnK, MlirValKind.MemRefI8)
            this.EmitInvokeClosure(indent, envSsa, callArgBase, argCnt, resK)

    /// Resolve a Ranvier reactive callback argument (`FnPtr.ofFunction fn`, bare top-level `fn`, or lambda/closure `fun () -> ...`)
    /// into a uniform `i64` callback token for `@__sig_call_fn` / `@__sig_call_fn1`:
    /// - `>= 10000`: zero-alloc top-level function dispatch (`10000 + fi`)
    /// - `< 0`: negative boxed closure handle (`-@__phg_box_ref(env)`) for inline lambdas/captures
    member private this.ResolveReactiveFnId(f: int, baseId: int, indent: int, argBase: int) : int =
        let a = arenas.[f]
        let argLoc = ws.ArgLocalScratch.[argBase]
        let argSsa = ws.ArgSsaScratch.[argBase]
        let argK = ws.ArgKindScratch.[argBase]
        let mutable resolvedTop = -1
        if argLoc >= 0 && argLoc < a.NodeCount then
            let mutable cur = argLoc
            while cur >= 0 && cur < a.NodeCount && byte (a.Nodes.[cur].Header &&& 0xFF) = NodeKind.ExprParen && a.Nodes.[cur].Left >= 0 do
                cur <- a.Nodes.[cur].Left
            let fnTgt = if cur >= 0 && cur < a.NodeCount then rev.RefTarget.[baseId + cur] else -1
            if fnTgt >= 0 && fnTgt < sn && ws.FnIsTop.[fnTgt] = 1uy then
                let mutable fi = 0
                while fi < topFuncCount && resolvedTop < 0 do
                    if ws.TopFuncs.[fi] = fnTgt then resolvedTop <- fi
                    fi <- fi + 1
        if resolvedTop >= 0 then
            let fid = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(fid); w.WriteAscii(" = arith.constant "); w.WriteInt(10000 + resolvedTop); w.WriteAscii(" : i64\n")
            fid
        elif argK = MlirValKind.MemRefI8 then
            usesRefBoxing <- true
            usesSignalClosures <- true
            let h = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(h); w.WriteAscii(" = func.call @__phg_box_ref("); w.WriteSsa(argSsa); w.WriteAscii(") : (memref<?xi8>) -> i64\n")
            let z64 = this.EmitZeroValue(indent, MlirValKind.I64)
            let negH = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(negH); w.WriteAscii(" = arith.subi "); w.WriteSsa(z64); w.WriteAscii(", "); w.WriteSsa(h); w.WriteAscii(" : i64\n")
            negH
        else
            this.Coerce(indent, argSsa, argK, MlirValKind.I64)

    /// Resolve an `Atomic.<Order>.<op>` target (`&mutVar`, `&globalMut`, or `&arr.[i]`) into a portable MLIR memref slot:
    /// returns `(slotSsa, idxSsa, elemMlirKind, slotRank)` where `slotRank`: `0uy` = 0-D `memref<T>`, `1uy` = `memref<1xT>`, `2uy` = `memref<?xT>`.
    member private this.ResolveAtomicSlot(f: int, baseId: int, indent: int, argLoc: int, depth: int) : struct (int * int * byte * byte) =
        let a = arenas.[f]
        let mutable cur = argLoc
        while cur >= 0 && cur < a.NodeCount &&
              (let ck = byte (a.Nodes.[cur].Header &&& 0xFF)
               ck = NodeKind.ExprAddressOf || ck = NodeKind.ExprParen || ck = NodeKind.ExprTyped) &&
              a.Nodes.[cur].Left >= 0 do
            cur <- a.Nodes.[cur].Left
        if cur >= 0 && cur < a.NodeCount then
            let n = a.Nodes.[cur]
            let ck = byte (n.Header &&& 0xFF)
            if ck = NodeKind.ExprIndexGet && n.Left >= 0 && n.Right >= 0 then
                let struct (arrS, arrK) = this.EmitExpr(baseId + n.Left, indent, depth + 1)
                let struct (iS, iK) = this.EmitExpr(baseId + n.Right, indent, depth + 1)
                let idxS = this.CoerceSigned(indent, iS, iK, MlirValKind.Index, isUnsignedNode ts rev (baseId + n.Right))
                struct (arrS, idxS, elemKindOfMemRef arrK, 2uy)
            else
                let defG = rev.RefTarget.[baseId + cur]
                if defG >= 0 && defG < sn && ws.DefIsSlot.[defG] = 1uy then
                    // Local mutable `alloca` is a 0-D `memref<T>` (accessed via `[]`)!
                    struct (ws.DefSsa.[defG], -1, ws.DefKind.[defG], 0uy)
                elif defG >= 0 && defG < sn && ws.DefIsSlot.[defG] = 2uy then
                    let c0 = this.EmitZeroValue(indent, MlirValKind.Index)
                    let gk = ws.DefKind.[defG]
                    let gRef = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(gRef); w.WriteAscii(" = memref.get_global @gmut_"); w.WriteInt(ws.DefSsa.[defG])
                    w.WriteAscii(" : memref<1x"); writeValKind w gk; w.WriteAscii(">\n")
                    struct (gRef, c0, gk, 1uy)
                else
                    let sk = classifyNodeMlirKind rev ts regBits (baseId + cur)
                    let elemK = if isIntKind sk then sk else MlirValKind.I64
                    let slot = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(slot); w.WriteAscii(" = memref.alloca() : memref<"); writeValKind w elemK; w.WriteAscii(">\n")
                    let z = this.EmitZeroValue(indent, elemK)
                    w.WriteIndent(indent); w.WriteAscii("memref.store "); w.WriteSsa(z); w.WriteAscii(", "); w.WriteSsa(slot); w.WriteAscii("[] : memref<"); writeValKind w elemK; w.WriteAscii(">\n")
                    struct (slot, -1, elemK, 0uy)
        else
            let slot = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(slot); w.WriteAscii(" = memref.alloca() : memref<i64>\n")
            struct (slot, -1, MlirValKind.I64, 0uy)

    /// Unified call dispatcher shared by `ExprApp` and `ExprInfix` (`|>` / `<|`) pipes!
    member private this.EmitDispatchedApp(f: int, g: int, nodeMlirK: byte, curLocal: int, argBase: int, cnt: int, indent: int, depth: int) : struct (int * byte) =
        let a = arenas.[f]
        let baseId = rev.FileNodeBases.[f]
        if curLocal < 0 || curLocal >= a.NodeCount then
            let s = this.EmitZeroValue(indent, nodeMlirK)
            struct (s, nodeMlirK)
        else
            let headG = baseId + curLocal
            let headTag = rev.IntrinsicTag.[headG]
            let headMod = PhgIntrinsicTag.moduleOf headTag
            let headOp = PhgIntrinsicTag.opOf headTag
            let stdoutKind = this.ClassifyStdoutCallee(&arenas.[f], curLocal)
            let qualCall = this.ClassifyQualifiedCallDeep(f, curLocal)
            let targetG = rev.RefTarget.[headG]
            let isTopFnTarget = targetG >= 0 && targetG < sn && ws.FnIsTop.[targetG] = 1uy && ws.FnParamCount.[targetG] = cnt

            if stdoutKind > 0 && cnt = 1 then
                let isErr = stdoutKind >= 3
                let addNl = (stdoutKind = 2 || stdoutKind = 4)
                if isErr then usesStderr <- true else usesStdout <- true
                this.EmitWriteStream(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], addNl, isErr)
            elif headMod = PhgIntrinsicModule.Convert && cnt = 1 && (headOp = PhgIntrinsicOp.CastInt || headOp = PhgIntrinsicOp.CastFloat) then
                let argLoc = ws.ArgLocalScratch.[argBase]
                let srcUns = argLoc >= 0 && argLoc < a.NodeCount && isUnsignedNode ts rev (baseId + argLoc)
                let c = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], nodeMlirK, srcUns)
                struct (c, nodeMlirK)
            elif (headMod = PhgIntrinsicModule.Operators && headOp = PhgIntrinsicOp.LogNot && cnt = 1) ||
                 (byte (a.Nodes.[curLocal].Header &&& 0xFF) = NodeKind.ExprIdent && a.Nodes.[curLocal].Token >= 0 && spanEq (a.TokenSpan(a.Nodes.[curLocal].Token)) "not" && cnt = 1) then
                let b1 = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.I1)
                let cTrue = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(cTrue); w.WriteAscii(" = arith.constant true\n")
                let dst = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(dst); w.WriteAscii(" = arith.xori "); w.WriteSsa(b1); w.WriteAscii(", "); w.WriteSsa(cTrue); w.WriteAscii(" : i1\n")
                struct (dst, MlirValKind.I1)
            elif byte (a.Nodes.[curLocal].Header &&& 0xFF) = NodeKind.ExprIdent && a.Nodes.[curLocal].Token >= 0 && cnt = 1 &&
                 spanEq (a.TokenSpan(a.Nodes.[curLocal].Token)) "ignore" then
                let u = this.EmitZeroValue(indent, MlirValKind.I32)
                struct (u, MlirValKind.I32)
            elif byte (a.Nodes.[curLocal].Header &&& 0xFF) = NodeKind.ExprIdent && a.Nodes.[curLocal].Token >= 0 && cnt = 1 &&
                 spanEq (a.TokenSpan(a.Nodes.[curLocal].Token)) "id" then
                struct (ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase])
            elif byte (a.Nodes.[curLocal].Header &&& 0xFF) = NodeKind.ExprIdent && a.Nodes.[curLocal].Token >= 0 && cnt = 1 &&
                 (spanEq (a.TokenSpan(a.Nodes.[curLocal].Token)) "fst" || spanEq (a.TokenSpan(a.Nodes.[curLocal].Token)) "snd") then
                let isSnd = spanEq (a.TokenSpan(a.Nodes.[curLocal].Token)) "snd"
                let tupBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let v = this.LoadBytesPortable(indent, tupBuf, (if isSnd then 8 else 0), nodeMlirK)
                struct (v, nodeMlirK)
            elif byte (a.Nodes.[curLocal].Header &&& 0xFF) = NodeKind.ExprIdent && a.Nodes.[curLocal].Token >= 0 && cnt = 2 &&
                 (spanEq (a.TokenSpan(a.Nodes.[curLocal].Token)) "max" || spanEq (a.TokenSpan(a.Nodes.[curLocal].Token)) "min") then
                let isMax = spanEq (a.TokenSpan(a.Nodes.[curLocal].Token)) "max"
                let lK = ws.ArgKindScratch.[argBase]
                let rK = ws.ArgKindScratch.[argBase + 1]
                let lUns = isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase])
                let rUns = isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase + 1])
                let mutable opK =
                    if isFloatKind lK || isFloatKind rK then MlirValKind.F64
                    elif isIntKind lK && isIntKind rK then (if intBitsOf lK >= intBitsOf rK then lK else rK)
                    elif isIntKind lK then lK
                    else regKind
                if isIntKind opK && lUns <> rUns && intBitsOf opK < 64 then
                    opK <-
                        match opK with
                        | MlirValKind.I1 | MlirValKind.I8 -> MlirValKind.I16
                        | MlirValKind.I16 -> MlirValKind.I32
                        | _ -> MlirValKind.I64
                let lc = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase], lK, opK, lUns)
                let rc = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + 1], rK, opK, rUns)
                let dst = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(dst)
                if isFloatKind opK then
                    w.WriteAscii(if isMax then " = arith.maximumf " else " = arith.minimumf ")
                elif lUns && rUns then
                    w.WriteAscii(if isMax then " = arith.maxui " else " = arith.minui ")
                else
                    w.WriteAscii(if isMax then " = arith.maxsi " else " = arith.minsi ")
                w.WriteSsa(lc); w.WriteAscii(", "); w.WriteSsa(rc); w.WriteAscii(" : "); writeValKind w opK; w.WriteByte('\n'B)
                struct (dst, opK)
            elif byte (a.Nodes.[curLocal].Header &&& 0xFF) = NodeKind.ExprIdent && a.Nodes.[curLocal].Token >= 0 && cnt = 1 &&
                 spanEq (a.TokenSpan(a.Nodes.[curLocal].Token)) "abs" then
                let xK = ws.ArgKindScratch.[argBase]
                let xUns = isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase])
                if isIntKind xK && xUns then
                    struct (ws.ArgSsaScratch.[argBase], xK)
                else
                    let opK =
                        if isFloatKind xK then xK
                        elif isIntKind xK && isIntKind nodeMlirK && intBitsOf nodeMlirK > intBitsOf xK then nodeMlirK
                        elif isIntKind xK then xK
                        else regKind
                    let xc = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase], xK, opK, xUns)
                    let z = this.EmitZeroValue(indent, opK)
                    let isNeg = this.FreshSsa()
                    let negX = this.FreshSsa()
                    let dst = this.FreshSsa()
                    if isFloatKind opK then
                        w.WriteIndent(indent); w.WriteSsa(isNeg); w.WriteAscii(" = arith.cmpf olt, "); w.WriteSsa(xc); w.WriteAscii(", "); w.WriteSsa(z); w.WriteAscii(" : "); writeValKind w opK; w.WriteByte('\n'B)
                        w.WriteIndent(indent); w.WriteSsa(negX); w.WriteAscii(" = arith.negf "); w.WriteSsa(xc); w.WriteAscii(" : "); writeValKind w opK; w.WriteByte('\n'B)
                    else
                        w.WriteIndent(indent); w.WriteSsa(isNeg); w.WriteAscii(" = arith.cmpi slt, "); w.WriteSsa(xc); w.WriteAscii(", "); w.WriteSsa(z); w.WriteAscii(" : "); writeValKind w opK; w.WriteByte('\n'B)
                        w.WriteIndent(indent); w.WriteSsa(negX); w.WriteAscii(" = arith.subi "); w.WriteSsa(z); w.WriteAscii(", "); w.WriteSsa(xc); w.WriteAscii(" : "); writeValKind w opK; w.WriteByte('\n'B)
                    w.WriteIndent(indent); w.WriteSsa(dst); w.WriteAscii(" = arith.select "); w.WriteSsa(isNeg); w.WriteAscii(", "); w.WriteSsa(negX); w.WriteAscii(", "); w.WriteSsa(xc); w.WriteAscii(" : "); writeValKind w opK; w.WriteByte('\n'B)
                    struct (dst, opK)
            elif byte (a.Nodes.[curLocal].Header &&& 0xFF) = NodeKind.ExprIdent && a.Nodes.[curLocal].Token >= 0 && cnt = 1 &&
                 spanEq (a.TokenSpan(a.Nodes.[curLocal].Token)) "sign" then
                let xK = ws.ArgKindScratch.[argBase]
                let xUns = isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase])
                let opK = if isFloatKind xK then xK elif isIntKind xK then xK else regKind
                let xc = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase], xK, opK, xUns)
                let z = this.EmitZeroValue(indent, opK)
                let isPos = this.FreshSsa()
                let isNeg = this.FreshSsa()
                if isFloatKind opK then
                    w.WriteIndent(indent); w.WriteSsa(isPos); w.WriteAscii(" = arith.cmpf ogt, "); w.WriteSsa(xc); w.WriteAscii(", "); w.WriteSsa(z); w.WriteAscii(" : "); writeValKind w opK; w.WriteByte('\n'B)
                    w.WriteIndent(indent); w.WriteSsa(isNeg); w.WriteAscii(" = arith.cmpf olt, "); w.WriteSsa(xc); w.WriteAscii(", "); w.WriteSsa(z); w.WriteAscii(" : "); writeValKind w opK; w.WriteByte('\n'B)
                elif xUns then
                    w.WriteIndent(indent); w.WriteSsa(isPos); w.WriteAscii(" = arith.cmpi ugt, "); w.WriteSsa(xc); w.WriteAscii(", "); w.WriteSsa(z); w.WriteAscii(" : "); writeValKind w opK; w.WriteByte('\n'B)
                    w.WriteIndent(indent); w.WriteSsa(isNeg); w.WriteAscii(" = arith.constant false\n")
                else
                    w.WriteIndent(indent); w.WriteSsa(isPos); w.WriteAscii(" = arith.cmpi sgt, "); w.WriteSsa(xc); w.WriteAscii(", "); w.WriteSsa(z); w.WriteAscii(" : "); writeValKind w opK; w.WriteByte('\n'B)
                    w.WriteIndent(indent); w.WriteSsa(isNeg); w.WriteAscii(" = arith.cmpi slt, "); w.WriteSsa(xc); w.WriteAscii(", "); w.WriteSsa(z); w.WriteAscii(" : "); writeValKind w opK; w.WriteByte('\n'B)
                let c0 = this.EmitZeroValue(indent, regKind)
                let c1 = this.FreshSsa()
                let cm1 = this.FreshSsa()
                let s1 = this.FreshSsa()
                let dst = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : "); writeValKind w regKind; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteSsa(cm1); w.WriteAscii(" = arith.constant -1 : "); writeValKind w regKind; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteSsa(s1); w.WriteAscii(" = arith.select "); w.WriteSsa(isNeg); w.WriteAscii(", "); w.WriteSsa(cm1); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : "); writeValKind w regKind; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteSsa(dst); w.WriteAscii(" = arith.select "); w.WriteSsa(isPos); w.WriteAscii(", "); w.WriteSsa(c1); w.WriteAscii(", "); w.WriteSsa(s1); w.WriteAscii(" : "); writeValKind w regKind; w.WriteByte('\n'B)
                struct (dst, regKind)
            elif byte (a.Nodes.[curLocal].Header &&& 0xFF) = NodeKind.ExprIdent && a.Nodes.[curLocal].Token >= 0 && cnt = 3 &&
                 spanEq (a.TokenSpan(a.Nodes.[curLocal].Token)) "clamp" then
                let loK = ws.ArgKindScratch.[argBase]
                let hiK = ws.ArgKindScratch.[argBase + 1]
                let xK = ws.ArgKindScratch.[argBase + 2]
                let loUns = isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase])
                let hiUns = isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase + 1])
                let xUns = isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase + 2])
                let allUns = loUns && hiUns && xUns
                let anyUns = loUns || hiUns || xUns
                let mutable opK =
                    if isFloatKind loK || isFloatKind hiK || isFloatKind xK then MlirValKind.F64
                    else
                        let mutable k0 = if isIntKind xK then xK else regKind
                        if isIntKind loK && intBitsOf loK > intBitsOf k0 then k0 <- loK
                        if isIntKind hiK && intBitsOf hiK > intBitsOf k0 then k0 <- hiK
                        k0
                if isIntKind opK && anyUns && not allUns && intBitsOf opK < 64 then
                    opK <-
                        match opK with
                        | MlirValKind.I1 | MlirValKind.I8 -> MlirValKind.I16
                        | MlirValKind.I16 -> MlirValKind.I32
                        | _ -> MlirValKind.I64
                let loC = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase], loK, opK, loUns)
                let hiC = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + 1], hiK, opK, hiUns)
                let xC = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + 2], xK, opK, xUns)
                let t1 = this.FreshSsa()
                let dst = this.FreshSsa()
                if isFloatKind opK then
                    w.WriteIndent(indent); w.WriteSsa(t1); w.WriteAscii(" = arith.maximumf "); w.WriteSsa(xC); w.WriteAscii(", "); w.WriteSsa(loC); w.WriteAscii(" : "); writeValKind w opK; w.WriteByte('\n'B)
                    w.WriteIndent(indent); w.WriteSsa(dst); w.WriteAscii(" = arith.minimumf "); w.WriteSsa(t1); w.WriteAscii(", "); w.WriteSsa(hiC); w.WriteAscii(" : "); writeValKind w opK; w.WriteByte('\n'B)
                elif allUns then
                    w.WriteIndent(indent); w.WriteSsa(t1); w.WriteAscii(" = arith.maxui "); w.WriteSsa(xC); w.WriteAscii(", "); w.WriteSsa(loC); w.WriteAscii(" : "); writeValKind w opK; w.WriteByte('\n'B)
                    w.WriteIndent(indent); w.WriteSsa(dst); w.WriteAscii(" = arith.minui "); w.WriteSsa(t1); w.WriteAscii(", "); w.WriteSsa(hiC); w.WriteAscii(" : "); writeValKind w opK; w.WriteByte('\n'B)
                else
                    w.WriteIndent(indent); w.WriteSsa(t1); w.WriteAscii(" = arith.maxsi "); w.WriteSsa(xC); w.WriteAscii(", "); w.WriteSsa(loC); w.WriteAscii(" : "); writeValKind w opK; w.WriteByte('\n'B)
                    w.WriteIndent(indent); w.WriteSsa(dst); w.WriteAscii(" = arith.minsi "); w.WriteSsa(t1); w.WriteAscii(", "); w.WriteSsa(hiC); w.WriteAscii(" : "); writeValKind w opK; w.WriteByte('\n'B)
                if isIntKind opK && isIntKind nodeMlirK && intBitsOf nodeMlirK < intBitsOf opK then
                    let trunc = this.CoerceSigned(indent, dst, opK, nodeMlirK, isUnsignedNode ts rev g)
                    struct (trunc, nodeMlirK)
                else
                    struct (dst, opK)
            elif byte (a.Nodes.[curLocal].Header &&& 0xFF) = NodeKind.ExprIdent && a.Nodes.[curLocal].Token >= 0 && cnt = 1 &&
                 (let sp = a.TokenSpan(a.Nodes.[curLocal].Token) in spanEq sp "truncate" || spanEq sp "floor" || spanEq sp "ceiling" || spanEq sp "round") then
                let sp = a.TokenSpan(a.Nodes.[curLocal].Token)
                let xF = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.F64)
                let truncI = this.FreshSsa()
                let truncF = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(truncI); w.WriteAscii(" = arith.fptosi "); w.WriteSsa(xF); w.WriteAscii(" : f64 to i64\n")
                w.WriteIndent(indent); w.WriteSsa(truncF); w.WriteAscii(" = arith.sitofp "); w.WriteSsa(truncI); w.WriteAscii(" : i64 to f64\n")
                if spanEq sp "truncate" then
                    struct (truncF, MlirValKind.F64)
                elif spanEq sp "floor" then
                    let c1 = this.FreshSsa()
                    let isLt = this.FreshSsa()
                    let sub1 = this.FreshSsa()
                    let dst = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1.0 : f64\n")
                    w.WriteIndent(indent); w.WriteSsa(isLt); w.WriteAscii(" = arith.cmpf olt, "); w.WriteSsa(xF); w.WriteAscii(", "); w.WriteSsa(truncF); w.WriteAscii(" : f64\n")
                    w.WriteIndent(indent); w.WriteSsa(sub1); w.WriteAscii(" = arith.subf "); w.WriteSsa(truncF); w.WriteAscii(", "); w.WriteSsa(c1); w.WriteAscii(" : f64\n")
                    w.WriteIndent(indent); w.WriteSsa(dst); w.WriteAscii(" = arith.select "); w.WriteSsa(isLt); w.WriteAscii(", "); w.WriteSsa(sub1); w.WriteAscii(", "); w.WriteSsa(truncF); w.WriteAscii(" : f64\n")
                    struct (dst, MlirValKind.F64)
                elif spanEq sp "ceiling" then
                    let c1 = this.FreshSsa()
                    let isGt = this.FreshSsa()
                    let add1 = this.FreshSsa()
                    let dst = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1.0 : f64\n")
                    w.WriteIndent(indent); w.WriteSsa(isGt); w.WriteAscii(" = arith.cmpf ogt, "); w.WriteSsa(xF); w.WriteAscii(", "); w.WriteSsa(truncF); w.WriteAscii(" : f64\n")
                    w.WriteIndent(indent); w.WriteSsa(add1); w.WriteAscii(" = arith.addf "); w.WriteSsa(truncF); w.WriteAscii(", "); w.WriteSsa(c1); w.WriteAscii(" : f64\n")
                    w.WriteIndent(indent); w.WriteSsa(dst); w.WriteAscii(" = arith.select "); w.WriteSsa(isGt); w.WriteAscii(", "); w.WriteSsa(add1); w.WriteAscii(", "); w.WriteSsa(truncF); w.WriteAscii(" : f64\n")
                    struct (dst, MlirValKind.F64)
                else
                    // IEEE round-to-nearest-even in pure arith
                    let cHalf = this.FreshSsa()
                    let cNegHalf = this.FreshSsa()
                    let c1 = this.FreshSsa()
                    let c2i = this.FreshSsa()
                    let c0i = this.FreshSsa()
                    let frac = this.FreshSsa()
                    let gtHalf = this.FreshSsa()
                    let eqHalf = this.FreshSsa()
                    let ltNegHalf = this.FreshSsa()
                    let eqNegHalf = this.FreshSsa()
                    let rem2 = this.FreshSsa()
                    let isOdd = this.FreshSsa()
                    let tieUp = this.FreshSsa()
                    let goUp = this.FreshSsa()
                    let tieDn = this.FreshSsa()
                    let goDn = this.FreshSsa()
                    let upF = this.FreshSsa()
                    let dnF = this.FreshSsa()
                    let s1 = this.FreshSsa()
                    let dst = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(cHalf); w.WriteAscii(" = arith.constant 0.5 : f64\n")
                    w.WriteIndent(indent); w.WriteSsa(cNegHalf); w.WriteAscii(" = arith.constant -0.5 : f64\n")
                    w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1.0 : f64\n")
                    w.WriteIndent(indent); w.WriteSsa(c2i); w.WriteAscii(" = arith.constant 2 : i64\n")
                    w.WriteIndent(indent); w.WriteSsa(c0i); w.WriteAscii(" = arith.constant 0 : i64\n")
                    w.WriteIndent(indent); w.WriteSsa(frac); w.WriteAscii(" = arith.subf "); w.WriteSsa(xF); w.WriteAscii(", "); w.WriteSsa(truncF); w.WriteAscii(" : f64\n")
                    w.WriteIndent(indent); w.WriteSsa(gtHalf); w.WriteAscii(" = arith.cmpf ogt, "); w.WriteSsa(frac); w.WriteAscii(", "); w.WriteSsa(cHalf); w.WriteAscii(" : f64\n")
                    w.WriteIndent(indent); w.WriteSsa(eqHalf); w.WriteAscii(" = arith.cmpf oeq, "); w.WriteSsa(frac); w.WriteAscii(", "); w.WriteSsa(cHalf); w.WriteAscii(" : f64\n")
                    w.WriteIndent(indent); w.WriteSsa(ltNegHalf); w.WriteAscii(" = arith.cmpf olt, "); w.WriteSsa(frac); w.WriteAscii(", "); w.WriteSsa(cNegHalf); w.WriteAscii(" : f64\n")
                    w.WriteIndent(indent); w.WriteSsa(eqNegHalf); w.WriteAscii(" = arith.cmpf oeq, "); w.WriteSsa(frac); w.WriteAscii(", "); w.WriteSsa(cNegHalf); w.WriteAscii(" : f64\n")
                    w.WriteIndent(indent); w.WriteSsa(rem2); w.WriteAscii(" = arith.remsi "); w.WriteSsa(truncI); w.WriteAscii(", "); w.WriteSsa(c2i); w.WriteAscii(" : i64\n")
                    w.WriteIndent(indent); w.WriteSsa(isOdd); w.WriteAscii(" = arith.cmpi ne, "); w.WriteSsa(rem2); w.WriteAscii(", "); w.WriteSsa(c0i); w.WriteAscii(" : i64\n")
                    w.WriteIndent(indent); w.WriteSsa(tieUp); w.WriteAscii(" = arith.andi "); w.WriteSsa(eqHalf); w.WriteAscii(", "); w.WriteSsa(isOdd); w.WriteAscii(" : i1\n")
                    w.WriteIndent(indent); w.WriteSsa(goUp); w.WriteAscii(" = arith.ori "); w.WriteSsa(gtHalf); w.WriteAscii(", "); w.WriteSsa(tieUp); w.WriteAscii(" : i1\n")
                    w.WriteIndent(indent); w.WriteSsa(tieDn); w.WriteAscii(" = arith.andi "); w.WriteSsa(eqNegHalf); w.WriteAscii(", "); w.WriteSsa(isOdd); w.WriteAscii(" : i1\n")
                    w.WriteIndent(indent); w.WriteSsa(goDn); w.WriteAscii(" = arith.ori "); w.WriteSsa(ltNegHalf); w.WriteAscii(", "); w.WriteSsa(tieDn); w.WriteAscii(" : i1\n")
                    w.WriteIndent(indent); w.WriteSsa(upF); w.WriteAscii(" = arith.addf "); w.WriteSsa(truncF); w.WriteAscii(", "); w.WriteSsa(c1); w.WriteAscii(" : f64\n")
                    w.WriteIndent(indent); w.WriteSsa(dnF); w.WriteAscii(" = arith.subf "); w.WriteSsa(truncF); w.WriteAscii(", "); w.WriteSsa(c1); w.WriteAscii(" : f64\n")
                    w.WriteIndent(indent); w.WriteSsa(s1); w.WriteAscii(" = arith.select "); w.WriteSsa(goDn); w.WriteAscii(", "); w.WriteSsa(dnF); w.WriteAscii(", "); w.WriteSsa(truncF); w.WriteAscii(" : f64\n")
                    w.WriteIndent(indent); w.WriteSsa(dst); w.WriteAscii(" = arith.select "); w.WriteSsa(goUp); w.WriteAscii(", "); w.WriteSsa(upF); w.WriteAscii(", "); w.WriteSsa(s1); w.WriteAscii(" : f64\n")
                    struct (dst, MlirValKind.F64)
            elif (qualCall = 1 || (headMod = PhgIntrinsicModule.Array && headOp = PhgIntrinsicOp.Alloc)) && cnt >= 1 then
                let nIdx = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.Index, isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase]))
                let arrS = this.FreshSsa()
                let arrK = if nodeMlirK >= MlirValKind.MemRefI8 then nodeMlirK else MlirValKind.MemRefI64
                w.WriteIndent(indent); w.WriteSsa(arrS); w.WriteAscii(" = memref.alloc("); w.WriteSsa(nIdx); w.WriteAscii(") : "); writeValKind w arrK; w.WriteByte('\n'B)
                let elemK = elemKindOfMemRef arrK
                let initV =
                    if cnt >= 2 then
                        if arrK = MlirValKind.MemRefI64 && ws.ArgKindScratch.[argBase + 1] = MlirValKind.MemRefI8 then
                            usesRefBoxing <- true
                            let h = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(h); w.WriteAscii(" = func.call @__phg_box_ref("); w.WriteSsa(ws.ArgSsaScratch.[argBase + 1]); w.WriteAscii(") : (memref<?xi8>) -> i64\n")
                            h
                        else this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], elemK, isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase + 1]))
                    else
                        this.EmitZeroValue(indent, elemK)
                let c0 = this.EmitZeroValue(indent, MlirValKind.Index)
                let c1 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : index\n")
                let iv = this.FreshSsa()
                w.WriteIndent(indent); w.WriteAscii("scf.for "); w.WriteSsa(iv); w.WriteAscii(" = "); w.WriteSsa(c0)
                w.WriteAscii(" to "); w.WriteSsa(nIdx); w.WriteAscii(" step "); w.WriteSsa(c1); w.WriteAscii(" {\n")
                w.WriteIndent(indent + 1); w.WriteAscii("memref.store "); w.WriteSsa(initV); w.WriteAscii(", "); w.WriteSsa(arrS)
                w.WriteByte('['B); w.WriteSsa(iv); w.WriteAscii("] : "); writeValKind w arrK; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("}\n")
                struct (arrS, arrK)
            elif qualCall = 2 && cnt = 2 then
                let arrS = ws.ArgSsaScratch.[argBase]
                let arrK = ws.ArgKindScratch.[argBase]
                let idxS = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.Index, isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase + 1]))
                let arrArgG = baseId + ws.ArgLocalScratch.[argBase]
                let arrArgTy = ts.Find(rev.NodeType.[arrArgG])
                let expectedElemK =
                    if nodeMlirK >= MlirValKind.MemRefI8 then nodeMlirK
                    elif (rev.SelectedFlags.[g] &&& PhgNumericFlags.Settled) <> 0uy then nodeMlirK
                    elif arrArgTy >= 0 && ts.Kinds.[arrArgTy] = PhgTypeKind.Array then
                        let eTy = ts.Find(ts.Data0.[arrArgTy])
                        if ts.Kinds.[eTy] <> PhgTypeKind.TypeVar then classifyPhgType ts regBits eTy else nodeMlirK
                    else nodeMlirK
                this.EmitArrayRead(g, arrArgG, indent, arrS, arrK, idxS, expectedElemK)
            elif qualCall = 3 && cnt = 3 then
                let arrS = ws.ArgSsaScratch.[argBase]
                let arrK = ws.ArgKindScratch.[argBase]
                let idxS = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.Index, isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase + 1]))
                if arrK >= MlirValKind.MemRefI8 then
                    let elemK = elemKindOfMemRef arrK
                    let vC =
                        if arrK = MlirValKind.MemRefI64 && ws.ArgKindScratch.[argBase + 2] = MlirValKind.MemRefI8 then
                            usesRefBoxing <- true
                            let h = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(h); w.WriteAscii(" = func.call @__phg_box_ref("); w.WriteSsa(ws.ArgSsaScratch.[argBase + 2]); w.WriteAscii(") : (memref<?xi8>) -> i64\n")
                            h
                        else this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + 2], ws.ArgKindScratch.[argBase + 2], elemK, isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase + 2]))
                    w.WriteIndent(indent); w.WriteAscii("memref.store "); w.WriteSsa(vC); w.WriteAscii(", "); w.WriteSsa(arrS)
                    w.WriteByte('['B); w.WriteSsa(idxS); w.WriteAscii("] : "); writeValKind w arrK; w.WriteByte('\n'B)
                let u = this.EmitZeroValue(indent, MlirValKind.I32)
                struct (u, MlirValKind.I32)
            elif qualCall = 4 && cnt = 1 && ws.ArgKindScratch.[argBase] >= MlirValKind.MemRefI8 then
                let c0 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(c0); w.WriteAscii(" = arith.constant 0 : index\n")
                let dimS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(dimS); w.WriteAscii(" = memref.dim "); w.WriteSsa(ws.ArgSsaScratch.[argBase]); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : "); writeValKind w ws.ArgKindScratch.[argBase]; w.WriteByte('\n'B)
                let lenV = this.Coerce(indent, dimS, MlirValKind.Index, regKind)
                struct (lenV, regKind)
            elif qualCall = 5 && cnt = 1 && lazyCount > 0 then
                let frameBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let lid32 = this.LoadBytesPortable(indent, frameBuf, 4, MlirValKind.I32)
                let lidIdx = this.Coerce(indent, lid32, MlirValKind.I32, MlirValKind.Index)
                let resK = nodeMlirK
                let resS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(resS); w.WriteAscii(" = scf.index_switch "); w.WriteSsa(lidIdx); w.WriteAscii(" -> "); writeValKind w resK; w.WriteByte('\n'B)
                for li = 0 to lazyCount - 1 do
                    let lazyG = ws.LazyIds.[li]
                    let lRetK = ws.FnRetKind.[lazyG]
                    w.WriteIndent(indent); w.WriteAscii("case "); w.WriteInt(li + 1); w.WriteAscii(" {\n")
                    let cs = this.FreshSsa()
                    w.WriteIndent(indent + 1); w.WriteSsa(cs); w.WriteAscii(" = func.call @__lazy_force_"); w.WriteInt(lazyG)
                    w.WriteByte('('B); w.WriteSsa(frameBuf); w.WriteAscii(") : (memref<?xi8>) -> "); writeValKind w lRetK; w.WriteByte('\n'B)
                    let cv = this.Coerce(indent + 1, cs, lRetK, resK)
                    w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(cv); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                    w.WriteIndent(indent); w.WriteAscii("}\n")
                w.WriteIndent(indent); w.WriteAscii("default {\n")
                let z = this.EmitZeroValue(indent + 1, resK)
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(z); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("}\n")
                struct (resS, resK)
            // --- Region.* (40=create, 41=alloc, 42=copyOut, 43=copyTo, 44=release) ---
            elif qualCall = 40 then
                let regBuf = this.AllocHeapBytes(indent, 16)
                struct (regBuf, MlirValKind.MemRefI8)
            elif qualCall = 41 && cnt >= 1 then
                let lenArgIdx = if cnt >= 2 then argBase + 1 else argBase
                let nIdx = this.Coerce(indent, ws.ArgSsaScratch.[lenArgIdx], ws.ArgKindScratch.[lenArgIdx], MlirValKind.Index)
                let arrK = if nodeMlirK >= MlirValKind.MemRefI8 then nodeMlirK else MlirValKind.MemRefI64
                let arrS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(arrS); w.WriteAscii(" = memref.alloc("); w.WriteSsa(nIdx); w.WriteAscii(") : "); writeValKind w arrK; w.WriteByte('\n'B)
                struct (arrS, arrK)
            elif qualCall = 42 && cnt >= 2 then
                let srcS = ws.ArgSsaScratch.[argBase]
                let srcK = ws.ArgKindScratch.[argBase]
                let lenIdx = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.Index)
                this.EmitTypedArrayCopy(indent, srcS, srcK, lenIdx)
            elif qualCall = 43 && cnt >= 3 then
                let srcS = ws.ArgSsaScratch.[argBase]
                let srcK = ws.ArgKindScratch.[argBase]
                let lenIdx = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 2], ws.ArgKindScratch.[argBase + 2], MlirValKind.Index)
                this.EmitTypedArrayCopy(indent, srcS, srcK, lenIdx)
            elif qualCall = 44 then
                let u = this.EmitZeroValue(indent, MlirValKind.I32)
                struct (u, MlirValKind.I32)
            // --- Ranvier Reactive Signals, Incremental<'T> (= Memo<'T>), Store<'T>, Owner, AsyncSource, Boundary, MemoTable ---
            elif (qualCall = 50 || qualCall = 241) && cnt = 1 then // Signal.create / Store.create initVal
                usesSignals <- true
                let vS = ws.ArgSsaScratch.[argBase]
                let vK = ws.ArgKindScratch.[argBase]
                let raw64 =
                    if vK = MlirValKind.F64 then
                        let bc = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(bc); w.WriteAscii(" = arith.bitcast "); w.WriteSsa(vS); w.WriteAscii(" : f64 to i64\n")
                        bc
                    elif vK = MlirValKind.MemRefI8 then
                        usesRefBoxing <- true
                        let h = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(h); w.WriteAscii(" = func.call @__phg_box_ref("); w.WriteSsa(vS); w.WriteAscii(") : (memref<?xi8>) -> i64\n")
                        h
                    else this.CoerceSigned(indent, vS, vK, MlirValKind.I64, isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase]))
                let sid = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(sid); w.WriteAscii(" = func.call @__sig_create("); w.WriteSsa(raw64); w.WriteAscii(") : (i64) -> i64\n")
                lastEmittedRetKind <- vK
                struct (sid, MlirValKind.I64)
            elif (qualCall = 51 || qualCall = 242) && cnt = 1 then // Signal.get / Store.state sigId
                usesSignals <- true
                let sid = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.I64)
                let raw64 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(raw64); w.WriteAscii(" = func.call @__sig_get("); w.WriteSsa(sid); w.WriteAscii(") : (i64) -> i64\n")
                let sigArgLoc = ws.ArgLocalScratch.[argBase]
                let sigDef = if sigArgLoc >= 0 && sigArgLoc < a.NodeCount then rev.RefTarget.[baseId + sigArgLoc] else -1
                let getK =
                    if nodeMlirK = MlirValKind.MemRefI8 then MlirValKind.MemRefI8
                    elif sigDef >= 0 && sigDef < sn && ws.DefRetKindOverride.[sigDef] <> 255uy then ws.DefRetKindOverride.[sigDef]
                    else nodeMlirK
                if getK = MlirValKind.F64 then
                    let bc = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(bc); w.WriteAscii(" = arith.bitcast "); w.WriteSsa(raw64); w.WriteAscii(" : i64 to f64\n")
                    struct (bc, MlirValKind.F64)
                elif getK = MlirValKind.MemRefI8 then
                    usesRefBoxing <- true
                    let u = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(u); w.WriteAscii(" = func.call @__phg_unbox_ref("); w.WriteSsa(raw64); w.WriteAscii(") : (i64) -> memref<?xi8>\n")
                    struct (u, MlirValKind.MemRefI8)
                else
                    let c = this.Coerce(indent, raw64, MlirValKind.I64, getK)
                    struct (c, getK)
            elif (qualCall = 52 || qualCall = 243) && cnt = 2 then // Signal.set / Store.setState sigId newVal
                usesSignals <- true
                let sid = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.I64)
                let vS = ws.ArgSsaScratch.[argBase + 1]
                let vK = ws.ArgKindScratch.[argBase + 1]
                let raw64 =
                    if vK = MlirValKind.F64 then
                        let bc = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(bc); w.WriteAscii(" = arith.bitcast "); w.WriteSsa(vS); w.WriteAscii(" : f64 to i64\n")
                        bc
                    elif vK = MlirValKind.MemRefI8 then
                        usesRefBoxing <- true
                        let h = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(h); w.WriteAscii(" = func.call @__phg_box_ref("); w.WriteSsa(vS); w.WriteAscii(") : (memref<?xi8>) -> i64\n")
                        h
                    else this.CoerceSigned(indent, vS, vK, MlirValKind.I64, isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase + 1]))
                let rc = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(rc); w.WriteAscii(" = func.call @__sig_set("); w.WriteSsa(sid); w.WriteAscii(", "); w.WriteSsa(raw64); w.WriteAscii(") : (i64, i64) -> i32\n")
                struct (rc, MlirValKind.I32)
            elif qualCall = 238 && cnt = 2 then // Signal.update sigId fn
                usesSignals <- true; usesSignalsExtended <- true
                let sid = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.I64)
                let fid = this.ResolveReactiveFnId(f, baseId, indent, argBase + 1)
                let rc = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(rc); w.WriteAscii(" = func.call @__sig_update("); w.WriteSsa(sid); w.WriteAscii(", "); w.WriteSsa(fid); w.WriteAscii(") : (i64, i64) -> i32\n")
                struct (rc, MlirValKind.I32)
            elif qualCall = 53 && cnt = 1 then // Effect.create fnPtr / fn / lambda
                usesSignals <- true
                let fid = this.ResolveReactiveFnId(f, baseId, indent, argBase)
                let eid = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(eid); w.WriteAscii(" = func.call @__eff_create("); w.WriteSsa(fid); w.WriteAscii(") : (i64) -> i64\n")
                struct (eid, MlirValKind.I64)
            elif qualCall = 239 && cnt = 1 then // Effect.createWithCleanup fn -> eid: i64
                usesSignals <- true; usesSignalsExtended <- true
                let fid = this.ResolveReactiveFnId(f, baseId, indent, argBase)
                let eid = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(eid); w.WriteAscii(" = func.call @__eff_create_with_cleanup("); w.WriteSsa(fid); w.WriteAscii(") : (i64) -> i64\n")
                struct (eid, MlirValKind.I64)
            elif qualCall = 240 && cnt = 1 then // Effect.detach eid -> unit (i32)
                usesSignals <- true
                let eid = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.I64)
                let rc = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(rc); w.WriteAscii(" = func.call @__eff_detach("); w.WriteSsa(eid); w.WriteAscii(") : (i64) -> i32\n")
                struct (rc, MlirValKind.I32)
            elif qualCall = 244 && cnt = 2 then // Store.subscribe sid handlerFn -> eid: i64
                usesSignals <- true; usesSignalsExtended <- true
                let sid = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.I64)
                let actF = this.ResolveReactiveFnId(f, baseId, indent, argBase + 1)
                let eid = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(eid); w.WriteAscii(" = func.call @__store_subscribe("); w.WriteSsa(sid); w.WriteAscii(", "); w.WriteSsa(actF); w.WriteAscii(") : (i64, i64) -> i64\n")
                struct (eid, MlirValKind.I64)
            elif qualCall = 54 && cnt = 1 then // Memo.create / Incremental.create fnPtr / fn / lambda
                usesSignals <- true
                let fid = this.ResolveReactiveFnId(f, baseId, indent, argBase)
                let mid = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(mid); w.WriteAscii(" = func.call @__memo_create("); w.WriteSsa(fid); w.WriteAscii(") : (i64) -> i64\n")
                struct (mid, MlirValKind.I64)
            elif qualCall = 55 && cnt = 1 then // Memo.get / Incremental.get mid
                usesSignals <- true
                let mid = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.I64)
                let raw64 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(raw64); w.WriteAscii(" = func.call @__rv_get("); w.WriteSsa(mid); w.WriteAscii(") : (i64) -> i64\n")
                if nodeMlirK = MlirValKind.F64 then
                    let bc = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(bc); w.WriteAscii(" = arith.bitcast "); w.WriteSsa(raw64); w.WriteAscii(" : i64 to f64\n")
                    struct (bc, MlirValKind.F64)
                elif nodeMlirK = MlirValKind.MemRefI8 then
                    usesRefBoxing <- true
                    let u = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(u); w.WriteAscii(" = func.call @__phg_unbox_ref("); w.WriteSsa(raw64); w.WriteAscii(") : (i64) -> memref<?xi8>\n")
                    struct (u, MlirValKind.MemRefI8)
                else
                    let c = this.Coerce(indent, raw64, MlirValKind.I64, nodeMlirK)
                    struct (c, nodeMlirK)
            elif qualCall = 56 && cnt = 1 then // Batch.run fnPtr / fn / lambda
                usesSignals <- true
                let fid = this.ResolveReactiveFnId(f, baseId, indent, argBase)
                let rc = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(rc); w.WriteAscii(" = func.call @__batch_run("); w.WriteSsa(fid); w.WriteAscii(") : (i64) -> i32\n")
                struct (rc, MlirValKind.I32)
            elif qualCall = 220 && cnt = 1 then // Untrack.run fnPtr / fn / lambda
                usesSignals <- true
                let fid = this.ResolveReactiveFnId(f, baseId, indent, argBase)
                let raw64 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(raw64); w.WriteAscii(" = func.call @__untrack_run("); w.WriteSsa(fid); w.WriteAscii(") : (i64) -> i64\n")
                if nodeMlirK = MlirValKind.F64 then
                    let bc = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(bc); w.WriteAscii(" = arith.bitcast "); w.WriteSsa(raw64); w.WriteAscii(" : i64 to f64\n")
                    struct (bc, MlirValKind.F64)
                else
                    let c = this.Coerce(indent, raw64, MlirValKind.I64, nodeMlirK)
                    struct (c, nodeMlirK)
            elif qualCall = 221 && cnt = 1 then // Owner.createRoot fnPtr / fn / lambda -> rootOwnerId: i64
                usesSignals <- true
                let fid = this.ResolveReactiveFnId(f, baseId, indent, argBase)
                let oid = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(oid); w.WriteAscii(" = func.call @__root_create("); w.WriteSsa(fid); w.WriteAscii(") : (i64) -> i64\n")
                struct (oid, MlirValKind.I64)
            elif qualCall = 222 && cnt = 1 then // Owner.dispose rootOwnerId -> unit (i32)
                usesSignals <- true
                let oid = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.I64)
                let rc = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(rc); w.WriteAscii(" = func.call @__owner_dispose("); w.WriteSsa(oid); w.WriteAscii(") : (i64) -> i32\n")
                struct (rc, MlirValKind.I32)
            elif qualCall = 223 && cnt = 1 then // Owner.onCleanup fnPtr / fn / lambda -> unit (i32)
                usesSignals <- true
                let fid = this.ResolveReactiveFnId(f, baseId, indent, argBase)
                let rc = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(rc); w.WriteAscii(" = func.call @__on_cleanup("); w.WriteSsa(fid); w.WriteAscii(") : (i64) -> i32\n")
                struct (rc, MlirValKind.I32)
            elif qualCall = 224 && cnt = 1 then // AsyncSource.create () -> sid: i64
                usesSignals <- true; usesSignalsExtended <- true
                let sid = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(sid); w.WriteAscii(" = func.call @__async_create() : () -> i64\n")
                struct (sid, MlirValKind.I64)
            elif qualCall = 225 && cnt = 1 then // AsyncSource.get sid -> val
                usesSignals <- true; usesSignalsExtended <- true
                let sid = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.I64)
                let raw64 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(raw64); w.WriteAscii(" = func.call @__sig_get("); w.WriteSsa(sid); w.WriteAscii(") : (i64) -> i64\n")
                let c = this.Coerce(indent, raw64, MlirValKind.I64, nodeMlirK)
                struct (c, nodeMlirK)
            elif qualCall = 226 && cnt = 1 then // AsyncSource.setPending sid -> unit (i32)
                usesSignals <- true; usesSignalsExtended <- true
                let sid = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.I64)
                let rc = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(rc); w.WriteAscii(" = func.call @__async_set_pending("); w.WriteSsa(sid); w.WriteAscii(") : (i64) -> i32\n")
                struct (rc, MlirValKind.I32)
            elif qualCall = 227 && cnt = 2 then // AsyncSource.setReady sid val -> unit (i32)
                usesSignals <- true; usesSignalsExtended <- true
                let sid = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.I64)
                let vS = ws.ArgSsaScratch.[argBase + 1]
                let vK = ws.ArgKindScratch.[argBase + 1]
                let raw64 =
                    if vK = MlirValKind.F64 then
                        let bc = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(bc); w.WriteAscii(" = arith.bitcast "); w.WriteSsa(vS); w.WriteAscii(" : f64 to i64\n")
                        bc
                    else this.CoerceSigned(indent, vS, vK, MlirValKind.I64, isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase + 1]))
                let rc = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(rc); w.WriteAscii(" = func.call @__async_set_ready("); w.WriteSsa(sid); w.WriteAscii(", "); w.WriteSsa(raw64); w.WriteAscii(") : (i64, i64) -> i32\n")
                struct (rc, MlirValKind.I32)
            elif qualCall = 228 && cnt = 2 then // AsyncSource.setFailed sid errCode -> unit (i32)
                usesSignals <- true; usesSignalsExtended <- true
                let sid = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.I64)
                let err64 = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.I64, isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase + 1]))
                let rc = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(rc); w.WriteAscii(" = func.call @__async_set_failed("); w.WriteSsa(sid); w.WriteAscii(", "); w.WriteSsa(err64); w.WriteAscii(") : (i64, i64) -> i32\n")
                struct (rc, MlirValKind.I32)
            elif qualCall = 229 && cnt = 3 then // Boundary.create bodyFn fallbackFn recoverFn -> bid: i64
                usesSignals <- true; usesSignalsExtended <- true
                let bodyF = this.ResolveReactiveFnId(f, baseId, indent, argBase)
                let fbF = this.ResolveReactiveFnId(f, baseId, indent, argBase + 1)
                let recF = this.ResolveReactiveFnId(f, baseId, indent, argBase + 2)
                let bid = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(bid); w.WriteAscii(" = func.call @__boundary_create("); w.WriteSsa(bodyF); w.WriteAscii(", "); w.WriteSsa(fbF); w.WriteAscii(", "); w.WriteSsa(recF); w.WriteAscii(") : (i64, i64, i64) -> i64\n")
                struct (bid, MlirValKind.I64)
            elif qualCall = 230 && cnt = 1 then // Boundary.get bid -> val
                usesSignals <- true; usesSignalsExtended <- true
                let bid = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.I64)
                let raw64 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(raw64); w.WriteAscii(" = func.call @__memo_get("); w.WriteSsa(bid); w.WriteAscii(") : (i64) -> i64\n")
                let c = this.Coerce(indent, raw64, MlirValKind.I64, nodeMlirK)
                struct (c, nodeMlirK)
            elif qualCall = 231 && cnt = 2 then // Memo.createOn / Incremental.createOn readFn computeFn -> mid: i64
                usesSignals <- true; usesSignalsExtended <- true
                let rF = this.ResolveReactiveFnId(f, baseId, indent, argBase)
                let cF = this.ResolveReactiveFnId(f, baseId, indent, argBase + 1)
                let mid = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(mid); w.WriteAscii(" = func.call @__memo_on_create("); w.WriteSsa(rF); w.WriteAscii(", "); w.WriteSsa(cF); w.WriteAscii(") : (i64, i64) -> i64\n")
                struct (mid, MlirValKind.I64)
            elif qualCall = 232 && cnt = 2 then // Effect.createOn computeFn actFn -> eid: i64
                usesSignals <- true; usesSignalsExtended <- true
                let cF = this.ResolveReactiveFnId(f, baseId, indent, argBase)
                let aF = this.ResolveReactiveFnId(f, baseId, indent, argBase + 1)
                let eid = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(eid); w.WriteAscii(" = func.call @__eff_on_create("); w.WriteSsa(cF); w.WriteAscii(", "); w.WriteSsa(aF); w.WriteAscii(") : (i64, i64) -> i64\n")
                struct (eid, MlirValKind.I64)
            elif qualCall = 233 && cnt = 2 then // MemoTable.create maxEntries computeFn -> tid: i64
                usesSignals <- true; usesSignalsExtended <- true
                let cap = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.I64, isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase]))
                let cF = this.ResolveReactiveFnId(f, baseId, indent, argBase + 1)
                let tid = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(tid); w.WriteAscii(" = func.call @__mt_create("); w.WriteSsa(cap); w.WriteAscii(", "); w.WriteSsa(cF); w.WriteAscii(") : (i64, i64) -> i64\n")
                struct (tid, MlirValKind.I64)
            elif qualCall = 234 && cnt = 2 then // MemoTable.get tid key -> val
                usesSignals <- true; usesSignalsExtended <- true
                let tid = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.I64)
                let key = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.I64, isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase + 1]))
                let raw64 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(raw64); w.WriteAscii(" = func.call @__mt_get("); w.WriteSsa(tid); w.WriteAscii(", "); w.WriteSsa(key); w.WriteAscii(") : (i64, i64) -> i64\n")
                let c = this.Coerce(indent, raw64, MlirValKind.I64, nodeMlirK)
                struct (c, nodeMlirK)
            elif qualCall = 235 && cnt = 2 then // MemoTable.remove tid key -> unit (i32)
                usesSignals <- true; usesSignalsExtended <- true
                let tid = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.I64)
                let key = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.I64, isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase + 1]))
                let rc = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(rc); w.WriteAscii(" = func.call @__mt_remove("); w.WriteSsa(tid); w.WriteAscii(", "); w.WriteSsa(key); w.WriteAscii(") : (i64, i64) -> i32\n")
                struct (rc, MlirValKind.I32)
            elif qualCall = 236 && cnt = 1 then // MemoTable.count tid -> int
                usesSignals <- true; usesSignalsExtended <- true
                let tid = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.I64)
                let raw64 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(raw64); w.WriteAscii(" = func.call @__mt_count("); w.WriteSsa(tid); w.WriteAscii(") : (i64) -> i64\n")
                let c = this.Coerce(indent, raw64, MlirValKind.I64, nodeMlirK)
                struct (c, nodeMlirK)
            elif qualCall = 237 && cnt = 1 then // MemoTable.residentCount tid -> int
                usesSignals <- true; usesSignalsExtended <- true
                let tid = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.I64)
                let raw64 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(raw64); w.WriteAscii(" = func.call @__mt_res_count("); w.WriteSsa(tid); w.WriteAscii(") : (i64) -> i64\n")
                let c = this.Coerce(indent, raw64, MlirValKind.I64, nodeMlirK)
                struct (c, nodeMlirK)
            // --- Atomic Operations & Memory Orderings (`spec/atomic-operations.md`, 250..259, 0 llvm.* ops!) ---
            elif qualCall >= 250 && qualCall <= 258 && cnt >= 1 then
                let struct (slotS, idxS, elemK, slotRank) = this.ResolveAtomicSlot(f, baseId, indent, ws.ArgLocalScratch.[argBase], depth)
                let writeSlotIdx () =
                    if slotRank = 0uy then w.WriteAscii("[]")
                    else w.WriteByte('['B); w.WriteSsa(idxS); w.WriteByte(']'B)
                let writeSlotType () =
                    if slotRank = 0uy then w.WriteAscii("memref<"); writeValKind w elemK; w.WriteByte('>'B)
                    elif slotRank = 1uy then w.WriteAscii("memref<1x"); writeValKind w elemK; w.WriteByte('>'B)
                    else w.WriteAscii("memref<?x"); writeValKind w elemK; w.WriteByte('>'B)
                if qualCall = 250 then // Atomic.<Order>.load &slot
                    let z = this.EmitZeroValue(indent, elemK)
                    let res = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(res); w.WriteAscii(" = memref.atomic_rmw addi "); w.WriteSsa(z); w.WriteAscii(", "); w.WriteSsa(slotS); writeSlotIdx (); w.WriteAscii(" : (")
                    writeValKind w elemK; w.WriteAscii(", "); writeSlotType (); w.WriteAscii(") -> "); writeValKind w elemK; w.WriteByte('\n'B)
                    let cv = this.CoerceSigned(indent, res, elemK, nodeMlirK, isUnsignedNode ts rev g)
                    struct (cv, nodeMlirK)
                elif (qualCall = 251 || qualCall = 252) && cnt >= 2 then // store / exchange
                    let vC = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], elemK, isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase + 1]))
                    let old = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(old); w.WriteAscii(" = memref.atomic_rmw assign "); w.WriteSsa(vC); w.WriteAscii(", "); w.WriteSsa(slotS); writeSlotIdx (); w.WriteAscii(" : (")
                    writeValKind w elemK; w.WriteAscii(", "); writeSlotType (); w.WriteAscii(") -> "); writeValKind w elemK; w.WriteByte('\n'B)
                    if qualCall = 251 then
                        let u = this.EmitZeroValue(indent, MlirValKind.I32)
                        struct (u, MlirValKind.I32)
                    else
                        let cv = this.CoerceSigned(indent, old, elemK, nodeMlirK, isUnsignedNode ts rev g)
                        struct (cv, nodeMlirK)
                elif qualCall = 253 && cnt >= 3 then // compareExchange &slot expected desired -> oldVal
                    let expC = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], elemK, isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase + 1]))
                    let desC = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + 2], ws.ArgKindScratch.[argBase + 2], elemK, isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase + 2]))
                    let res = this.FreshSsa()
                    let curArg = this.FreshSsa()
                    let eqS = this.FreshSsa()
                    let nxtS = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(res); w.WriteAscii(" = memref.generic_atomic_rmw "); w.WriteSsa(slotS); writeSlotIdx (); w.WriteAscii(" : "); writeSlotType (); w.WriteAscii(" {\n")
                    w.WriteIndent(indent + 1); w.WriteAscii("^bb0("); w.WriteSsa(curArg); w.WriteAscii(": "); writeValKind w elemK; w.WriteAscii("):\n")
                    w.WriteIndent(indent + 2); w.WriteSsa(eqS); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(curArg); w.WriteAscii(", "); w.WriteSsa(expC); w.WriteAscii(" : "); writeValKind w elemK; w.WriteByte('\n'B)
                    w.WriteIndent(indent + 2); w.WriteSsa(nxtS); w.WriteAscii(" = arith.select "); w.WriteSsa(eqS); w.WriteAscii(", "); w.WriteSsa(desC); w.WriteAscii(", "); w.WriteSsa(curArg); w.WriteAscii(" : "); writeValKind w elemK; w.WriteByte('\n'B)
                    w.WriteIndent(indent + 2); w.WriteAscii("memref.atomic_yield "); w.WriteSsa(nxtS); w.WriteAscii(" : "); writeValKind w elemK; w.WriteByte('\n'B)
                    w.WriteIndent(indent); w.WriteAscii("}\n")
                    let cv = this.CoerceSigned(indent, res, elemK, nodeMlirK, isUnsignedNode ts rev g)
                    struct (cv, nodeMlirK)
                elif (qualCall = 254 || qualCall = 255) && cnt >= 2 then // fetchAdd / fetchSub
                    let vC = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], elemK, isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase + 1]))
                    let delta =
                        if qualCall = 255 then
                            let z = this.EmitZeroValue(indent, elemK)
                            let neg = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(neg); w.WriteAscii(" = arith.subi "); w.WriteSsa(z); w.WriteAscii(", "); w.WriteSsa(vC); w.WriteAscii(" : "); writeValKind w elemK; w.WriteByte('\n'B)
                            neg
                        else vC
                    let old = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(old); w.WriteAscii(" = memref.atomic_rmw addi "); w.WriteSsa(delta); w.WriteAscii(", "); w.WriteSsa(slotS); writeSlotIdx (); w.WriteAscii(" : (")
                    writeValKind w elemK; w.WriteAscii(", "); writeSlotType (); w.WriteAscii(") -> "); writeValKind w elemK; w.WriteByte('\n'B)
                    let cv = this.CoerceSigned(indent, old, elemK, nodeMlirK, isUnsignedNode ts rev g)
                    struct (cv, nodeMlirK)
                elif (qualCall = 256 || qualCall = 257 || qualCall = 258) && cnt >= 2 then // fetchAnd / fetchOr / fetchXor
                    let vC = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], elemK, isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase + 1]))
                    let opName = if qualCall = 256 then "arith.andi" elif qualCall = 257 then "arith.ori" else "arith.xori"
                    let res = this.FreshSsa()
                    let curArg = this.FreshSsa()
                    let nxtS = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(res); w.WriteAscii(" = memref.generic_atomic_rmw "); w.WriteSsa(slotS); writeSlotIdx (); w.WriteAscii(" : "); writeSlotType (); w.WriteAscii(" {\n")
                    w.WriteIndent(indent + 1); w.WriteAscii("^bb0("); w.WriteSsa(curArg); w.WriteAscii(": "); writeValKind w elemK; w.WriteAscii("):\n")
                    w.WriteIndent(indent + 2); w.WriteSsa(nxtS); w.WriteAscii(" = "); w.WriteAscii(opName); w.WriteByte(' 'B); w.WriteSsa(curArg); w.WriteAscii(", "); w.WriteSsa(vC); w.WriteAscii(" : "); writeValKind w elemK; w.WriteByte('\n'B)
                    w.WriteIndent(indent + 2); w.WriteAscii("memref.atomic_yield "); w.WriteSsa(nxtS); w.WriteAscii(" : "); writeValKind w elemK; w.WriteByte('\n'B)
                    w.WriteIndent(indent); w.WriteAscii("}\n")
                    let cv = this.CoerceSigned(indent, res, elemK, nodeMlirK, isUnsignedNode ts rev g)
                    struct (cv, nodeMlirK)
                else
                    let u = this.EmitZeroValue(indent, nodeMlirK)
                    struct (u, nodeMlirK)
            elif qualCall = 259 then // Atomic.fenceAcquire / fenceRelease / fenceSeqCst ()
                usesAtomicFence <- true
                let fRef = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(fRef); w.WriteAscii(" = memref.get_global @__phg_atomic_fence : memref<1xi64>\n")
                let c0 = this.EmitZeroValue(indent, MlirValKind.Index)
                let z64 = this.EmitZeroValue(indent, MlirValKind.I64)
                let ig = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(ig); w.WriteAscii(" = memref.atomic_rmw addi "); w.WriteSsa(z64); w.WriteAscii(", "); w.WriteSsa(fRef); w.WriteByte('['B); w.WriteSsa(c0); w.WriteAscii("] : (i64, memref<1xi64>) -> i64\n")
                let u = this.EmitZeroValue(indent, MlirValKind.I32)
                struct (u, MlirValKind.I32)
            // --- Cryptography & Network Byte-Order Bits (`spec/intrinsics-cryptography-bits.md`, 265..269) ---
            elif qualCall = 265 && cnt = 1 then // Cryptography.sha1 input -> 20-byte memref<?xi8>
                usesSha1 <- true
                let inS = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let res = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(res); w.WriteAscii(" = func.call @__crypto_sha1("); w.WriteSsa(inS); w.WriteAscii(") : (memref<?xi8>) -> memref<?xi8>\n")
                struct (res, MlirValKind.MemRefI8)
            elif qualCall = 266 && cnt = 1 then // Cryptography.base64Encode bytes -> string (memref<?xi8>)
                usesBase64 <- true
                let inS = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let res = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(res); w.WriteAscii(" = func.call @__crypto_b64_encode("); w.WriteSsa(inS); w.WriteAscii(") : (memref<?xi8>) -> memref<?xi8>\n")
                struct (res, MlirValKind.MemRefI8)
            elif qualCall = 267 && cnt = 1 then // Cryptography.base64Decode str -> bytes (memref<?xi8>)
                usesBase64 <- true
                let inS = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let res = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(res); w.WriteAscii(" = func.call @__crypto_b64_decode("); w.WriteSsa(inS); w.WriteAscii(") : (memref<?xi8>) -> memref<?xi8>\n")
                struct (res, MlirValKind.MemRefI8)
            // --- Phase 4: Static MMIO bind (270..272), MBS (275..279), NSS (280..286), CredAuth (290..295) ---
            elif (qualCall = 270 || qualCall = 271 || qualCall = 272) && cnt = 2 then // Mmio.bind8/16/32 grantName regName -> erased static physical address!
                let resolvedAddr =
                    match rev.Substrates.TryGetMmioEvidence(g) with
                    | ValueSome ev -> int64 (ev.BaseAddress + uint64 ev.Offset)
                    | ValueNone -> 0L
                let res = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(res); w.WriteAscii(" = arith.constant "); w.WriteInt64(resolvedAddr); w.WriteAscii(" : i64\n")
                struct (res, MlirValKind.I64)
            elif qualCall >= 275 && qualCall <= 279 then // Mbs.*
                usesMbs <- true
                let a0 = if cnt >= 1 then this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.I64) else this.EmitZeroValue(indent, MlirValKind.I64)
                let a1 = if cnt >= 2 then this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.I64) else this.EmitZeroValue(indent, MlirValKind.I64)
                match qualCall with
                | 275 ->
                    let r = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__mbs_create("); w.WriteSsa(a0); w.WriteAscii(") : (i64) -> i64\n")
                    struct (r, MlirValKind.I64)
                | 276 ->
                    let r = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__mbs_put("); w.WriteSsa(a0); w.WriteAscii(", "); w.WriteSsa(a1); w.WriteAscii(") : (i64, i64) -> i64\n")
                    struct (r, MlirValKind.I64)
                | 277 ->
                    let r = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__mbs_get("); w.WriteSsa(a0); w.WriteAscii(", "); w.WriteSsa(a1); w.WriteAscii(") : (i64, i64) -> i64\n")
                    struct (r, MlirValKind.I64)
                | 278 ->
                    w.WriteIndent(indent); w.WriteAscii("func.call @__mbs_evict("); w.WriteSsa(a0); w.WriteAscii(", "); w.WriteSsa(a1); w.WriteAscii(") : (i64, i64) -> ()\n")
                    let u = this.EmitZeroValue(indent, MlirValKind.I32)
                    struct (u, MlirValKind.I32)
                | _ ->
                    let r = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__mbs_count("); w.WriteSsa(a0); w.WriteAscii(") : (i64) -> i64\n")
                    struct (r, MlirValKind.I64)
            elif qualCall >= 280 && qualCall <= 286 then // Nss.*
                usesNss <- true
                let a0 = if cnt >= 1 then this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.I64) else this.EmitZeroValue(indent, MlirValKind.I64)
                let a1 = if cnt >= 2 then this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.I64) else this.EmitZeroValue(indent, MlirValKind.I64)
                let a2 = if cnt >= 3 then this.Coerce(indent, ws.ArgSsaScratch.[argBase + 2], ws.ArgKindScratch.[argBase + 2], MlirValKind.I64) else this.EmitZeroValue(indent, MlirValKind.I64)
                match qualCall with
                | 280 ->
                    let r = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__nss_create("); w.WriteSsa(a0); w.WriteAscii(") : (i64) -> i64\n")
                    struct (r, MlirValKind.I64)
                | 281 ->
                    let r = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__nss_append("); w.WriteSsa(a0); w.WriteAscii(", "); w.WriteSsa(a1); w.WriteAscii(", "); w.WriteSsa(a2); w.WriteAscii(") : (i64, i64, i64) -> i64\n")
                    struct (r, MlirValKind.I64)
                | 282 ->
                    let r = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__nss_verify("); w.WriteSsa(a0); w.WriteAscii(") : (i64) -> i64\n")
                    struct (r, MlirValKind.I64)
                | 283 ->
                    let r = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__nss_latest("); w.WriteSsa(a0); w.WriteAscii(") : (i64) -> i64\n")
                    struct (r, MlirValKind.I64)
                | 284 ->
                    let r = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__nss_checkpoint("); w.WriteSsa(a0); w.WriteAscii(") : (i64) -> i64\n")
                    struct (r, MlirValKind.I64)
                | 285 ->
                    let r = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__nss_count("); w.WriteSsa(a0); w.WriteAscii(") : (i64) -> i64\n")
                    struct (r, MlirValKind.I64)
                | _ ->
                    w.WriteIndent(indent); w.WriteAscii("func.call @__nss_tamper("); w.WriteSsa(a0); w.WriteAscii(", "); w.WriteSsa(a1); w.WriteAscii(", "); w.WriteSsa(a2); w.WriteAscii(") : (i64, i64, i64) -> ()\n")
                    let u = this.EmitZeroValue(indent, MlirValKind.I32)
                    struct (u, MlirValKind.I32)
            elif qualCall >= 290 && qualCall <= 295 then // CredAuth.*
                usesCredAuth <- true
                let a0 = if cnt >= 1 then this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.I64) else this.EmitZeroValue(indent, MlirValKind.I64)
                let a1 = if cnt >= 2 then this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.I64) else this.EmitZeroValue(indent, MlirValKind.I64)
                let a2 = if cnt >= 3 then this.Coerce(indent, ws.ArgSsaScratch.[argBase + 2], ws.ArgKindScratch.[argBase + 2], MlirValKind.I64) else this.EmitZeroValue(indent, MlirValKind.I64)
                let a3 = if cnt >= 4 then this.Coerce(indent, ws.ArgSsaScratch.[argBase + 3], ws.ArgKindScratch.[argBase + 3], MlirValKind.I64) else this.EmitZeroValue(indent, MlirValKind.I64)
                match qualCall with
                | 290 ->
                    let r = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__ca_mint_root("); w.WriteSsa(a0); w.WriteAscii(", "); w.WriteSsa(a1); w.WriteAscii(") : (i64, i64) -> i64\n")
                    struct (r, MlirValKind.I64)
                | 291 ->
                    let r = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__ca_attenuate("); w.WriteSsa(a0); w.WriteAscii(", "); w.WriteSsa(a1); w.WriteAscii(", "); w.WriteSsa(a2); w.WriteAscii(", "); w.WriteSsa(a3); w.WriteAscii(") : (i64, i64, i64, i64) -> i64\n")
                    struct (r, MlirValKind.I64)
                | 292 ->
                    let r = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__ca_verify_scope("); w.WriteSsa(a0); w.WriteAscii(", "); w.WriteSsa(a1); w.WriteAscii(") : (i64, i64) -> i64\n")
                    struct (r, MlirValKind.I64)
                | 293 ->
                    let r = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__ca_is_valid("); w.WriteSsa(a0); w.WriteAscii(") : (i64) -> i64\n")
                    struct (r, MlirValKind.I64)
                | 294 ->
                    let r = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__ca_scope_of("); w.WriteSsa(a0); w.WriteAscii(") : (i64) -> i64\n")
                    struct (r, MlirValKind.I64)
                | _ ->
                    let r = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__ca_epoch_of("); w.WriteSsa(a0); w.WriteAscii(") : (i64) -> i64\n")
                    struct (r, MlirValKind.I64)
            elif qualCall = 268 && cnt = 1 then // Bits.htons / Bits.ntohs (16-bit byte swap, portable arith)
                let x64 = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.I64, true)
                let c255 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(c255); w.WriteAscii(" = arith.constant 255 : i64\n")
                let c8 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(c8); w.WriteAscii(" = arith.constant 8 : i64\n")
                let lo = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(lo); w.WriteAscii(" = arith.andi "); w.WriteSsa(x64); w.WriteAscii(", "); w.WriteSsa(c255); w.WriteAscii(" : i64\n")
                let hi0 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(hi0); w.WriteAscii(" = arith.shrui "); w.WriteSsa(x64); w.WriteAscii(", "); w.WriteSsa(c8); w.WriteAscii(" : i64\n")
                let hi = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(hi); w.WriteAscii(" = arith.andi "); w.WriteSsa(hi0); w.WriteAscii(", "); w.WriteSsa(c255); w.WriteAscii(" : i64\n")
                let loSh = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(loSh); w.WriteAscii(" = arith.shli "); w.WriteSsa(lo); w.WriteAscii(", "); w.WriteSsa(c8); w.WriteAscii(" : i64\n")
                let sw = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(sw); w.WriteAscii(" = arith.ori "); w.WriteSsa(loSh); w.WriteAscii(", "); w.WriteSsa(hi); w.WriteAscii(" : i64\n")
                let cv = this.Coerce(indent, sw, MlirValKind.I64, nodeMlirK)
                struct (cv, nodeMlirK)
            elif qualCall = 269 && cnt = 1 then // Bits.htonl / Bits.ntohl (32-bit byte swap, portable arith)
                let x64 = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.I64, true)
                let c255 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(c255); w.WriteAscii(" = arith.constant 255 : i64\n")
                let c8 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(c8); w.WriteAscii(" = arith.constant 8 : i64\n")
                let c16 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(c16); w.WriteAscii(" = arith.constant 16 : i64\n")
                let c24 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(c24); w.WriteAscii(" = arith.constant 24 : i64\n")
                let b0 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(b0); w.WriteAscii(" = arith.andi "); w.WriteSsa(x64); w.WriteAscii(", "); w.WriteSsa(c255); w.WriteAscii(" : i64\n")
                let b1t = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(b1t); w.WriteAscii(" = arith.shrui "); w.WriteSsa(x64); w.WriteAscii(", "); w.WriteSsa(c8); w.WriteAscii(" : i64\n")
                let b1 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(b1); w.WriteAscii(" = arith.andi "); w.WriteSsa(b1t); w.WriteAscii(", "); w.WriteSsa(c255); w.WriteAscii(" : i64\n")
                let b2t = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(b2t); w.WriteAscii(" = arith.shrui "); w.WriteSsa(x64); w.WriteAscii(", "); w.WriteSsa(c16); w.WriteAscii(" : i64\n")
                let b2 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(b2); w.WriteAscii(" = arith.andi "); w.WriteSsa(b2t); w.WriteAscii(", "); w.WriteSsa(c255); w.WriteAscii(" : i64\n")
                let b3t = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(b3t); w.WriteAscii(" = arith.shrui "); w.WriteSsa(x64); w.WriteAscii(", "); w.WriteSsa(c24); w.WriteAscii(" : i64\n")
                let b3 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(b3); w.WriteAscii(" = arith.andi "); w.WriteSsa(b3t); w.WriteAscii(", "); w.WriteSsa(c255); w.WriteAscii(" : i64\n")
                let s0 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(s0); w.WriteAscii(" = arith.shli "); w.WriteSsa(b0); w.WriteAscii(", "); w.WriteSsa(c24); w.WriteAscii(" : i64\n")
                let s1 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(s1); w.WriteAscii(" = arith.shli "); w.WriteSsa(b1); w.WriteAscii(", "); w.WriteSsa(c16); w.WriteAscii(" : i64\n")
                let s2 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(s2); w.WriteAscii(" = arith.shli "); w.WriteSsa(b2); w.WriteAscii(", "); w.WriteSsa(c8); w.WriteAscii(" : i64\n")
                let o1 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(o1); w.WriteAscii(" = arith.ori "); w.WriteSsa(s0); w.WriteAscii(", "); w.WriteSsa(s1); w.WriteAscii(" : i64\n")
                let o2 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(o2); w.WriteAscii(" = arith.ori "); w.WriteSsa(s2); w.WriteAscii(", "); w.WriteSsa(b3); w.WriteAscii(" : i64\n")
                let sw = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(sw); w.WriteAscii(" = arith.ori "); w.WriteSsa(o1); w.WriteAscii(", "); w.WriteSsa(o2); w.WriteAscii(" : i64\n")
                let cv = this.Coerce(indent, sw, MlirValKind.I64, nodeMlirK)
                struct (cv, nodeMlirK)
            elif qualCall = 57 && cnt = 1 then // FnPtr.ofFunction fn -> i64 (10000 + fi)
                usesSignals <- true
                let argLoc = ws.ArgLocalScratch.[argBase]
                let fnTgt = if argLoc >= 0 && argLoc < a.NodeCount then rev.RefTarget.[baseId + argLoc] else -1
                let mutable fnIdx = -1
                let mutable fi = 0
                while fi < topFuncCount && fnIdx < 0 do
                    if ws.TopFuncs.[fi] = fnTgt then fnIdx <- fi
                    fi <- fi + 1
                let fid = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(fid); w.WriteAscii(" = arith.constant "); w.WriteInt(if fnIdx >= 0 then 10000 + fnIdx else 0); w.WriteAscii(" : i64\n")
                struct (fid, MlirValKind.I64)
            elif qualCall = 58 && cnt = 1 then // FnPtr.fromSymbol<'F> "c_sym" -> non-zero FnPtr handle word
                let fid = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(fid); w.WriteAscii(" = arith.constant 20001 : i64\n")
                struct (fid, MlirValKind.I64)
            elif qualCall = 59 && cnt >= 1 then // FnPtr.invoke fnPtr arg1 ... argN (`ffi-boundary.md §3.3`)
                let fpLoc = ws.ArgLocalScratch.[argBase]
                let fpG = if fpLoc >= 0 && fpLoc < a.NodeCount then baseId + fpLoc else -1
                let fpTgt = if fpG >= 0 && fpG < sn then rev.RefTarget.[fpG] else -1
                let inlineSymOpt =
                    let mutable cSym : string option = None
                    if fpTgt >= 0 && fnPtrSymByBinding.ContainsKey(fpTgt) then
                        cSym <- Some fnPtrSymByBinding.[fpTgt]
                    elif fpLoc >= 0 && fpLoc < a.NodeCount then
                        let fnN = a.Nodes.[fpLoc]
                        if byte (fnN.Header &&& 0xFF) = NodeKind.ExprApp && this.ClassifyQualifiedCall(&arenas.[f], fnN.Left) = 58 then
                            let strN = fnN.Right
                            if strN >= 0 && strN < a.NodeCount && byte (a.Nodes.[strN].Header &&& 0xFF) = NodeKind.ExprConst && a.Nodes.[strN].Token >= 0 then
                                let s = System.Text.Encoding.UTF8.GetString(a.TokenSpan(a.Nodes.[strN].Token))
                                if s.Length >= 2 && s.[0] = '"' && s.[s.Length - 1] = '"' then cSym <- Some (s.Substring(1, s.Length - 2))
                    cSym
                let inlineTopFn =
                    if fpTgt >= 0 && fnPtrTargetByBinding.ContainsKey(fpTgt) then fnPtrTargetByBinding.[fpTgt]
                    elif fpLoc >= 0 && fpLoc < a.NodeCount && byte (a.Nodes.[fpLoc].Header &&& 0xFF) = NodeKind.ExprApp &&
                         this.ClassifyQualifiedCall(&arenas.[f], a.Nodes.[fpLoc].Left) = 57 then
                        let tLoc = a.Nodes.[fpLoc].Right
                        if tLoc >= 0 && tLoc < a.NodeCount then rev.RefTarget.[baseId + tLoc] else -1
                    else -1
                match inlineSymOpt with
                | Some extSym ->
                    // External C function pointer invocation via `FnPtr.fromSymbol` (`ffi-boundary.md §3.3 & §4`)
                    let callArgCnt = cnt - 1
                    // Determine if single `()` unit arg should be omitted for 0-arg C functions (`unit -> ret`)
                    let fpTy = if fpG >= 0 && fpG < sn then ts.Find(rev.NodeType.[fpG]) else -1
                    let innerFunTy = if fpTy >= 0 && ts.Kinds.[fpTy] = PhgTypeKind.FnPtr then ts.Find(ts.Data0.[fpTy]) else -1
                    let isZeroArgUnit =
                        callArgCnt = 1 &&
                        ((innerFunTy >= 0 && ts.Kinds.[innerFunTy] = PhgTypeKind.Fun && ts.KindOf(ts.Data0.[innerFunTy]) = PhgTypeKind.Unit) ||
                         (ws.ArgLocalScratch.[argBase + 1] >= 0 && byte (a.Nodes.[ws.ArgLocalScratch.[argBase + 1]].Header &&& 0xFF) = NodeKind.ExprUnit))
                    let effectiveCnt = if isZeroArgUnit then 0 else callArgCnt
                    let marshaledSsas = Array.zeroCreate<int> effectiveCnt
                    let marshaledKinds = Array.zeroCreate<byte> effectiveCnt
                    let mutable curFunTy = innerFunTy
                    for j = 0 to effectiveCnt - 1 do
                        let aSsa = ws.ArgSsaScratch.[argBase + 1 + j]
                        let aK = ws.ArgKindScratch.[argBase + 1 + j]
                        let aLoc = ws.ArgLocalScratch.[argBase + 1 + j]
                        let aTy =
                            if curFunTy >= 0 && ts.Kinds.[curFunTy] = PhgTypeKind.Fun then
                                let pt = ts.Find(ts.Data0.[curFunTy])
                                curFunTy <- ts.Find(ts.Data1.[curFunTy])
                                pt
                            elif aLoc >= 0 && aLoc < a.NodeCount then ts.Find(rev.NodeType.[baseId + aLoc])
                            else -1
                        let aTk = if aTy >= 0 then ts.Kinds.[aTy] else PhgTypeKind.Unknown
                        let targetK =
                            if aTk = PhgTypeKind.Option || aTk = PhgTypeKind.String || aTk = PhgTypeKind.CHandle || aTk = PhgTypeKind.FnPtr || aK >= MlirValKind.MemRefI8 then
                                MlirValKind.Index
                            else aK
                        marshaledKinds.[j] <- targetK
                        marshaledSsas.[j] <- this.EmitExternArgMarshal(indent, aSsa, aK, aTy, targetK)
                    if isZeroArgUnit && curFunTy >= 0 && ts.Kinds.[curFunTy] = PhgTypeKind.Fun then
                        curFunTy <- ts.Find(ts.Data1.[curFunTy])
                    let retTy = if curFunTy >= 0 && curFunTy <> innerFunTy then curFunTy else ts.Find(rev.NodeType.[g])
                    let retTk = if retTy >= 0 then ts.Kinds.[retTy] else PhgTypeKind.Unknown
                    if extSym = "malloc" && effectiveCnt = 1 then
                        usesRefBoxing <- true
                        let szIdx = this.Coerce(indent, marshaledSsas.[0], marshaledKinds.[0], MlirValKind.Index)
                        let rawBuf = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(rawBuf); w.WriteAscii(" = memref.alloc("); w.WriteSsa(szIdx); w.WriteAscii(") : memref<?xi8>\n")
                        let hid = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(hid); w.WriteAscii(" = func.call @__phg_box_ref("); w.WriteSsa(rawBuf); w.WriteAscii(") : (memref<?xi8>) -> i64\n")
                        let hidIdx = this.Coerce(indent, hid, MlirValKind.I64, MlirValKind.Index)
                        let someB = this.EmitOptionAlloc(indent, true, hidIdx, MlirValKind.Index)
                        struct (someB, MlirValKind.MemRefI8)
                    elif extSym = "free" && effectiveCnt = 1 then
                        usesRefBoxing <- true
                        let hIdx = marshaledSsas.[0]
                        let zIdx = this.EmitZeroValue(indent, MlirValKind.Index)
                        let isNonNull = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(isNonNull); w.WriteAscii(" = arith.cmpi ne, "); w.WriteSsa(hIdx); w.WriteAscii(", "); w.WriteSsa(zIdx); w.WriteAscii(" : index\n")
                        w.WriteIndent(indent); w.WriteAscii("scf.if "); w.WriteSsa(isNonNull); w.WriteAscii(" {\n")
                        let h64 = this.Coerce(indent + 1, hIdx, MlirValKind.Index, MlirValKind.I64)
                        let rawBuf = this.FreshSsa()
                        w.WriteIndent(indent + 1); w.WriteSsa(rawBuf); w.WriteAscii(" = func.call @__phg_unbox_ref("); w.WriteSsa(h64); w.WriteAscii(") : (i64) -> memref<?xi8>\n")
                        w.WriteIndent(indent + 1); w.WriteAscii("memref.dealloc "); w.WriteSsa(rawBuf); w.WriteAscii(" : memref<?xi8>\n")
                        w.WriteIndent(indent); w.WriteAscii("}\n")
                        let u = this.EmitZeroValue(indent, MlirValKind.I32)
                        struct (u, MlirValKind.I32)
                    elif retTk = PhgTypeKind.Unit || retTk = PhgTypeKind.Void then
                        w.WriteIndent(indent); w.WriteAscii("func.call @"); w.WriteAscii(extSym); w.WriteByte('('B)
                        for j = 0 to effectiveCnt - 1 do
                            if j > 0 then w.WriteAscii(", ")
                            w.WriteSsa(marshaledSsas.[j])
                        w.WriteAscii(") : (")
                        for j = 0 to effectiveCnt - 1 do
                            if j > 0 then w.WriteAscii(", ")
                            writeValKind w marshaledKinds.[j]
                        w.WriteAscii(") -> ()\n")
                        let u = this.EmitZeroValue(indent, MlirValKind.I32)
                        struct (u, MlirValKind.I32)
                    elif retTk = PhgTypeKind.Option then
                        let rawPtr = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(rawPtr); w.WriteAscii(" = func.call @"); w.WriteAscii(extSym); w.WriteByte('('B)
                        for j = 0 to effectiveCnt - 1 do
                            if j > 0 then w.WriteAscii(", ")
                            w.WriteSsa(marshaledSsas.[j])
                        w.WriteAscii(") : (")
                        for j = 0 to effectiveCnt - 1 do
                            if j > 0 then w.WriteAscii(", ")
                            writeValKind w marshaledKinds.[j]
                        w.WriteAscii(") -> index\n")
                        let optRes = this.EmitIndexToOptionHandle(indent, rawPtr)
                        struct (optRes, MlirValKind.MemRefI8)
                    else
                        let callRetK = nodeMlirK
                        let callS = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(callS); w.WriteAscii(" = func.call @"); w.WriteAscii(extSym); w.WriteByte('('B)
                        for j = 0 to effectiveCnt - 1 do
                            if j > 0 then w.WriteAscii(", ")
                            w.WriteSsa(marshaledSsas.[j])
                        w.WriteAscii(") : (")
                        for j = 0 to effectiveCnt - 1 do
                            if j > 0 then w.WriteAscii(", ")
                            writeValKind w marshaledKinds.[j]
                        w.WriteAscii(") -> "); writeValKind w callRetK; w.WriteByte('\n'B)
                        struct (callS, callRetK)
                | None when inlineTopFn >= 0 && inlineTopFn < sn && ws.FnIsTop.[inlineTopFn] = 1uy ->
                    // Direct call to statically known `FnPtr.ofFunction topFn`!
                    let pStart = ws.FnParamStart.[inlineTopFn]
                    let pCount = ws.FnParamCount.[inlineTopFn]
                    let retK = ws.FnRetKind.[inlineTopFn]
                    let callArgs = Array.zeroCreate<int> pCount
                    for j = 0 to pCount - 1 do
                        let pk = ws.FnParamKinds.[pStart + j]
                        callArgs.[j] <-
                            if j < cnt - 1 then this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1 + j], ws.ArgKindScratch.[argBase + 1 + j], pk)
                            else this.EmitZeroValue(indent, pk)
                    let resS = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(resS); w.WriteAscii(" = func.call ")
                    this.WriteBindingSymbol(inlineTopFn); w.WriteByte('('B)
                    for j = 0 to pCount - 1 do
                        if j > 0 then w.WriteAscii(", ")
                        w.WriteSsa(callArgs.[j])
                    w.WriteAscii(") : (")
                    for j = 0 to pCount - 1 do
                        if j > 0 then w.WriteAscii(", ")
                        writeValKind w ws.FnParamKinds.[pStart + j]
                    w.WriteAscii(") -> "); writeValKind w retK; w.WriteByte('\n'B)
                    struct (resS, retK)
                | None ->
                    // Dynamic `FnPtr` callback dispatch (e.g. `listener.Global` field holding `10000 + fi : i64`)
                    let fid64 = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.I64)
                    let callArity = cnt - 1
                    let resK = nodeMlirK
                    let mutable curRes = this.EmitZeroValue(indent, resK)
                    for fi = 0 to topFuncCount - 1 do
                        let bG = ws.TopFuncs.[fi]
                        if bG <> entryBindingG && ws.FnParamCount.[bG] = callArity then
                            let cFid = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(cFid); w.WriteAscii(" = arith.constant "); w.WriteInt(10000 + fi); w.WriteAscii(" : i64\n")
                            let isMatch = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(isMatch); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(fid64); w.WriteAscii(", "); w.WriteSsa(cFid); w.WriteAscii(" : i64\n")
                            let nextRes = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(nextRes); w.WriteAscii(" = scf.if "); w.WriteSsa(isMatch); w.WriteAscii(" -> ("); writeValKind w resK; w.WriteAscii(") {\n")
                            let pStart = ws.FnParamStart.[bG]
                            let callArgs = Array.zeroCreate<int> callArity
                            for j = 0 to callArity - 1 do
                                callArgs.[j] <- this.Coerce(indent + 1, ws.ArgSsaScratch.[argBase + 1 + j], ws.ArgKindScratch.[argBase + 1 + j], ws.FnParamKinds.[pStart + j])
                            let rCall = this.FreshSsa()
                            w.WriteIndent(indent + 1); w.WriteSsa(rCall); w.WriteAscii(" = func.call ")
                            this.WriteBindingSymbol(bG); w.WriteByte('('B)
                            for j = 0 to callArity - 1 do
                                if j > 0 then w.WriteAscii(", ")
                                w.WriteSsa(callArgs.[j])
                            w.WriteAscii(") : (")
                            for j = 0 to callArity - 1 do
                                if j > 0 then w.WriteAscii(", ")
                                writeValKind w ws.FnParamKinds.[pStart + j]
                            w.WriteAscii(") -> "); writeValKind w ws.FnRetKind.[bG]; w.WriteByte('\n'B)
                            let rCoerced = this.Coerce(indent + 1, rCall, ws.FnRetKind.[bG], resK)
                            w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(rCoerced); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                            w.WriteIndent(indent); w.WriteAscii("} else {\n")
                            w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(curRes); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                            w.WriteIndent(indent); w.WriteAscii("}\n")
                            curRes <- nextRes
                    struct (curRes, resK)
            elif qualCall = 90 && cnt = 1 then // NativeDefault.zeroed ()
                let z = this.EmitZeroValue(indent, nodeMlirK)
                struct (z, nodeMlirK)
            elif qualCall = 91 && cnt = 1 then // ReadOnlyView.ofString (zero-copy identity over memref<?xi8>!)
                struct (ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase])
            elif qualCall = 92 && cnt = 1 then // ReadOnlyView.ofArray (zero-copy for i8, octet-pack for int array)
                let srcS = ws.ArgSsaScratch.[argBase]
                let srcK = ws.ArgKindScratch.[argBase]
                if srcK = MlirValKind.MemRefI8 then
                    struct (srcS, MlirValKind.MemRefI8)
                elif srcK > MlirValKind.MemRefI8 then
                    let c0 = this.EmitZeroValue(indent, MlirValKind.Index)
                    let c1 = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : index\n")
                    let lenIdx = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(lenIdx); w.WriteAscii(" = memref.dim "); w.WriteSsa(srcS); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : "); writeValKind w srcK; w.WriteByte('\n'B)
                    let dst = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(dst); w.WriteAscii(" = memref.alloc("); w.WriteSsa(lenIdx); w.WriteAscii(") : memref<?xi8>\n")
                    let iv = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteAscii("scf.for "); w.WriteSsa(iv); w.WriteAscii(" = "); w.WriteSsa(c0); w.WriteAscii(" to "); w.WriteSsa(lenIdx); w.WriteAscii(" step "); w.WriteSsa(c1); w.WriteAscii(" {\n")
                    let elemK = elemKindOfMemRef srcK
                    let ev = this.FreshSsa()
                    w.WriteIndent(indent + 1); w.WriteSsa(ev); w.WriteAscii(" = memref.load "); w.WriteSsa(srcS); w.WriteByte('['B); w.WriteSsa(iv); w.WriteAscii("] : "); writeValKind w srcK; w.WriteByte('\n'B)
                    let b8 = this.Coerce(indent + 1, ev, elemK, MlirValKind.I8)
                    w.WriteIndent(indent + 1); w.WriteAscii("memref.store "); w.WriteSsa(b8); w.WriteAscii(", "); w.WriteSsa(dst); w.WriteByte('['B); w.WriteSsa(iv); w.WriteAscii("] : memref<?xi8>\n")
                    w.WriteIndent(indent); w.WriteAscii("}\n")
                    struct (dst, MlirValKind.MemRefI8)
                else
                    struct (srcS, srcK)
            elif qualCall = 93 && cnt = 1 then // ReadOnlyView.length view -> int
                let vS = ws.ArgSsaScratch.[argBase]
                let vK = ws.ArgKindScratch.[argBase]
                if vK >= MlirValKind.MemRefI8 then
                    let c0 = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(c0); w.WriteAscii(" = arith.constant 0 : index\n")
                    let dimS = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(dimS); w.WriteAscii(" = memref.dim "); w.WriteSsa(vS); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : "); writeValKind w vK; w.WriteByte('\n'B)
                    let r = this.Coerce(indent, dimS, MlirValKind.Index, regKind)
                    struct (r, regKind)
                else
                    let z = this.EmitZeroValue(indent, regKind)
                    struct (z, regKind)
            elif qualCall = 94 && cnt = 2 then // ReadOnlyView.get / ReadOnlyView.item view idx (unsigned octet load -> i8/int [0..255])
                let vS = ws.ArgSsaScratch.[argBase]
                let vK = ws.ArgKindScratch.[argBase]
                let idxS = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.Index, isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase + 1]))
                let elemK = elemKindOfMemRef vK
                if vK >= MlirValKind.MemRefI8 then
                    let ld = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(ld); w.WriteAscii(" = memref.load "); w.WriteSsa(vS); w.WriteByte('['B); w.WriteSsa(idxS); w.WriteAscii("] : "); writeValKind w vK; w.WriteByte('\n'B)
                    if elemK = MlirValKind.I8 && isIntKind nodeMlirK && nodeMlirK <> MlirValKind.I8 then
                        let ext = this.CoerceSigned(indent, ld, MlirValKind.I8, nodeMlirK, true)
                        struct (ext, nodeMlirK)
                    else
                        struct (ld, elemK)
                else
                    let z = this.EmitZeroValue(indent, nodeMlirK)
                    struct (z, nodeMlirK)
            elif qualCall = 95 && cnt = 3 then // ReadOnlyView.slice view start len -> zero-copy bounded memref.subview
                let vS = ws.ArgSsaScratch.[argBase]
                let vK = ws.ArgKindScratch.[argBase]
                let startIdx = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.Index, isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase + 1]))
                let lenIdx = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + 2], ws.ArgKindScratch.[argBase + 2], MlirValKind.Index, isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase + 2]))
                if vK >= MlirValKind.MemRefI8 then
                    let elemK = elemKindOfMemRef vK
                    let sv = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(sv); w.WriteAscii(" = memref.subview "); w.WriteSsa(vS)
                    w.WriteAscii("["); w.WriteSsa(startIdx); w.WriteAscii("]["); w.WriteSsa(lenIdx); w.WriteAscii("][1] : ")
                    writeValKind w vK; w.WriteAscii(" to memref<?x"); writeValKind w elemK; w.WriteAscii(", strided<[1], offset: ?>>\n")
                    let dst = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(dst); w.WriteAscii(" = memref.cast "); w.WriteSsa(sv)
                    w.WriteAscii(" : memref<?x"); writeValKind w elemK; w.WriteAscii(", strided<[1], offset: ?>> to "); writeValKind w vK; w.WriteByte('\n'B)
                    struct (dst, vK)
                else
                    struct (vS, vK)
            // --- Phase 2: View<'T>, Arena<'T> & Packed Clifford Multivector Intrinsics (`180..214`) ---
            elif (qualCall = 180 || qualCall = 181) && cnt = 1 then
                // View.ofArray / View.asReadOnly / View.asWriteOnly / View.asReadWrite: zero-copy identity!
                struct (ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase])
            elif qualCall = 182 && cnt = 1 then // View.length v
                let vS = ws.ArgSsaScratch.[argBase]
                let vK = ws.ArgKindScratch.[argBase]
                if vK >= MlirValKind.MemRefI8 then
                    let c0 = this.EmitZeroValue(indent, MlirValKind.Index)
                    let dimS = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(dimS); w.WriteAscii(" = memref.dim "); w.WriteSsa(vS); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : "); writeValKind w vK; w.WriteByte('\n'B)
                    let r = this.Coerce(indent, dimS, MlirValKind.Index, regKind)
                    struct (r, regKind)
                else
                    let z = this.EmitZeroValue(indent, regKind)
                    struct (z, regKind)
            elif qualCall = 183 && cnt = 2 then // View.get / View.item v idx
                let vS = ws.ArgSsaScratch.[argBase]
                let vK = ws.ArgKindScratch.[argBase]
                let idxG = baseId + ws.ArgLocalScratch.[argBase + 1]
                let idxS = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.Index, isUnsignedNode ts rev idxG)
                this.EmitArrayRead(g, baseId + ws.ArgLocalScratch.[argBase], indent, vS, vK, idxS, nodeMlirK)
            elif qualCall = 184 && cnt = 3 then // View.set v idx val
                let vS = ws.ArgSsaScratch.[argBase]
                let vK = ws.ArgKindScratch.[argBase]
                let idxG = baseId + ws.ArgLocalScratch.[argBase + 1]
                let valG = baseId + ws.ArgLocalScratch.[argBase + 2]
                let idxS = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.Index, isUnsignedNode ts rev idxG)
                if vK >= MlirValKind.MemRefI8 then
                    let elemK = elemKindOfMemRef vK
                    let vc = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + 2], ws.ArgKindScratch.[argBase + 2], elemK, isUnsignedNode ts rev valG)
                    w.WriteIndent(indent); w.WriteAscii("memref.store "); w.WriteSsa(vc); w.WriteAscii(", "); w.WriteSsa(vS); w.WriteByte('['B); w.WriteSsa(idxS); w.WriteAscii("] : "); writeValKind w vK; w.WriteByte('\n'B)
                let u = this.EmitZeroValue(indent, MlirValKind.I32)
                struct (u, MlirValKind.I32)
            elif qualCall = 185 && cnt = 3 then // View.slice v start len -> zero-copy memref.subview
                let vS = ws.ArgSsaScratch.[argBase]
                let vK = ws.ArgKindScratch.[argBase]
                let startIdx = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.Index, isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase + 1]))
                let lenIdx = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + 2], ws.ArgKindScratch.[argBase + 2], MlirValKind.Index, isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase + 2]))
                if vK >= MlirValKind.MemRefI8 then
                    let elemK = elemKindOfMemRef vK
                    let sv = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(sv); w.WriteAscii(" = memref.subview "); w.WriteSsa(vS)
                    w.WriteAscii("["); w.WriteSsa(startIdx); w.WriteAscii("]["); w.WriteSsa(lenIdx); w.WriteAscii("][1] : ")
                    writeValKind w vK; w.WriteAscii(" to memref<?x"); writeValKind w elemK; w.WriteAscii(", strided<[1], offset: ?>>\n")
                    let dst = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(dst); w.WriteAscii(" = memref.cast "); w.WriteSsa(sv)
                    w.WriteAscii(" : memref<?x"); writeValKind w elemK; w.WriteAscii(", strided<[1], offset: ?>> to "); writeValKind w vK; w.WriteByte('\n'B)
                    struct (dst, vK)
                else struct (vS, vK)
            elif qualCall = 190 && cnt = 1 then // Arena.fromArray arr -> `{ base, cap, pos=0 }`
                let arrS = ws.ArgSsaScratch.[argBase]
                let arrK = ws.ArgKindScratch.[argBase]
                let posSlot = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(posSlot); w.WriteAscii(" = memref.alloca() : memref<index>\n")
                let c0 = this.EmitZeroValue(indent, MlirValKind.Index)
                w.WriteIndent(indent); w.WriteAscii("memref.store "); w.WriteSsa(c0); w.WriteAscii(", "); w.WriteSsa(posSlot); w.WriteAscii("[] : memref<index>\n")
                arenaPosSsa.[g] <- posSlot
                struct (arrS, arrK)
            elif (qualCall = 191 && cnt = 2) || (qualCall = 192 && cnt = 3) then // Arena.alloc &a n / Arena.allocAligned &a n align
                let arrS = ws.ArgSsaScratch.[argBase]
                let arrK = ws.ArgKindScratch.[argBase]
                let arArgG = baseId + ws.ArgLocalScratch.[argBase]
                let posSlot = this.ResolveArenaPosSsa(arArgG)
                let cntIdx = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.Index, isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase + 1]))
                if arrK >= MlirValKind.MemRefI8 && posSlot >= 0 then
                    let elemK = elemKindOfMemRef arrK
                    let curPos = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(curPos); w.WriteAscii(" = memref.load "); w.WriteSsa(posSlot); w.WriteAscii("[] : memref<index>\n")
                    let startPos =
                        if qualCall = 192 then
                            let alIdx = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + 2], ws.ArgKindScratch.[argBase + 2], MlirValKind.Index, isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase + 2]))
                            let c1 = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : index\n")
                            let alM1 = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(alM1); w.WriteAscii(" = arith.subi "); w.WriteSsa(alIdx); w.WriteAscii(", "); w.WriteSsa(c1); w.WriteAscii(" : index\n")
                            let pPlus = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(pPlus); w.WriteAscii(" = arith.addi "); w.WriteSsa(curPos); w.WriteAscii(", "); w.WriteSsa(alM1); w.WriteAscii(" : index\n")
                            let q = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(q); w.WriteAscii(" = arith.divui "); w.WriteSsa(pPlus); w.WriteAscii(", "); w.WriteSsa(alIdx); w.WriteAscii(" : index\n")
                            let aligned = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(aligned); w.WriteAscii(" = arith.muli "); w.WriteSsa(q); w.WriteAscii(", "); w.WriteSsa(alIdx); w.WriteAscii(" : index\n")
                            aligned
                        else curPos
                    let nextPos = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(nextPos); w.WriteAscii(" = arith.addi "); w.WriteSsa(startPos); w.WriteAscii(", "); w.WriteSsa(cntIdx); w.WriteAscii(" : index\n")
                    let c0 = this.EmitZeroValue(indent, MlirValKind.Index)
                    let capIdx = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(capIdx); w.WriteAscii(" = memref.dim "); w.WriteSsa(arrS); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : "); writeValKind w arrK; w.WriteByte('\n'B)
                    let inBnd = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(inBnd); w.WriteAscii(" = arith.cmpi ule, "); w.WriteSsa(nextPos); w.WriteAscii(", "); w.WriteSsa(capIdx); w.WriteAscii(" : index\n")
                    w.WriteIndent(indent); w.WriteAscii("cf.assert "); w.WriteSsa(inBnd); w.WriteAscii(", \"arena capacity exceeded\"\n")
                    w.WriteIndent(indent); w.WriteAscii("memref.store "); w.WriteSsa(nextPos); w.WriteAscii(", "); w.WriteSsa(posSlot); w.WriteAscii("[] : memref<index>\n")
                    let sv = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(sv); w.WriteAscii(" = memref.subview "); w.WriteSsa(arrS)
                    w.WriteAscii("["); w.WriteSsa(startPos); w.WriteAscii("]["); w.WriteSsa(cntIdx); w.WriteAscii("][1] : ")
                    writeValKind w arrK; w.WriteAscii(" to memref<?x"); writeValKind w elemK; w.WriteAscii(", strided<[1], offset: ?>>\n")
                    let dst = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(dst); w.WriteAscii(" = memref.cast "); w.WriteSsa(sv)
                    w.WriteAscii(" : memref<?x"); writeValKind w elemK; w.WriteAscii(", strided<[1], offset: ?>> to "); writeValKind w arrK; w.WriteByte('\n'B)
                    struct (dst, arrK)
                else struct (arrS, arrK)
            elif qualCall = 193 && cnt = 1 then // Arena.remaining a -> int
                let arrS = ws.ArgSsaScratch.[argBase]
                let arrK = ws.ArgKindScratch.[argBase]
                let posSlot = this.ResolveArenaPosSsa(baseId + ws.ArgLocalScratch.[argBase])
                if arrK >= MlirValKind.MemRefI8 && posSlot >= 0 then
                    let c0 = this.EmitZeroValue(indent, MlirValKind.Index)
                    let capIdx = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(capIdx); w.WriteAscii(" = memref.dim "); w.WriteSsa(arrS); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : "); writeValKind w arrK; w.WriteByte('\n'B)
                    let curPos = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(curPos); w.WriteAscii(" = memref.load "); w.WriteSsa(posSlot); w.WriteAscii("[] : memref<index>\n")
                    let rem = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(rem); w.WriteAscii(" = arith.subi "); w.WriteSsa(capIdx); w.WriteAscii(", "); w.WriteSsa(curPos); w.WriteAscii(" : index\n")
                    let r = this.Coerce(indent, rem, MlirValKind.Index, regKind)
                    struct (r, regKind)
                else
                    let z = this.EmitZeroValue(indent, regKind)
                    struct (z, regKind)
            elif qualCall = 194 && cnt = 1 then // Arena.reset &a -> unit
                let posSlot = this.ResolveArenaPosSsa(baseId + ws.ArgLocalScratch.[argBase])
                if posSlot >= 0 then
                    let c0 = this.EmitZeroValue(indent, MlirValKind.Index)
                    w.WriteIndent(indent); w.WriteAscii("memref.store "); w.WriteSsa(c0); w.WriteAscii(", "); w.WriteSsa(posSlot); w.WriteAscii("[] : memref<index>\n")
                let u = this.EmitZeroValue(indent, MlirValKind.I32)
                struct (u, MlirValKind.I32)
            elif (qualCall = 200 && cnt = 1) || (qualCall = 201 && cnt = 2) then // Clifford.scalar / Clifford.basis -> packed 1-slot memref<?xf64>
                let valIdx = if qualCall = 200 then argBase else argBase + 1
                let fv = this.Coerce(indent, ws.ArgSsaScratch.[valIdx], ws.ArgKindScratch.[valIdx], MlirValKind.F64)
                let dst = this.EmitPackedMvAlloc(indent, 1)
                let c0 = this.EmitZeroValue(indent, MlirValKind.Index)
                w.WriteIndent(indent); w.WriteAscii("memref.store "); w.WriteSsa(fv); w.WriteAscii(", "); w.WriteSsa(dst); w.WriteByte('['B); w.WriteSsa(c0); w.WriteAscii("] : memref<?xf64>\n")
                struct (dst, MlirValKind.MemRefF64)
            elif (qualCall = 202 || qualCall = 203) && cnt = 2 then // Clifford.add / Clifford.sub
                let aG = baseId + ws.ArgLocalScratch.[argBase]
                let bG = baseId + ws.ArgLocalScratch.[argBase + 1]
                let betaA = if aG < rev.Grades.NodeCount then rev.Grades.NodeSupport.[aG] else 1UL
                let betaB = if bG < rev.Grades.NodeCount then rev.Grades.NodeSupport.[bG] else 1UL
                let betaO = if g < rev.Grades.NodeCount && rev.Grades.NodeHasSupport.[g] <> 0uy then rev.Grades.NodeSupport.[g] else (betaA ||| betaB)
                let dst = this.EmitPackedMvAddSub(indent, ws.ArgSsaScratch.[argBase], betaA, ws.ArgSsaScratch.[argBase + 1], betaB, betaO, (qualCall = 203))
                struct (dst, MlirValKind.MemRefF64)
            elif (qualCall >= 204 && qualCall <= 207) && cnt = 2 then // Clifford.gp / outer / inner / regressive
                let aG = baseId + ws.ArgLocalScratch.[argBase]
                let bG = baseId + ws.ArgLocalScratch.[argBase + 1]
                let algId = if g < rev.Grades.NodeCount then int rev.Grades.NodeAlgId.[g] else 0
                let betaA = if aG < rev.Grades.NodeCount then rev.Grades.NodeSupport.[aG] else 1UL
                let betaB = if bG < rev.Grades.NodeCount then rev.Grades.NodeSupport.[bG] else 1UL
                let betaO = if g < rev.Grades.NodeCount && rev.Grades.NodeHasSupport.[g] <> 0uy then rev.Grades.NodeSupport.[g] else 0UL
                let dst = this.EmitPackedMvProduct(indent, algId, ws.ArgSsaScratch.[argBase], betaA, ws.ArgSsaScratch.[argBase + 1], betaB, betaO, qualCall - 204)
                struct (dst, MlirValKind.MemRefF64)
            elif (qualCall = 208 || qualCall = 209) && cnt = 1 then // Clifford.rev / Clifford.involute
                let aG = baseId + ws.ArgLocalScratch.[argBase]
                let aS = ws.ArgSsaScratch.[argBase]
                let betaA = if aG < rev.Grades.NodeCount then rev.Grades.NodeSupport.[aG] else 1UL
                let nA = PhgGradeMath.popcount64 betaA
                let dst = this.EmitPackedMvAlloc(indent, nA)
                for blade = 0 to 63 do
                    if ((betaA >>> blade) &&& 1UL) <> 0UL then
                        let sl = PhgGradeMath.packedSlotOf betaA blade
                        let gr = PhgGradeMath.popcount32 (uint32 blade)
                        let neg = if qualCall = 208 then ((gr * (gr - 1) / 2) &&& 1) <> 0 else (gr &&& 1) <> 0
                        let idx = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(idx); w.WriteAscii(" = arith.constant "); w.WriteInt(sl); w.WriteAscii(" : index\n")
                        let lv = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(lv); w.WriteAscii(" = memref.load "); w.WriteSsa(aS); w.WriteByte('['B); w.WriteSsa(idx); w.WriteAscii("] : memref<?xf64>\n")
                        let rv =
                            if neg then
                                let ng = this.FreshSsa()
                                w.WriteIndent(indent); w.WriteSsa(ng); w.WriteAscii(" = arith.negf "); w.WriteSsa(lv); w.WriteAscii(" : f64\n")
                                ng
                            else lv
                        w.WriteIndent(indent); w.WriteAscii("memref.store "); w.WriteSsa(rv); w.WriteAscii(", "); w.WriteSsa(dst); w.WriteByte('['B); w.WriteSsa(idx); w.WriteAscii("] : memref<?xf64>\n")
                struct (dst, MlirValKind.MemRefF64)
            elif qualCall = 210 && cnt = 1 then // Clifford.dual
                let aG = baseId + ws.ArgLocalScratch.[argBase]
                let aS = ws.ArgSsaScratch.[argBase]
                let algId = if aG < rev.Grades.NodeCount then int rev.Grades.NodeAlgId.[aG] else 0
                let betaA = if aG < rev.Grades.NodeCount then rev.Grades.NodeSupport.[aG] else 1UL
                let betaO = if g < rev.Grades.NodeCount then rev.Grades.NodeSupport.[g] else betaA
                let full = if algId >= 0 && algId < rev.Grades.AlgebraCount then rev.Grades.Algebras.[algId].BladeCount - 1 else 7
                let dst = this.EmitPackedMvAlloc(indent, PhgGradeMath.popcount64 betaO)
                for blade = 0 to full do
                    if ((betaA >>> blade) &&& 1UL) <> 0UL then
                        let sA = PhgGradeMath.packedSlotOf betaA blade
                        let sO = PhgGradeMath.packedSlotOf betaO (full ^^^ blade)
                        if sO >= 0 then
                            let ia = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(ia); w.WriteAscii(" = arith.constant "); w.WriteInt(sA); w.WriteAscii(" : index\n")
                            let lv = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(lv); w.WriteAscii(" = memref.load "); w.WriteSsa(aS); w.WriteByte('['B); w.WriteSsa(ia); w.WriteAscii("] : memref<?xf64>\n")
                            let io = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(io); w.WriteAscii(" = arith.constant "); w.WriteInt(sO); w.WriteAscii(" : index\n")
                            w.WriteIndent(indent); w.WriteAscii("memref.store "); w.WriteSsa(lv); w.WriteAscii(", "); w.WriteSsa(dst); w.WriteByte('['B); w.WriteSsa(io); w.WriteAscii("] : memref<?xf64>\n")
                struct (dst, MlirValKind.MemRefF64)
            elif qualCall = 211 && cnt = 2 then // Clifford.scale s a
                let sc = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.F64)
                let aG = baseId + ws.ArgLocalScratch.[argBase + 1]
                let aS = ws.ArgSsaScratch.[argBase + 1]
                let betaA = if aG < rev.Grades.NodeCount then rev.Grades.NodeSupport.[aG] else 1UL
                let nA = PhgGradeMath.popcount64 betaA
                let dst = this.EmitPackedMvAlloc(indent, nA)
                for s = 0 to nA - 1 do
                    let idx = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(idx); w.WriteAscii(" = arith.constant "); w.WriteInt(s); w.WriteAscii(" : index\n")
                    let lv = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(lv); w.WriteAscii(" = memref.load "); w.WriteSsa(aS); w.WriteByte('['B); w.WriteSsa(idx); w.WriteAscii("] : memref<?xf64>\n")
                    let mv = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(mv); w.WriteAscii(" = arith.mulf "); w.WriteSsa(sc); w.WriteAscii(", "); w.WriteSsa(lv); w.WriteAscii(" : f64\n")
                    w.WriteIndent(indent); w.WriteAscii("memref.store "); w.WriteSsa(mv); w.WriteAscii(", "); w.WriteSsa(dst); w.WriteByte('['B); w.WriteSsa(idx); w.WriteAscii("] : memref<?xf64>\n")
                struct (dst, MlirValKind.MemRefF64)
            elif qualCall = 212 && cnt = 2 then // Clifford.grade k a -> packed projection
                let aG = baseId + ws.ArgLocalScratch.[argBase + 1]
                let aS = ws.ArgSsaScratch.[argBase + 1]
                let betaA = if aG < rev.Grades.NodeCount then rev.Grades.NodeSupport.[aG] else 1UL
                let betaO = if g < rev.Grades.NodeCount then rev.Grades.NodeSupport.[g] else 0UL
                let outN = PhgGradeMath.popcount64 betaO
                let dst = this.EmitPackedMvAlloc(indent, outN)
                if outN = 0 then
                    let z = this.EmitZeroValue(indent, MlirValKind.F64)
                    let c0 = this.EmitZeroValue(indent, MlirValKind.Index)
                    w.WriteIndent(indent); w.WriteAscii("memref.store "); w.WriteSsa(z); w.WriteAscii(", "); w.WriteSsa(dst); w.WriteByte('['B); w.WriteSsa(c0); w.WriteAscii("] : memref<?xf64>\n")
                else
                    for blade = 0 to 63 do
                        if ((betaO >>> blade) &&& 1UL) <> 0UL then
                            let sA = PhgGradeMath.packedSlotOf betaA blade
                            let sO = PhgGradeMath.packedSlotOf betaO blade
                            let ia = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(ia); w.WriteAscii(" = arith.constant "); w.WriteInt(sA); w.WriteAscii(" : index\n")
                            let lv = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(lv); w.WriteAscii(" = memref.load "); w.WriteSsa(aS); w.WriteByte('['B); w.WriteSsa(ia); w.WriteAscii("] : memref<?xf64>\n")
                            let io = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(io); w.WriteAscii(" = arith.constant "); w.WriteInt(sO); w.WriteAscii(" : index\n")
                            w.WriteIndent(indent); w.WriteAscii("memref.store "); w.WriteSsa(lv); w.WriteAscii(", "); w.WriteSsa(dst); w.WriteByte('['B); w.WriteSsa(io); w.WriteAscii("] : memref<?xf64>\n")
                struct (dst, MlirValKind.MemRefF64)
            elif qualCall = 213 && cnt = 2 then // Clifford.coeff blade a -> f64 (0.0 at compile time if blade not in beta!)
                let bladeG = baseId + ws.ArgLocalScratch.[argBase]
                let aG = baseId + ws.ArgLocalScratch.[argBase + 1]
                let aS = ws.ArgSsaScratch.[argBase + 1]
                let betaA = if aG < rev.Grades.NodeCount then rev.Grades.NodeSupport.[aG] else 0UL
                let bladeIdx = if bladeG < sn && Bitset.test rev.RangeValid bladeG then int rev.RangeMin.[bladeG] else -1
                let slot = PhgGradeMath.packedSlotOf betaA bladeIdx
                if slot >= 0 then
                    let idx = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(idx); w.WriteAscii(" = arith.constant "); w.WriteInt(slot); w.WriteAscii(" : index\n")
                    let lv = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(lv); w.WriteAscii(" = memref.load "); w.WriteSsa(aS); w.WriteByte('['B); w.WriteSsa(idx); w.WriteAscii("] : memref<?xf64>\n")
                    struct (lv, MlirValKind.F64)
                else
                    let z = this.EmitZeroValue(indent, MlirValKind.F64)
                    struct (z, MlirValKind.F64)
            elif qualCall = 214 && cnt = 2 then // Clifford.expectSupport mask a -> zero-cost pass-through
                struct (ws.ArgSsaScratch.[argBase + 1], MlirValKind.MemRefF64)
            // --- Self-Hosting Substrate Intrinsics (`160..178`: Bits.*, String.*, Array.sub) ---
            elif qualCall = 160 && cnt = 1 then // Bits.float32ToInt32Bits : float -> int (f64 -> f32 -> bitcast i32 -> extui i64)
                let f32v = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.F32)
                let i32v = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(i32v); w.WriteAscii(" = arith.bitcast "); w.WriteSsa(f32v); w.WriteAscii(" : f32 to i32\n")
                let res = this.CoerceSigned(indent, i32v, MlirValKind.I32, regKind, true)
                struct (res, regKind)
            elif qualCall = 161 && cnt = 1 then // Bits.int32BitsToFloat32 : int -> float (i64 -> trunci i32 -> bitcast f32 -> extf f64)
                let i32v = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.I32)
                let f32v = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(f32v); w.WriteAscii(" = arith.bitcast "); w.WriteSsa(i32v); w.WriteAscii(" : i32 to f32\n")
                let f64v = this.Coerce(indent, f32v, MlirValKind.F32, MlirValKind.F64)
                struct (f64v, MlirValKind.F64)
            elif (qualCall = 162 || qualCall = 163) && cnt = 1 then
                let srcK, dstK =
                    if qualCall = 162 then MlirValKind.F64, MlirValKind.I64
                    else MlirValKind.I64, MlirValKind.F64
                let v = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], srcK)
                let dst = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(dst); w.WriteAscii(" = arith.bitcast "); w.WriteSsa(v)
                w.WriteAscii(" : "); writeValKind w srcK; w.WriteAscii(" to "); writeValKind w dstK; w.WriteByte('\n'B)
                struct (dst, dstK)
            elif (qualCall >= 172 && qualCall <= 178) && cnt = 2 then // Bits.{shr,div,rem,lt,le,gt,ge}Unsigned : int -> int -> int|bool
                let lUns = isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase])
                let rUns = isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase + 1])
                let lc = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.I64, lUns)
                let rc = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.I64, rUns)
                let dst = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(dst)
                match qualCall with
                | 172 -> w.WriteAscii(" = arith.shrui "); w.WriteSsa(lc); w.WriteAscii(", "); w.WriteSsa(rc); w.WriteAscii(" : i64\n"); struct (dst, MlirValKind.I64)
                | 173 -> w.WriteAscii(" = arith.divui "); w.WriteSsa(lc); w.WriteAscii(", "); w.WriteSsa(rc); w.WriteAscii(" : i64\n"); struct (dst, MlirValKind.I64)
                | 174 -> w.WriteAscii(" = arith.remui "); w.WriteSsa(lc); w.WriteAscii(", "); w.WriteSsa(rc); w.WriteAscii(" : i64\n"); struct (dst, MlirValKind.I64)
                | 175 -> w.WriteAscii(" = arith.cmpi ult, "); w.WriteSsa(lc); w.WriteAscii(", "); w.WriteSsa(rc); w.WriteAscii(" : i64\n"); struct (dst, MlirValKind.I1)
                | 176 -> w.WriteAscii(" = arith.cmpi ule, "); w.WriteSsa(lc); w.WriteAscii(", "); w.WriteSsa(rc); w.WriteAscii(" : i64\n"); struct (dst, MlirValKind.I1)
                | 177 -> w.WriteAscii(" = arith.cmpi ugt, "); w.WriteSsa(lc); w.WriteAscii(", "); w.WriteSsa(rc); w.WriteAscii(" : i64\n"); struct (dst, MlirValKind.I1)
                | _   -> w.WriteAscii(" = arith.cmpi uge, "); w.WriteSsa(lc); w.WriteAscii(", "); w.WriteSsa(rc); w.WriteAscii(" : i64\n"); struct (dst, MlirValKind.I1)
            elif qualCall = 164 && cnt = 1 then // String.toBytes : string -> int array (zero-copy memref<?xi8> when settled to i8, else extui unpack)
                let sBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let dstArrK = if nodeMlirK >= MlirValKind.MemRefI8 then nodeMlirK else MlirValKind.MemRefI64
                if dstArrK = MlirValKind.MemRefI8 then
                    struct (sBuf, MlirValKind.MemRefI8)
                else
                    let dstElemK = elemKindOfMemRef dstArrK
                    let c0 = this.EmitZeroValue(indent, MlirValKind.Index)
                    let c1 = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : index\n")
                    let lenIdx = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(lenIdx); w.WriteAscii(" = memref.dim "); w.WriteSsa(sBuf); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : memref<?xi8>\n")
                    let dst = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(dst); w.WriteAscii(" = memref.alloc("); w.WriteSsa(lenIdx); w.WriteAscii(") : "); writeValKind w dstArrK; w.WriteByte('\n'B)
                    let iv = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteAscii("scf.for "); w.WriteSsa(iv); w.WriteAscii(" = "); w.WriteSsa(c0); w.WriteAscii(" to "); w.WriteSsa(lenIdx); w.WriteAscii(" step "); w.WriteSsa(c1); w.WriteAscii(" {\n")
                    let b8 = this.FreshSsa()
                    w.WriteIndent(indent + 1); w.WriteSsa(b8); w.WriteAscii(" = memref.load "); w.WriteSsa(sBuf); w.WriteByte('['B); w.WriteSsa(iv); w.WriteAscii("] : memref<?xi8>\n")
                    let ev = this.CoerceSigned(indent + 1, b8, MlirValKind.I8, dstElemK, true)
                    w.WriteIndent(indent + 1); w.WriteAscii("memref.store "); w.WriteSsa(ev); w.WriteAscii(", "); w.WriteSsa(dst); w.WriteByte('['B); w.WriteSsa(iv); w.WriteAscii("] : "); writeValKind w dstArrK; w.WriteByte('\n'B)
                    w.WriteIndent(indent); w.WriteAscii("}\n")
                    struct (dst, dstArrK)
            elif qualCall = 165 && cnt = 1 then // String.fromBytes (zero-copy for i8 array, element-trunc copy for wider int[])
                let srcS = ws.ArgSsaScratch.[argBase]
                let srcK = ws.ArgKindScratch.[argBase]
                if srcK = MlirValKind.MemRefI8 then
                    struct (srcS, MlirValKind.MemRefI8)
                elif srcK > MlirValKind.MemRefI8 then
                    let c0 = this.EmitZeroValue(indent, MlirValKind.Index)
                    let c1 = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : index\n")
                    let lenIdx = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(lenIdx); w.WriteAscii(" = memref.dim "); w.WriteSsa(srcS); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : "); writeValKind w srcK; w.WriteByte('\n'B)
                    let dst = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(dst); w.WriteAscii(" = memref.alloc("); w.WriteSsa(lenIdx); w.WriteAscii(") : memref<?xi8>\n")
                    let iv = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteAscii("scf.for "); w.WriteSsa(iv); w.WriteAscii(" = "); w.WriteSsa(c0); w.WriteAscii(" to "); w.WriteSsa(lenIdx); w.WriteAscii(" step "); w.WriteSsa(c1); w.WriteAscii(" {\n")
                    let elemK = elemKindOfMemRef srcK
                    let ev = this.FreshSsa()
                    w.WriteIndent(indent + 1); w.WriteSsa(ev); w.WriteAscii(" = memref.load "); w.WriteSsa(srcS); w.WriteByte('['B); w.WriteSsa(iv); w.WriteAscii("] : "); writeValKind w srcK; w.WriteByte('\n'B)
                    let b8 = this.Coerce(indent + 1, ev, elemK, MlirValKind.I8)
                    w.WriteIndent(indent + 1); w.WriteAscii("memref.store "); w.WriteSsa(b8); w.WriteAscii(", "); w.WriteSsa(dst); w.WriteByte('['B); w.WriteSsa(iv); w.WriteAscii("] : memref<?xi8>\n")
                    w.WriteIndent(indent); w.WriteAscii("}\n")
                    struct (dst, MlirValKind.MemRefI8)
                else
                    let buf = this.Coerce(indent, srcS, srcK, MlirValKind.MemRefI8)
                    struct (buf, MlirValKind.MemRefI8)
            elif qualCall = 166 && cnt = 3 then // String.substring s start len -> memref<?xi8>
                let sBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let startIdx = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.Index, isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase + 1]))
                let lenIdx = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + 2], ws.ArgKindScratch.[argBase + 2], MlirValKind.Index, isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase + 2]))
                let dst = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(dst); w.WriteAscii(" = memref.alloc("); w.WriteSsa(lenIdx); w.WriteAscii(") : memref<?xi8>\n")
                let c0 = this.EmitZeroValue(indent, MlirValKind.Index)
                let c1 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : index\n")
                let iv = this.FreshSsa()
                w.WriteIndent(indent); w.WriteAscii("scf.for "); w.WriteSsa(iv); w.WriteAscii(" = "); w.WriteSsa(c0); w.WriteAscii(" to "); w.WriteSsa(lenIdx); w.WriteAscii(" step "); w.WriteSsa(c1); w.WriteAscii(" {\n")
                let si = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(si); w.WriteAscii(" = arith.addi "); w.WriteSsa(startIdx); w.WriteAscii(", "); w.WriteSsa(iv); w.WriteAscii(" : index\n")
                let b = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(b); w.WriteAscii(" = memref.load "); w.WriteSsa(sBuf); w.WriteByte('['B); w.WriteSsa(si); w.WriteAscii("] : memref<?xi8>\n")
                w.WriteIndent(indent + 1); w.WriteAscii("memref.store "); w.WriteSsa(b); w.WriteAscii(", "); w.WriteSsa(dst); w.WriteByte('['B); w.WriteSsa(iv); w.WriteAscii("] : memref<?xi8>\n")
                w.WriteIndent(indent); w.WriteAscii("}\n")
                struct (dst, MlirValKind.MemRefI8)
            elif (qualCall = 167 || qualCall = 168) && cnt = 2 then // String.startsWith / String.endsWith prefixOrSuffix s -> bool
                let patBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let sBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let c0 = this.EmitZeroValue(indent, MlirValKind.Index)
                let c1 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : index\n")
                let pLen = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(pLen); w.WriteAscii(" = memref.dim "); w.WriteSsa(patBuf); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : memref<?xi8>\n")
                let sLen = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(sLen); w.WriteAscii(" = memref.dim "); w.WriteSsa(sBuf); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : memref<?xi8>\n")
                let fits = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(fits); w.WriteAscii(" = arith.cmpi ule, "); w.WriteSsa(pLen); w.WriteAscii(", "); w.WriteSsa(sLen); w.WriteAscii(" : index\n")
                let resS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(resS); w.WriteAscii(" = scf.if "); w.WriteSsa(fits); w.WriteAscii(" -> (i1) {\n")
                let baseOff =
                    if qualCall = 168 then
                        let d = this.FreshSsa()
                        w.WriteIndent(indent + 1); w.WriteSsa(d); w.WriteAscii(" = arith.subi "); w.WriteSsa(sLen); w.WriteAscii(", "); w.WriteSsa(pLen); w.WriteAscii(" : index\n")
                        d
                    else c0
                let cTrue = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(cTrue); w.WriteAscii(" = arith.constant true\n")
                let iv = this.FreshSsa()
                let acc = this.FreshSsa()
                let loopR = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(loopR); w.WriteAscii(" = scf.for "); w.WriteSsa(iv); w.WriteAscii(" = "); w.WriteSsa(c0); w.WriteAscii(" to "); w.WriteSsa(pLen); w.WriteAscii(" step "); w.WriteSsa(c1)
                w.WriteAscii(" iter_args("); w.WriteSsa(acc); w.WriteAscii(" = "); w.WriteSsa(cTrue); w.WriteAscii(") -> (i1) {\n")
                let si = this.FreshSsa()
                w.WriteIndent(indent + 2); w.WriteSsa(si); w.WriteAscii(" = arith.addi "); w.WriteSsa(baseOff); w.WriteAscii(", "); w.WriteSsa(iv); w.WriteAscii(" : index\n")
                let b1 = this.FreshSsa()
                w.WriteIndent(indent + 2); w.WriteSsa(b1); w.WriteAscii(" = memref.load "); w.WriteSsa(patBuf); w.WriteByte('['B); w.WriteSsa(iv); w.WriteAscii("] : memref<?xi8>\n")
                let b2 = this.FreshSsa()
                w.WriteIndent(indent + 2); w.WriteSsa(b2); w.WriteAscii(" = memref.load "); w.WriteSsa(sBuf); w.WriteByte('['B); w.WriteSsa(si); w.WriteAscii("] : memref<?xi8>\n")
                let eq = this.FreshSsa()
                w.WriteIndent(indent + 2); w.WriteSsa(eq); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(b1); w.WriteAscii(", "); w.WriteSsa(b2); w.WriteAscii(" : i8\n")
                let nxt = this.FreshSsa()
                w.WriteIndent(indent + 2); w.WriteSsa(nxt); w.WriteAscii(" = arith.andi "); w.WriteSsa(acc); w.WriteAscii(", "); w.WriteSsa(eq); w.WriteAscii(" : i1\n")
                w.WriteIndent(indent + 2); w.WriteAscii("scf.yield "); w.WriteSsa(nxt); w.WriteAscii(" : i1\n")
                w.WriteIndent(indent + 1); w.WriteAscii("}\n")
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(loopR); w.WriteAscii(" : i1\n")
                w.WriteIndent(indent); w.WriteAscii("} else {\n")
                let cFalse = this.EmitZeroValue(indent + 1, MlirValKind.I1)
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(cFalse); w.WriteAscii(" : i1\n")
                w.WriteIndent(indent); w.WriteAscii("}\n")
                struct (resS, MlirValKind.I1)
            elif qualCall = 169 && cnt = 2 then // String.indexOf s ch -> int (-1 if not found)
                let sBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let ch8 = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.I8)
                let c0 = this.EmitZeroValue(indent, MlirValKind.Index)
                let c1 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : index\n")
                let sLen = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(sLen); w.WriteAscii(" = memref.dim "); w.WriteSsa(sBuf); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : memref<?xi8>\n")
                let neg1 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(neg1); w.WriteAscii(" = arith.constant -1 : "); writeValKind w regKind; w.WriteByte('\n'B)
                let iv = this.FreshSsa()
                let acc = this.FreshSsa()
                let loopR = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(loopR); w.WriteAscii(" = scf.for "); w.WriteSsa(iv); w.WriteAscii(" = "); w.WriteSsa(c0); w.WriteAscii(" to "); w.WriteSsa(sLen); w.WriteAscii(" step "); w.WriteSsa(c1)
                w.WriteAscii(" iter_args("); w.WriteSsa(acc); w.WriteAscii(" = "); w.WriteSsa(neg1); w.WriteAscii(") -> ("); writeValKind w regKind; w.WriteAscii(") {\n")
                let z0 = this.EmitZeroValue(indent + 1, regKind)
                let notYet = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(notYet); w.WriteAscii(" = arith.cmpi slt, "); w.WriteSsa(acc); w.WriteAscii(", "); w.WriteSsa(z0); w.WriteAscii(" : "); writeValKind w regKind; w.WriteByte('\n'B)
                let b = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(b); w.WriteAscii(" = memref.load "); w.WriteSsa(sBuf); w.WriteByte('['B); w.WriteSsa(iv); w.WriteAscii("] : memref<?xi8>\n")
                let eq = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(eq); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(b); w.WriteAscii(", "); w.WriteSsa(ch8); w.WriteAscii(" : i8\n")
                let hit = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(hit); w.WriteAscii(" = arith.andi "); w.WriteSsa(notYet); w.WriteAscii(", "); w.WriteSsa(eq); w.WriteAscii(" : i1\n")
                let ivR = this.Coerce(indent + 1, iv, MlirValKind.Index, regKind)
                let nxt = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(nxt); w.WriteAscii(" = arith.select "); w.WriteSsa(hit); w.WriteAscii(", "); w.WriteSsa(ivR); w.WriteAscii(", "); w.WriteSsa(acc); w.WriteAscii(" : "); writeValKind w regKind; w.WriteByte('\n'B)
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(nxt); w.WriteAscii(" : "); writeValKind w regKind; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("}\n")
                struct (loopR, regKind)
            elif qualCall = 171 && cnt = 3 then // Array.sub arr start count -> new array
                let arrS = ws.ArgSsaScratch.[argBase]
                let arrK = ws.ArgKindScratch.[argBase]
                let startIdx = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.Index, isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase + 1]))
                let lenIdx = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + 2], ws.ArgKindScratch.[argBase + 2], MlirValKind.Index, isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase + 2]))
                if arrK >= MlirValKind.MemRefI8 then
                    let dst = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(dst); w.WriteAscii(" = memref.alloc("); w.WriteSsa(lenIdx); w.WriteAscii(") : "); writeValKind w arrK; w.WriteByte('\n'B)
                    let c0 = this.EmitZeroValue(indent, MlirValKind.Index)
                    let c1 = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : index\n")
                    let iv = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteAscii("scf.for "); w.WriteSsa(iv); w.WriteAscii(" = "); w.WriteSsa(c0); w.WriteAscii(" to "); w.WriteSsa(lenIdx); w.WriteAscii(" step "); w.WriteSsa(c1); w.WriteAscii(" {\n")
                    let si = this.FreshSsa()
                    w.WriteIndent(indent + 1); w.WriteSsa(si); w.WriteAscii(" = arith.addi "); w.WriteSsa(startIdx); w.WriteAscii(", "); w.WriteSsa(iv); w.WriteAscii(" : index\n")
                    let v = this.FreshSsa()
                    w.WriteIndent(indent + 1); w.WriteSsa(v); w.WriteAscii(" = memref.load "); w.WriteSsa(arrS); w.WriteByte('['B); w.WriteSsa(si); w.WriteAscii("] : "); writeValKind w arrK; w.WriteByte('\n'B)
                    w.WriteIndent(indent + 1); w.WriteAscii("memref.store "); w.WriteSsa(v); w.WriteAscii(", "); w.WriteSsa(dst); w.WriteByte('['B); w.WriteSsa(iv); w.WriteAscii("] : "); writeValKind w arrK; w.WriteByte('\n'B)
                    w.WriteIndent(indent); w.WriteAscii("}\n")
                    struct (dst, arrK)
                else struct (arrS, arrK)
            // --- Seq.* Lazy Producers (`60=map`, `61=filter`, `62=take`, `63=append`, `64=collect`) ---
            elif (qualCall >= 60 && qualCall <= 64) && cnt = 2 then
                usesSeqRuntime <- true
                let tagVal = 1001 + (qualCall - 60) // 1001=map, 1002=filter, 1003=take, 1004=append, 1005=collect
                let tagS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(tagS); w.WriteAscii(" = arith.constant "); w.WriteInt(tagVal); w.WriteAscii(" : i64\n")
                let a0Bits = this.EmitToBits64(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase])
                let a1Bits = this.EmitToBits64(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1])
                let descS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(descS); w.WriteAscii(" = func.call @__seq_make2(")
                w.WriteSsa(tagS); w.WriteAscii(", "); w.WriteSsa(a0Bits); w.WriteAscii(", "); w.WriteSsa(a1Bits)
                w.WriteAscii(") : (i64, i64, i64) -> memref<?xi8>\n")
                struct (descS, MlirValKind.MemRefI8)
            // --- Seq.* Eager Consumers (`65=fold`, `66=iter`, `67=exists`, `68=forall`, `69=tryHead`, `70=tryPick`) ---
            elif qualCall = 65 && cnt = 3 then // Seq.fold folder state src
                usesSeqRuntime <- true
                let fnB = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let stateK = ws.ArgKindScratch.[argBase + 1]
                let stateBits = this.EmitToBits64(indent, ws.ArgSsaScratch.[argBase + 1], stateK)
                let srcB = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 2], ws.ArgKindScratch.[argBase + 2], MlirValKind.MemRefI8)
                let resBits = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(resBits); w.WriteAscii(" = func.call @__seq_fold(")
                w.WriteSsa(fnB); w.WriteAscii(", "); w.WriteSsa(stateBits); w.WriteAscii(", "); w.WriteSsa(srcB)
                w.WriteAscii(") : (memref<?xi8>, i64, memref<?xi8>) -> i64\n")
                let resV = this.EmitFromBits64(indent, resBits, stateK)
                struct (resV, stateK)
            elif qualCall = 66 && cnt = 2 then // Seq.iter action src
                usesSeqRuntime <- true
                let fnB = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let srcB = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let rc = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(rc); w.WriteAscii(" = func.call @__seq_iter(")
                w.WriteSsa(fnB); w.WriteAscii(", "); w.WriteSsa(srcB); w.WriteAscii(") : (memref<?xi8>, memref<?xi8>) -> i32\n")
                struct (rc, MlirValKind.I32)
            elif (qualCall = 67 || qualCall = 68) && cnt = 2 then // Seq.exists / Seq.forall pred src
                usesSeqRuntime <- true
                let fnB = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let srcB = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let rc = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(rc)
                w.WriteAscii(if qualCall = 67 then " = func.call @__seq_exists(" else " = func.call @__seq_forall(")
                w.WriteSsa(fnB); w.WriteAscii(", "); w.WriteSsa(srcB); w.WriteAscii(") : (memref<?xi8>, memref<?xi8>) -> i1\n")
                struct (rc, MlirValKind.I1)
            elif qualCall = 69 && cnt = 1 then // Seq.tryHead src
                usesSeqRuntime <- true
                let srcB = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let optS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(optS); w.WriteAscii(" = func.call @__seq_try_head(")
                w.WriteSsa(srcB); w.WriteAscii(") : (memref<?xi8>) -> memref<?xi8>\n")
                struct (optS, MlirValKind.MemRefI8)
            elif qualCall = 70 && cnt = 2 then // Seq.tryPick chooser src
                usesSeqRuntime <- true
                let fnB = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let srcB = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let optS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(optS); w.WriteAscii(" = func.call @__seq_try_pick(")
                w.WriteSsa(fnB); w.WriteAscii(", "); w.WriteSsa(srcB); w.WriteAscii(") : (memref<?xi8>, memref<?xi8>) -> memref<?xi8>\n")
                struct (optS, MlirValKind.MemRefI8)
            // --- Seq.* Partial Applications (`30060..30070`) ---
            elif cnt = 1 && (qualCall = 60 || qualCall = 61 || qualCall = 62 || qualCall = 63 || qualCall = 64 || qualCall = 65 || qualCall = 66 || qualCall = 67 || qualCall = 68 || qualCall = 70) then
                usesSeqRuntime <- true
                let env = this.AllocHeapBytes(indent, 24)
                let tagS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(tagS); w.WriteAscii(" = arith.constant "); w.WriteInt(30000 + qualCall); w.WriteAscii(" : i64\n")
                this.StoreBytesPortable(indent, env, 0, tagS, MlirValKind.I64)
                let a0Bits = this.EmitToBits64(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase])
                this.StoreBytesPortable(indent, env, 8, a0Bits, MlirValKind.I64)
                lastEmittedRetKind <-
                    match qualCall with
                    | 60 | 61 | 62 | 63 | 64 | 70 -> MlirValKind.MemRefI8
                    | 65 -> 254uy // Stage-1 Seq.fold partial: returns MemRefI8 and propagates next arg's kind as Stage-2 return kind!
                    | 66 -> MlirValKind.I32
                    | 67 | 68 -> MlirValKind.I1
                    | _ -> 255uy
                struct (env, MlirValKind.MemRefI8)
            elif cnt = 2 && qualCall = 65 then // Seq.fold folder state -> partial (tag 30071)
                usesSeqRuntime <- true
                let env = this.AllocHeapBytes(indent, 32)
                let tagS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(tagS); w.WriteAscii(" = arith.constant 30071 : i64\n")
                this.StoreBytesPortable(indent, env, 0, tagS, MlirValKind.I64)
                let fnBits = this.EmitToBits64(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase])
                let stBits = this.EmitToBits64(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1])
                this.StoreBytesPortable(indent, env, 8, fnBits, MlirValKind.I64)
                this.StoreBytesPortable(indent, env, 16, stBits, MlirValKind.I64)
                lastEmittedRetKind <- ws.ArgKindScratch.[argBase + 1]
                struct (env, MlirValKind.MemRefI8)
            elif qualCall = 71 && cnt = 1 then // Format.int value -> memref<?xi8>
                usesFormatInt <- true
                let argG = baseId + ws.ArgLocalScratch.[argBase]
                let v64 = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.I64, isUnsignedNode ts rev argG)
                let sBuf = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(sBuf); w.WriteAscii(" = func.call @__phg_format_int("); w.WriteSsa(v64); w.WriteAscii(") : (i64) -> memref<?xi8>\n")
                struct (sBuf, MlirValKind.MemRefI8)
            elif qualCall = 72 && cnt = 1 then // Format.float value -> memref<?xi8>
                usesFormatInt <- true
                usesFormatFloat <- true
                let vf = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.F64)
                let sBuf = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(sBuf); w.WriteAscii(" = func.call @__phg_format_float("); w.WriteSsa(vf); w.WriteAscii(") : (f64) -> memref<?xi8>\n")
                struct (sBuf, MlirValKind.MemRefI8)
            elif qualCall = 73 && cnt = 2 then // String.concat2 a b -> memref<?xi8>
                usesStrConcat2 <- true
                let aBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let bBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let sBuf = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(sBuf); w.WriteAscii(" = func.call @__phg_str_concat2("); w.WriteSsa(aBuf); w.WriteAscii(", "); w.WriteSsa(bBuf); w.WriteAscii(") : (memref<?xi8>, memref<?xi8>) -> memref<?xi8>\n")
                struct (sBuf, MlirValKind.MemRefI8)
            elif qualCall = 74 && cnt = 1 then // String.length s -> int
                let sBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let c0 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(c0); w.WriteAscii(" = arith.constant 0 : index\n")
                let dimS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(dimS); w.WriteAscii(" = memref.dim "); w.WriteSsa(sBuf); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : memref<?xi8>\n")
                let lenV = this.Coerce(indent, dimS, MlirValKind.Index, regKind)
                struct (lenV, regKind)
            elif qualCall = 75 && cnt = 1 then // Math.truncate x -> int
                let vf = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.F64)
                let vi = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(vi); w.WriteAscii(" = arith.fptosi "); w.WriteSsa(vf); w.WriteAscii(" : f64 to "); writeValKind w regKind; w.WriteByte('\n'B)
                struct (vi, regKind)
            elif qualCall = 76 && cnt = 5 then // Array.blit src srcIdx dst dstIdx count -> unit
                let srcS = ws.ArgSsaScratch.[argBase]
                let srcK = ws.ArgKindScratch.[argBase]
                let srcOff = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.Index, isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase + 1]))
                let dstS = ws.ArgSsaScratch.[argBase + 2]
                let dstK = ws.ArgKindScratch.[argBase + 2]
                let dstOff = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + 3], ws.ArgKindScratch.[argBase + 3], MlirValKind.Index, isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase + 3]))
                let cntIdx = this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + 4], ws.ArgKindScratch.[argBase + 4], MlirValKind.Index, isUnsignedNode ts rev (baseId + ws.ArgLocalScratch.[argBase + 4]))
                if srcK >= MlirValKind.MemRefI8 && dstK >= MlirValKind.MemRefI8 then
                    let srcElemK = elemKindOfMemRef srcK
                    let dstElemK = elemKindOfMemRef dstK
                    let c0 = this.EmitZeroValue(indent, MlirValKind.Index)
                    let c1 = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : index\n")
                    let iv = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteAscii("scf.for "); w.WriteSsa(iv); w.WriteAscii(" = "); w.WriteSsa(c0)
                    w.WriteAscii(" to "); w.WriteSsa(cntIdx); w.WriteAscii(" step "); w.WriteSsa(c1); w.WriteAscii(" {\n")
                    let sIdx = this.FreshSsa()
                    w.WriteIndent(indent + 1); w.WriteSsa(sIdx); w.WriteAscii(" = arith.addi "); w.WriteSsa(srcOff); w.WriteAscii(", "); w.WriteSsa(iv); w.WriteAscii(" : index\n")
                    let dIdx = this.FreshSsa()
                    w.WriteIndent(indent + 1); w.WriteSsa(dIdx); w.WriteAscii(" = arith.addi "); w.WriteSsa(dstOff); w.WriteAscii(", "); w.WriteSsa(iv); w.WriteAscii(" : index\n")
                    let ld = this.FreshSsa()
                    w.WriteIndent(indent + 1); w.WriteSsa(ld); w.WriteAscii(" = memref.load "); w.WriteSsa(srcS); w.WriteByte('['B); w.WriteSsa(sIdx); w.WriteAscii("] : "); writeValKind w srcK; w.WriteByte('\n'B)
                    let cv = this.Coerce(indent + 1, ld, srcElemK, dstElemK)
                    w.WriteIndent(indent + 1); w.WriteAscii("memref.store "); w.WriteSsa(cv); w.WriteAscii(", "); w.WriteSsa(dstS); w.WriteByte('['B); w.WriteSsa(dIdx); w.WriteAscii("] : "); writeValKind w dstK; w.WriteByte('\n'B)
                    w.WriteIndent(indent); w.WriteAscii("}\n")
                let u = this.EmitZeroValue(indent, MlirValKind.I32)
                struct (u, MlirValKind.I32)
            elif qualCall = 77 && cnt = 1 then // Console.readln () -> memref<?xi8>
                usesStdin <- true
                let sBuf = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(sBuf); w.WriteAscii(" = func.call @__phg_readln() : () -> memref<?xi8>\n")
                struct (sBuf, MlirValKind.MemRefI8)
            elif qualCall = 78 && cnt = 2 then // String.contains s ch -> bool
                usesStrContains <- true
                let sBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let ch32 = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.I32)
                let r1 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(r1); w.WriteAscii(" = func.call @__phg_str_contains_char(")
                w.WriteSsa(sBuf); w.WriteAscii(", "); w.WriteSsa(ch32); w.WriteAscii(") : (memref<?xi8>, i32) -> i1\n")
                struct (r1, MlirValKind.I1)
            elif qualCall = 146 && cnt = 2 then // String.charAt s idx -> char (i32)
                let sBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let idxV = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.Index)
                let b8 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(b8); w.WriteAscii(" = memref.load "); w.WriteSsa(sBuf); w.WriteByte('['B); w.WriteSsa(idxV); w.WriteAscii("] : memref<?xi8>\n")
                let ch32 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(ch32); w.WriteAscii(" = arith.extui "); w.WriteSsa(b8); w.WriteAscii(" : i8 to i32\n")
                struct (ch32, MlirValKind.I32)
            elif qualCall = 79 && cnt = 1 then // Parse.int s -> int
                usesParseInt <- true
                let sBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let v64 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(v64); w.WriteAscii(" = func.call @__phg_parse_int("); w.WriteSsa(sBuf); w.WriteAscii(") : (memref<?xi8>) -> i64\n")
                let rv = this.Coerce(indent, v64, MlirValKind.I64, regKind)
                struct (rv, regKind)
            elif qualCall = 80 && cnt = 1 then // Parse.float s -> float
                usesParseFloat <- true
                let sBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let vf = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(vf); w.WriteAscii(" = func.call @__phg_parse_float("); w.WriteSsa(sBuf); w.WriteAscii(") : (memref<?xi8>) -> f64\n")
                struct (vf, MlirValKind.F64)
            elif qualCall = 81 && cnt = 1 then // DateTime.now () -> int64 (epoch ms)
                usesTimeRuntime <- true
                let ms = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(ms); w.WriteAscii(" = func.call @__phg_time_now_ms() : () -> i64\n")
                struct (ms, MlirValKind.I64)
            elif qualCall = 82 && cnt = 1 then // DateTime.utcOffset () -> int64 (seconds)
                usesTimeRuntime <- true
                let sec = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(sec); w.WriteAscii(" = func.call @__phg_time_utc_offset_sec() : () -> i64\n")
                let rv = this.Coerce(indent, sec, MlirValKind.I64, regKind)
                struct (rv, regKind)
            elif qualCall = 83 && cnt = 1 then // DateTime.toLocal ms -> int64
                usesTimeRuntime <- true
                let ms = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.I64)
                let offSec = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(offSec); w.WriteAscii(" = func.call @__phg_time_utc_offset_sec() : () -> i64\n")
                let c1000 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(c1000); w.WriteAscii(" = arith.constant 1000 : i64\n")
                let offMs = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(offMs); w.WriteAscii(" = arith.muli "); w.WriteSsa(offSec); w.WriteAscii(", "); w.WriteSsa(c1000); w.WriteAscii(" : i64\n")
                let locMs = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(locMs); w.WriteAscii(" = arith.addi "); w.WriteSsa(ms); w.WriteAscii(", "); w.WriteSsa(offMs); w.WriteAscii(" : i64\n")
                struct (locMs, MlirValKind.I64)
            elif qualCall >= 84 && qualCall <= 87 && cnt = 1 then // DateTime.hour / minute / second / millisecond
                let ms = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.I64)
                let dayMs = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(dayMs); w.WriteAscii(" = arith.constant 86400000 : i64\n")
                let rem0 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(rem0); w.WriteAscii(" = arith.remsi "); w.WriteSsa(ms); w.WriteAscii(", "); w.WriteSsa(dayMs); w.WriteAscii(" : i64\n")
                let z64 = this.EmitZeroValue(indent, MlirValKind.I64)
                let neg = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(neg); w.WriteAscii(" = arith.cmpi slt, "); w.WriteSsa(rem0); w.WriteAscii(", "); w.WriteSsa(z64); w.WriteAscii(" : i64\n")
                let adj = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(adj); w.WriteAscii(" = arith.addi "); w.WriteSsa(rem0); w.WriteAscii(", "); w.WriteSsa(dayMs); w.WriteAscii(" : i64\n")
                let tod = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(tod); w.WriteAscii(" = arith.select "); w.WriteSsa(neg); w.WriteAscii(", "); w.WriteSsa(adj); w.WriteAscii(", "); w.WriteSsa(rem0); w.WriteAscii(" : i64\n")
                let out64 =
                    if qualCall = 84 then // hour = tod / 3600000
                        let d = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(d); w.WriteAscii(" = arith.constant 3600000 : i64\n")
                        let r = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = arith.divsi "); w.WriteSsa(tod); w.WriteAscii(", "); w.WriteSsa(d); w.WriteAscii(" : i64\n")
                        r
                    elif qualCall = 85 then // minute = (tod / 60000) % 60
                        let d = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(d); w.WriteAscii(" = arith.constant 60000 : i64\n")
                        let m60 = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(m60); w.WriteAscii(" = arith.constant 60 : i64\n")
                        let q = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(q); w.WriteAscii(" = arith.divsi "); w.WriteSsa(tod); w.WriteAscii(", "); w.WriteSsa(d); w.WriteAscii(" : i64\n")
                        let r = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = arith.remsi "); w.WriteSsa(q); w.WriteAscii(", "); w.WriteSsa(m60); w.WriteAscii(" : i64\n")
                        r
                    elif qualCall = 86 then // second = (tod / 1000) % 60
                        let d = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(d); w.WriteAscii(" = arith.constant 1000 : i64\n")
                        let m60 = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(m60); w.WriteAscii(" = arith.constant 60 : i64\n")
                        let q = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(q); w.WriteAscii(" = arith.divsi "); w.WriteSsa(tod); w.WriteAscii(", "); w.WriteSsa(d); w.WriteAscii(" : i64\n")
                        let r = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = arith.remsi "); w.WriteSsa(q); w.WriteAscii(", "); w.WriteSsa(m60); w.WriteAscii(" : i64\n")
                        r
                    else // millisecond = tod % 1000
                        let m1000 = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(m1000); w.WriteAscii(" = arith.constant 1000 : i64\n")
                        let r = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = arith.remsi "); w.WriteSsa(tod); w.WriteAscii(", "); w.WriteSsa(m1000); w.WriteAscii(" : i64\n")
                        r
                let rv = this.Coerce(indent, out64, MlirValKind.I64, regKind)
                struct (rv, regKind)
            elif qualCall = 88 && cnt = 1 then // Sys.nanosleep ns -> int
                usesTimeRuntime <- true
                let ns = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.I64)
                let rc = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(rc); w.WriteAscii(" = func.call @__phg_sys_nanosleep("); w.WriteSsa(ns); w.WriteAscii(") : (i64) -> i32\n")
                struct (rc, MlirValKind.I32)
            // --- Array.init / Array.copy (90..91) ---
            elif qualCall = 90 && cnt = 2 then // Array.init count fn
                usesSeqRuntime <- true
                let nIdx = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.Index)
                let fnB = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let arrK = if nodeMlirK >= MlirValKind.MemRefI8 then nodeMlirK else MlirValKind.MemRefI64
                let elemK = elemKindOfMemRef arrK
                let arrS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(arrS); w.WriteAscii(" = memref.alloc("); w.WriteSsa(nIdx); w.WriteAscii(") : "); writeValKind w arrK; w.WriteByte('\n'B)
                let c0 = this.EmitZeroValue(indent, MlirValKind.Index)
                let c1 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : index\n")
                let iv = this.FreshSsa()
                w.WriteIndent(indent); w.WriteAscii("scf.for "); w.WriteSsa(iv); w.WriteAscii(" = "); w.WriteSsa(c0)
                w.WriteAscii(" to "); w.WriteSsa(nIdx); w.WriteAscii(" step "); w.WriteSsa(c1); w.WriteAscii(" {\n")
                let i64 = this.Coerce(indent + 1, iv, MlirValKind.Index, MlirValKind.I64)
                let rb = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(rb); w.WriteAscii(" = func.call @__seq_invoke1("); w.WriteSsa(fnB); w.WriteAscii(", "); w.WriteSsa(i64); w.WriteAscii(") : (memref<?xi8>, i64) -> i64\n")
                let ev = this.EmitFromBits64(indent + 1, rb, elemK)
                w.WriteIndent(indent + 1); w.WriteAscii("memref.store "); w.WriteSsa(ev); w.WriteAscii(", "); w.WriteSsa(arrS); w.WriteByte('['B); w.WriteSsa(iv); w.WriteAscii("] : "); writeValKind w arrK; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("}\n")
                struct (arrS, arrK)
            elif qualCall = 91 && cnt = 1 then // Array.copy src
                let srcS = ws.ArgSsaScratch.[argBase]
                let srcK = ws.ArgKindScratch.[argBase]
                if srcK >= MlirValKind.MemRefI8 then
                    let c0 = this.EmitZeroValue(indent, MlirValKind.Index)
                    let c1 = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : index\n")
                    let dimS = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(dimS); w.WriteAscii(" = memref.dim "); w.WriteSsa(srcS); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : "); writeValKind w srcK; w.WriteByte('\n'B)
                    let dstS = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(dstS); w.WriteAscii(" = memref.alloc("); w.WriteSsa(dimS); w.WriteAscii(") : "); writeValKind w srcK; w.WriteByte('\n'B)
                    let iv = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteAscii("scf.for "); w.WriteSsa(iv); w.WriteAscii(" = "); w.WriteSsa(c0)
                    w.WriteAscii(" to "); w.WriteSsa(dimS); w.WriteAscii(" step "); w.WriteSsa(c1); w.WriteAscii(" {\n")
                    let ld = this.FreshSsa()
                    w.WriteIndent(indent + 1); w.WriteSsa(ld); w.WriteAscii(" = memref.load "); w.WriteSsa(srcS); w.WriteByte('['B); w.WriteSsa(iv); w.WriteAscii("] : "); writeValKind w srcK; w.WriteByte('\n'B)
                    w.WriteIndent(indent + 1); w.WriteAscii("memref.store "); w.WriteSsa(ld); w.WriteAscii(", "); w.WriteSsa(dstS); w.WriteByte('['B); w.WriteSsa(iv); w.WriteAscii("] : "); writeValKind w srcK; w.WriteByte('\n'B)
                    w.WriteIndent(indent); w.WriteAscii("}\n")
                    struct (dstS, srcK)
                else struct (srcS, srcK)
            // --- List.* Operations (100..114) ---
            elif qualCall = 100 && cnt = 1 then // List.length xs
                usesListRuntime <- true
                let xs = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let r = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__list_length("); w.WriteSsa(xs); w.WriteAscii(") : (memref<?xi8>) -> i64\n")
                struct (this.Coerce(indent, r, MlirValKind.I64, regKind), regKind)
            elif qualCall = 101 && cnt = 1 then // List.head xs
                usesListRuntime <- true
                let xs = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let rBits = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(rBits); w.WriteAscii(" = func.call @__list_head("); w.WriteSsa(xs); w.WriteAscii(") : (memref<?xi8>) -> i64\n")
                let rv = this.EmitFromBits64(indent, rBits, nodeMlirK)
                struct (rv, nodeMlirK)
            elif qualCall = 102 && cnt = 1 then // List.tail xs
                usesListRuntime <- true
                let xs = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let r = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__list_tail("); w.WriteSsa(xs); w.WriteAscii(") : (memref<?xi8>) -> memref<?xi8>\n")
                struct (r, MlirValKind.MemRefI8)
            elif qualCall = 103 && cnt = 1 then // List.isEmpty xs
                usesListRuntime <- true
                let xs = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let r = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__list_is_empty("); w.WriteSsa(xs); w.WriteAscii(") : (memref<?xi8>) -> i1\n")
                struct (r, MlirValKind.I1)
            elif qualCall = 104 && cnt = 1 then // List.rev xs
                usesListRuntime <- true
                let xs = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let r = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__list_rev("); w.WriteSsa(xs); w.WriteAscii(") : (memref<?xi8>) -> memref<?xi8>\n")
                struct (r, MlirValKind.MemRefI8)
            elif qualCall = 105 && cnt = 2 then // List.map fn xs
                usesListRuntime <- true; usesSeqRuntime <- true
                let fnB = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let xs = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let r = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__list_map("); w.WriteSsa(fnB); w.WriteAscii(", "); w.WriteSsa(xs); w.WriteAscii(") : (memref<?xi8>, memref<?xi8>) -> memref<?xi8>\n")
                struct (r, MlirValKind.MemRefI8)
            elif qualCall = 106 && cnt = 2 then // List.filter pred xs
                usesListRuntime <- true; usesSeqRuntime <- true
                let fnB = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let xs = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let r = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__list_filter("); w.WriteSsa(fnB); w.WriteAscii(", "); w.WriteSsa(xs); w.WriteAscii(") : (memref<?xi8>, memref<?xi8>) -> memref<?xi8>\n")
                struct (r, MlirValKind.MemRefI8)
            elif qualCall = 107 && cnt = 3 then // List.fold folder state xs
                usesListRuntime <- true; usesSeqRuntime <- true
                let fnB = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let stK = ws.ArgKindScratch.[argBase + 1]
                let stB = this.EmitToBits64(indent, ws.ArgSsaScratch.[argBase + 1], stK)
                let xs = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 2], ws.ArgKindScratch.[argBase + 2], MlirValKind.MemRefI8)
                let rBits = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(rBits); w.WriteAscii(" = func.call @__list_fold("); w.WriteSsa(fnB); w.WriteAscii(", "); w.WriteSsa(stB); w.WriteAscii(", "); w.WriteSsa(xs); w.WriteAscii(") : (memref<?xi8>, i64, memref<?xi8>) -> i64\n")
                struct (this.EmitFromBits64(indent, rBits, stK), stK)
            elif qualCall = 108 && cnt = 2 then // List.contains v xs
                usesListRuntime <- true; usesBitsEq <- true
                let vK = ws.ArgKindScratch.[argBase]
                let vB = this.EmitToBits64(indent, ws.ArgSsaScratch.[argBase], vK)
                let xs = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let isStr = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(isStr); w.WriteAscii(if vK = MlirValKind.MemRefI8 then " = arith.constant true\n" else " = arith.constant false\n")
                let r = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__list_contains("); w.WriteSsa(vB); w.WriteAscii(", "); w.WriteSsa(xs); w.WriteAscii(", "); w.WriteSsa(isStr); w.WriteAscii(") : (i64, memref<?xi8>, i1) -> i1\n")
                struct (r, MlirValKind.I1)
            elif (qualCall = 109 || qualCall = 110) && cnt = 2 then // List.exists / List.forall pred xs
                usesListRuntime <- true; usesSeqRuntime <- true
                let fnB = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let xs = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let r = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(r)
                w.WriteAscii(if qualCall = 109 then " = func.call @__list_exists(" else " = func.call @__list_forall(")
                w.WriteSsa(fnB); w.WriteAscii(", "); w.WriteSsa(xs); w.WriteAscii(") : (memref<?xi8>, memref<?xi8>) -> i1\n")
                struct (r, MlirValKind.I1)
            elif qualCall = 111 && cnt = 3 then // List.forall2 pred xs ys
                usesListRuntime <- true; usesSeqRuntime <- true
                let fnB = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let xs = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let ys = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 2], ws.ArgKindScratch.[argBase + 2], MlirValKind.MemRefI8)
                let r = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__list_forall2("); w.WriteSsa(fnB); w.WriteAscii(", "); w.WriteSsa(xs); w.WriteAscii(", "); w.WriteSsa(ys); w.WriteAscii(") : (memref<?xi8>, memref<?xi8>, memref<?xi8>) -> i1\n")
                struct (r, MlirValKind.I1)
            elif qualCall = 112 && cnt = 2 then // List.sumBy proj xs
                usesListRuntime <- true; usesSeqRuntime <- true
                let fnB = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let xs = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let r = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__list_sum_by("); w.WriteSsa(fnB); w.WriteAscii(", "); w.WriteSsa(xs); w.WriteAscii(") : (memref<?xi8>, memref<?xi8>) -> i64\n")
                struct (this.Coerce(indent, r, MlirValKind.I64, regKind), regKind)
            elif qualCall = 113 && cnt = 1 then // List.toSeq xs (unified seq descriptor!)
                usesListRuntime <- true; usesSeqRuntime <- true
                let xs = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                struct (xs, MlirValKind.MemRefI8)
            elif qualCall = 114 && cnt = 2 then // List.append xs ys
                usesListRuntime <- true
                let xs = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let ys = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let r = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__list_append("); w.WriteSsa(xs); w.WriteAscii(", "); w.WriteSsa(ys); w.WriteAscii(") : (memref<?xi8>, memref<?xi8>) -> memref<?xi8>\n")
                struct (r, MlirValKind.MemRefI8)
            // --- Map.* Operations (120..128) ---
            elif qualCall = 120 && cnt = 1 then // Map.isEmpty m
                usesMapRuntime <- true
                let m = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let r = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__map_is_empty("); w.WriteSsa(m); w.WriteAscii(") : (memref<?xi8>) -> i1\n")
                struct (r, MlirValKind.I1)
            elif qualCall = 121 && cnt = 3 then // Map.add k v m
                usesMapRuntime <- true; usesBitsEq <- true
                let kK = ws.ArgKindScratch.[argBase]
                let kB = this.EmitToBits64(indent, ws.ArgSsaScratch.[argBase], kK)
                let vB = this.EmitToBits64(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1])
                let m = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 2], ws.ArgKindScratch.[argBase + 2], MlirValKind.MemRefI8)
                let isStr = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(isStr); w.WriteAscii(if kK = MlirValKind.MemRefI8 then " = arith.constant true\n" else " = arith.constant false\n")
                let r = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__map_add("); w.WriteSsa(kB); w.WriteAscii(", "); w.WriteSsa(vB); w.WriteAscii(", "); w.WriteSsa(m); w.WriteAscii(", "); w.WriteSsa(isStr); w.WriteAscii(") : (i64, i64, memref<?xi8>, i1) -> memref<?xi8>\n")
                struct (r, MlirValKind.MemRefI8)
            elif qualCall = 122 && cnt = 2 then // Map.tryFind k m -> Option<v>
                usesMapRuntime <- true; usesBitsEq <- true
                let kK = ws.ArgKindScratch.[argBase]
                let kB = this.EmitToBits64(indent, ws.ArgSsaScratch.[argBase], kK)
                let m = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let isStr = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(isStr); w.WriteAscii(if kK = MlirValKind.MemRefI8 then " = arith.constant true\n" else " = arith.constant false\n")
                let r = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__map_try_find("); w.WriteSsa(kB); w.WriteAscii(", "); w.WriteSsa(m); w.WriteAscii(", "); w.WriteSsa(isStr); w.WriteAscii(") : (i64, memref<?xi8>, i1) -> memref<?xi8>\n")
                struct (r, MlirValKind.MemRefI8)
            elif qualCall = 123 && cnt = 2 then // Map.containsKey k m
                usesMapRuntime <- true; usesBitsEq <- true
                let kK = ws.ArgKindScratch.[argBase]
                let kB = this.EmitToBits64(indent, ws.ArgSsaScratch.[argBase], kK)
                let m = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let isStr = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(isStr); w.WriteAscii(if kK = MlirValKind.MemRefI8 then " = arith.constant true\n" else " = arith.constant false\n")
                let r = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__map_contains_key("); w.WriteSsa(kB); w.WriteAscii(", "); w.WriteSsa(m); w.WriteAscii(", "); w.WriteSsa(isStr); w.WriteAscii(") : (i64, memref<?xi8>, i1) -> i1\n")
                struct (r, MlirValKind.I1)
            elif qualCall = 124 && cnt = 2 then // Map.remove k m
                usesMapRuntime <- true; usesBitsEq <- true
                let kK = ws.ArgKindScratch.[argBase]
                let kB = this.EmitToBits64(indent, ws.ArgSsaScratch.[argBase], kK)
                let m = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let isStr = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(isStr); w.WriteAscii(if kK = MlirValKind.MemRefI8 then " = arith.constant true\n" else " = arith.constant false\n")
                let r = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__map_remove("); w.WriteSsa(kB); w.WriteAscii(", "); w.WriteSsa(m); w.WriteAscii(", "); w.WriteSsa(isStr); w.WriteAscii(") : (i64, memref<?xi8>, i1) -> memref<?xi8>\n")
                struct (r, MlirValKind.MemRefI8)
            elif (qualCall = 125 || qualCall = 126) && cnt = 1 then // Map.keys / Map.values -> seq descriptor (1013 / 1014)
                usesMapRuntime <- true; usesSeqRuntime <- true
                let tagS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(tagS); w.WriteAscii(if qualCall = 125 then " = arith.constant 1013 : i64\n" else " = arith.constant 1014 : i64\n")
                let mH = this.EmitToBits64(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase])
                let z64 = this.EmitZeroValue(indent, MlirValKind.I64)
                let dS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(dS); w.WriteAscii(" = func.call @__seq_make2("); w.WriteSsa(tagS); w.WriteAscii(", "); w.WriteSsa(mH); w.WriteAscii(", "); w.WriteSsa(z64); w.WriteAscii(") : (i64, i64, i64) -> memref<?xi8>\n")
                struct (dS, MlirValKind.MemRefI8)
            elif qualCall = 127 && cnt = 2 then // Map.forall pred m
                usesMapRuntime <- true; usesSeqRuntime <- true
                let fnB = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let m = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let r = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__map_forall("); w.WriteSsa(fnB); w.WriteAscii(", "); w.WriteSsa(m); w.WriteAscii(") : (memref<?xi8>, memref<?xi8>) -> i1\n")
                struct (r, MlirValKind.I1)
            elif qualCall = 128 && cnt = 1 then // Map.count m
                usesMapRuntime <- true
                let m = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let r = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__map_count("); w.WriteSsa(m); w.WriteAscii(") : (memref<?xi8>) -> i64\n")
                struct (this.Coerce(indent, r, MlirValKind.I64, regKind), regKind)
            // --- Set.* Operations (130..136) ---
            elif qualCall = 130 && cnt = 1 then // Set.isEmpty s
                usesSetRuntime <- true
                let s = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let r = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__set_is_empty("); w.WriteSsa(s); w.WriteAscii(") : (memref<?xi8>) -> i1\n")
                struct (r, MlirValKind.I1)
            elif qualCall = 131 && cnt = 1 then // Set.count s
                usesSetRuntime <- true
                let s = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let r = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__set_count("); w.WriteSsa(s); w.WriteAscii(") : (memref<?xi8>) -> i64\n")
                struct (this.Coerce(indent, r, MlirValKind.I64, regKind), regKind)
            elif (qualCall = 132 || qualCall = 134) && cnt = 2 then // Set.add / Set.remove x s
                usesSetRuntime <- true; usesBitsEq <- true
                let xK = ws.ArgKindScratch.[argBase]
                let xB = this.EmitToBits64(indent, ws.ArgSsaScratch.[argBase], xK)
                let s = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let isStr = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(isStr); w.WriteAscii(if xK = MlirValKind.MemRefI8 then " = arith.constant true\n" else " = arith.constant false\n")
                let r = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(r)
                w.WriteAscii(if qualCall = 132 then " = func.call @__set_add(" else " = func.call @__set_remove(")
                w.WriteSsa(xB); w.WriteAscii(", "); w.WriteSsa(s); w.WriteAscii(", "); w.WriteSsa(isStr); w.WriteAscii(") : (i64, memref<?xi8>, i1) -> memref<?xi8>\n")
                struct (r, MlirValKind.MemRefI8)
            elif qualCall = 133 && cnt = 2 then // Set.contains x s
                usesSetRuntime <- true; usesBitsEq <- true
                let xK = ws.ArgKindScratch.[argBase]
                let xB = this.EmitToBits64(indent, ws.ArgSsaScratch.[argBase], xK)
                let s = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let isStr = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(isStr); w.WriteAscii(if xK = MlirValKind.MemRefI8 then " = arith.constant true\n" else " = arith.constant false\n")
                let r = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__set_contains("); w.WriteSsa(xB); w.WriteAscii(", "); w.WriteSsa(s); w.WriteAscii(", "); w.WriteSsa(isStr); w.WriteAscii(") : (i64, memref<?xi8>, i1) -> i1\n")
                struct (r, MlirValKind.I1)
            elif (qualCall = 135 || qualCall = 136) && cnt = 2 then // Set.union / Set.intersect a b
                usesSetRuntime <- true; usesBitsEq <- true
                let sa = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let sb = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let aTy = ts.Find(rev.NodeType.[baseId + ws.ArgLocalScratch.[argBase]])
                let elemIsStr = ts.Kinds.[aTy] = PhgTypeKind.Set && ts.KindOf(ts.Data0.[aTy]) = PhgTypeKind.String
                let isStr = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(isStr); w.WriteAscii(if elemIsStr then " = arith.constant true\n" else " = arith.constant false\n")
                let r = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(r)
                w.WriteAscii(if qualCall = 135 then " = func.call @__set_union(" else " = func.call @__set_intersect(")
                w.WriteSsa(sa); w.WriteAscii(", "); w.WriteSsa(sb); w.WriteAscii(", "); w.WriteSsa(isStr); w.WriteAscii(") : (memref<?xi8>, memref<?xi8>, i1) -> memref<?xi8>\n")
                struct (r, MlirValKind.MemRefI8)
            // --- Seq.toList / Seq.max / Seq.minBy (140..142) & String.concat (145) ---
            elif qualCall = 140 && cnt = 1 then // Seq.toList src
                usesSeqRuntime <- true; usesListRuntime <- true
                let src = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let r = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__seq_to_list("); w.WriteSsa(src); w.WriteAscii(") : (memref<?xi8>) -> memref<?xi8>\n")
                struct (r, MlirValKind.MemRefI8)
            elif qualCall = 141 && cnt = 1 then // Seq.max src
                usesSeqRuntime <- true
                let src = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let r = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__seq_max("); w.WriteSsa(src); w.WriteAscii(") : (memref<?xi8>) -> i64\n")
                struct (this.Coerce(indent, r, MlirValKind.I64, regKind), regKind)
            elif qualCall = 142 && cnt = 2 then // Seq.minBy proj src
                usesSeqRuntime <- true
                let fnB = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let src = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let rBits = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(rBits); w.WriteAscii(" = func.call @__seq_min_by("); w.WriteSsa(fnB); w.WriteAscii(", "); w.WriteSsa(src); w.WriteAscii(") : (memref<?xi8>, memref<?xi8>) -> i64\n")
                let rv = this.EmitFromBits64(indent, rBits, nodeMlirK)
                struct (rv, nodeMlirK)
            elif qualCall = 145 && cnt = 2 then // String.concat sep src
                usesStrConcat <- true; usesStrConcat2 <- true; usesSeqRuntime <- true; usesListRuntime <- true
                let sep = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let src = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let r = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__str_concat_list("); w.WriteSsa(sep); w.WriteAscii(", "); w.WriteSsa(src); w.WriteAscii(") : (memref<?xi8>, memref<?xi8>) -> memref<?xi8>\n")
                struct (r, MlirValKind.MemRefI8)
            // --- Async.* Delimited-Continuation Runtime (`150=RunSynchronously`, `151=Parallel`, `152=Return`) ---
            elif qualCall = 150 && cnt = 1 then // Async.RunSynchronously comp -> 'a
                usesAsyncRuntime <- true
                let comp = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let rBits = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(rBits); w.WriteAscii(" = func.call @__async_run("); w.WriteSsa(comp); w.WriteAscii(") : (memref<?xi8>) -> i64\n")
                let rv = this.EmitFromBits64(indent, rBits, nodeMlirK)
                struct (rv, nodeMlirK)
            elif qualCall = 151 && cnt = 1 then // Async.Parallel tasks -> Async<'a[]>
                usesAsyncRuntime <- true; usesRef64Boxing <- true
                let frame = this.AllocHeapBytes(indent, 16)
                let tagS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(tagS); w.WriteAscii(" = arith.constant 20000 : i64\n")
                this.StoreBytesPortable(indent, frame, 0, tagS, MlirValKind.I64)
                let arrBits = this.EmitToBits64(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase])
                this.StoreBytesPortable(indent, frame, 8, arrBits, MlirValKind.I64)
                struct (frame, MlirValKind.MemRefI8)
            elif qualCall = 152 && cnt = 1 then // Async.Return v -> Async<'a>
                usesAsyncRuntime <- true
                let frame = this.AllocHeapBytes(indent, 16)
                let tagS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(tagS); w.WriteAscii(" = arith.constant 19999 : i64\n")
                this.StoreBytesPortable(indent, frame, 0, tagS, MlirValKind.I64)
                let vBits = this.EmitToBits64(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase])
                this.StoreBytesPortable(indent, frame, 8, vBits, MlirValKind.I64)
                struct (frame, MlirValKind.MemRefI8)
            // --- Option.* (6..21) ---
            elif qualCall = 6 && cnt = 2 then // Option.defaultValue defVal opt
                let defS = ws.ArgSsaScratch.[argBase]
                let defK = ws.ArgKindScratch.[argBase]
                let optBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let isNullNiche = this.IsNullNicheViewOptionNode(baseId + ws.ArgLocalScratch.[argBase + 1])
                let isSome =
                    if isNullNiche then this.EmitNullViewIsSome(indent, optBuf)
                    else
                        let tag8 = this.LoadBytesPortable(indent, optBuf, 0, MlirValKind.I8)
                        let c1 = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : i8\n")
                        let eqS = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(eqS); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(c1); w.WriteAscii(" : i8\n")
                        eqS
                let resS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(resS); w.WriteAscii(" = scf.if "); w.WriteSsa(isSome); w.WriteAscii(" -> ("); writeValKind w defK; w.WriteAscii(") {\n")
                let pay = if isNullNiche then this.Coerce(indent + 1, optBuf, MlirValKind.MemRefI8, defK) else this.LoadBytesPortable(indent + 1, optBuf, 8, defK)
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(pay); w.WriteAscii(" : "); writeValKind w defK; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("} else {\n")
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(defS); w.WriteAscii(" : "); writeValKind w defK; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("}\n")
                struct (resS, defK)
            elif qualCall = 7 && cnt = 2 then // Option.defaultWith thunk opt (LAZY!)
                let optBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let tag8 = this.LoadBytesPortable(indent, optBuf, 0, MlirValKind.I8)
                let c1 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : i8\n")
                let isSome = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(isSome); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(c1); w.WriteAscii(" : i8\n")
                let optNodeG = baseId + ws.ArgLocalScratch.[argBase + 1]
                let optTy = if optNodeG >= 0 && optNodeG < sn then ts.Find(rev.NodeType.[optNodeG]) else -1
                let resK =
                    if optTy >= 0 && ts.Kinds.[optTy] = PhgTypeKind.Option && ts.Kinds.[ts.Find(ts.Data0.[optTy])] <> PhgTypeKind.TypeVar then
                        classifyPhgType ts regBits ts.Data0.[optTy]
                    else this.InferCallbackRetKind(f, ws.ArgLocalScratch.[argBase], nodeMlirK)
                let resS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(resS); w.WriteAscii(" = scf.if "); w.WriteSsa(isSome); w.WriteAscii(" -> ("); writeValKind w resK; w.WriteAscii(") {\n")
                let pay = this.LoadBytesPortable(indent + 1, optBuf, 8, resK)
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(pay); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("} else {\n")
                let callBase = argTop
                ws.EnsureArgScratch(callBase + 2)
                argTop <- callBase + 1
                ws.ArgSsaScratch.[callBase] <- this.EmitZeroValue(indent + 1, MlirValKind.I32)
                ws.ArgKindScratch.[callBase] <- MlirValKind.I32
                let struct (fbS, _) = this.EmitInvokeCallback(f, indent + 1, ws.ArgLocalScratch.[argBase], ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], callBase, 1, resK)
                argTop <- callBase
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(fbS); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("}\n")
                struct (resS, resK)
            elif qualCall = 8 && cnt = 2 then // Option.orElse ifNone opt
                let ifNoneBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let optBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let tag8 = this.LoadBytesPortable(indent, optBuf, 0, MlirValKind.I8)
                let c1 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : i8\n")
                let isSome = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(isSome); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(c1); w.WriteAscii(" : i8\n")
                let resS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(resS); w.WriteAscii(" = scf.if "); w.WriteSsa(isSome); w.WriteAscii(" -> (memref<?xi8>) {\n")
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(optBuf); w.WriteAscii(" : memref<?xi8>\n")
                w.WriteIndent(indent); w.WriteAscii("} else {\n")
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(ifNoneBuf); w.WriteAscii(" : memref<?xi8>\n")
                w.WriteIndent(indent); w.WriteAscii("}\n")
                struct (resS, MlirValKind.MemRefI8)
            elif qualCall = 9 && cnt = 2 then // Option.orElseWith thunk opt (LAZY!)
                let optBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let tag8 = this.LoadBytesPortable(indent, optBuf, 0, MlirValKind.I8)
                let c1 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : i8\n")
                let isSome = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(isSome); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(c1); w.WriteAscii(" : i8\n")
                let resS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(resS); w.WriteAscii(" = scf.if "); w.WriteSsa(isSome); w.WriteAscii(" -> (memref<?xi8>) {\n")
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(optBuf); w.WriteAscii(" : memref<?xi8>\n")
                w.WriteIndent(indent); w.WriteAscii("} else {\n")
                let callBase = argTop
                ws.EnsureArgScratch(callBase + 2)
                argTop <- callBase + 1
                ws.ArgSsaScratch.[callBase] <- this.EmitZeroValue(indent + 1, MlirValKind.I32)
                ws.ArgKindScratch.[callBase] <- MlirValKind.I32
                let struct (fbS, _) = this.EmitInvokeCallback(f, indent + 1, ws.ArgLocalScratch.[argBase], ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], callBase, 1, MlirValKind.MemRefI8)
                argTop <- callBase
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(fbS); w.WriteAscii(" : memref<?xi8>\n")
                w.WriteIndent(indent); w.WriteAscii("}\n")
                struct (resS, MlirValKind.MemRefI8)
            elif (qualCall = 10 || qualCall = 11) && cnt = 1 then // Option.isSome / Option.isNone
                let optBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                if this.IsNullNicheViewOptionNode(baseId + ws.ArgLocalScratch.[argBase]) then
                    let ptrIdx = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(ptrIdx); w.WriteAscii(" = memref.extract_aligned_pointer_as_index "); w.WriteSsa(optBuf); w.WriteAscii(" : memref<?xi8> -> index\n")
                    let zIdx = this.EmitZeroValue(indent, MlirValKind.Index)
                    let res = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(res); w.WriteAscii(if qualCall = 10 then " = arith.cmpi ne, " else " = arith.cmpi eq, "); w.WriteSsa(ptrIdx); w.WriteAscii(", "); w.WriteSsa(zIdx); w.WriteAscii(" : index\n")
                    struct (res, MlirValKind.I1)
                else
                    let tag8 = this.LoadBytesPortable(indent, optBuf, 0, MlirValKind.I8)
                    let cmpC = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(cmpC); w.WriteAscii(" = arith.constant "); w.WriteInt(if qualCall = 10 then 1 else 0); w.WriteAscii(" : i8\n")
                    let res = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(res); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(cmpC); w.WriteAscii(" : i8\n")
                    struct (res, MlirValKind.I1)
            elif qualCall = 12 && cnt = 1 then // Option.get opt
                let optBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                if this.IsNullNicheViewOptionNode(baseId + ws.ArgLocalScratch.[argBase]) then
                    let isSome = this.EmitNullViewIsSome(indent, optBuf)
                    w.WriteIndent(indent); w.WriteAscii("cf.assert "); w.WriteSsa(isSome); w.WriteAscii(", \"Option.get called on None\"\n")
                    struct (optBuf, MlirValKind.MemRefI8)
                else
                    let tag8 = this.LoadBytesPortable(indent, optBuf, 0, MlirValKind.I8)
                    let c1 = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : i8\n")
                    let isSome = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(isSome); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(c1); w.WriteAscii(" : i8\n")
                    w.WriteIndent(indent); w.WriteAscii("cf.assert "); w.WriteSsa(isSome); w.WriteAscii(", \"Option.get called on None\"\n")
                    let infK = this.InferOptionPayloadKind(f, ws.ArgLocalScratch.[argBase], 0)
                    let getK = if infK <> 255uy then infK else nodeMlirK
                    let v = this.LoadBytesPortable(indent, optBuf, 8, getK)
                    struct (v, getK)
            elif qualCall = 13 && cnt = 2 then // Option.map fn opt
                let optBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let struct (inPayK, _) = this.InferContainerPayloadKinds(baseId + ws.ArgLocalScratch.[argBase + 1], regKind, regKind)
                let cbOutK = this.InferCallbackRetKind(f, ws.ArgLocalScratch.[argBase], regKind)
                let struct (outPayK, _) = this.InferContainerPayloadKinds(g, cbOutK, regKind)
                let tag8 = this.LoadBytesPortable(indent, optBuf, 0, MlirValKind.I8)
                let c1 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : i8\n")
                let isSome = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(isSome); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(c1); w.WriteAscii(" : i8\n")
                let resS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(resS); w.WriteAscii(" = scf.if "); w.WriteSsa(isSome); w.WriteAscii(" -> (memref<?xi8>) {\n")
                let pay = this.LoadBytesPortable(indent + 1, optBuf, 8, inPayK)
                let callBase = argTop
                ws.EnsureArgScratch(callBase + 2)
                argTop <- callBase + 1
                ws.ArgSsaScratch.[callBase] <- pay; ws.ArgKindScratch.[callBase] <- inPayK
                let struct (mapped, _) = this.EmitInvokeCallback(f, indent + 1, ws.ArgLocalScratch.[argBase], ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], callBase, 1, outPayK)
                argTop <- callBase
                let someBuf = this.EmitOptionAlloc(indent + 1, true, mapped, outPayK)
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(someBuf); w.WriteAscii(" : memref<?xi8>\n")
                w.WriteIndent(indent); w.WriteAscii("} else {\n")
                let noneBuf = this.EmitOptionAlloc(indent + 1, false, 0, MlirValKind.I8)
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(noneBuf); w.WriteAscii(" : memref<?xi8>\n")
                w.WriteIndent(indent); w.WriteAscii("}\n")
                struct (resS, MlirValKind.MemRefI8)
            elif qualCall = 14 && cnt = 2 then // Option.bind fn opt
                let optBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let struct (inPayK, _) = this.InferContainerPayloadKinds(baseId + ws.ArgLocalScratch.[argBase + 1], regKind, regKind)
                let tag8 = this.LoadBytesPortable(indent, optBuf, 0, MlirValKind.I8)
                let c1 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : i8\n")
                let isSome = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(isSome); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(c1); w.WriteAscii(" : i8\n")
                let resS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(resS); w.WriteAscii(" = scf.if "); w.WriteSsa(isSome); w.WriteAscii(" -> (memref<?xi8>) {\n")
                let pay = this.LoadBytesPortable(indent + 1, optBuf, 8, inPayK)
                let callBase = argTop
                ws.EnsureArgScratch(callBase + 2)
                argTop <- callBase + 1
                ws.ArgSsaScratch.[callBase] <- pay; ws.ArgKindScratch.[callBase] <- inPayK
                let struct (boundOpt, _) = this.EmitInvokeCallback(f, indent + 1, ws.ArgLocalScratch.[argBase], ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], callBase, 1, MlirValKind.MemRefI8)
                argTop <- callBase
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(boundOpt); w.WriteAscii(" : memref<?xi8>\n")
                w.WriteIndent(indent); w.WriteAscii("} else {\n")
                let noneBuf = this.EmitOptionAlloc(indent + 1, false, 0, MlirValKind.I8)
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(noneBuf); w.WriteAscii(" : memref<?xi8>\n")
                w.WriteIndent(indent); w.WriteAscii("}\n")
                struct (resS, MlirValKind.MemRefI8)
            elif qualCall = 15 && cnt = 2 then // Option.filter pred opt
                let optBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let struct (inPayK, _) = this.InferContainerPayloadKinds(baseId + ws.ArgLocalScratch.[argBase + 1], regKind, regKind)
                let tag8 = this.LoadBytesPortable(indent, optBuf, 0, MlirValKind.I8)
                let c1 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : i8\n")
                let isSome = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(isSome); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(c1); w.WriteAscii(" : i8\n")
                let resS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(resS); w.WriteAscii(" = scf.if "); w.WriteSsa(isSome); w.WriteAscii(" -> (memref<?xi8>) {\n")
                let pay = this.LoadBytesPortable(indent + 1, optBuf, 8, inPayK)
                let callBase = argTop
                ws.EnsureArgScratch(callBase + 2)
                argTop <- callBase + 1
                ws.ArgSsaScratch.[callBase] <- pay; ws.ArgKindScratch.[callBase] <- inPayK
                let struct (keep, _) = this.EmitInvokeCallback(f, indent + 1, ws.ArgLocalScratch.[argBase], ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], callBase, 1, MlirValKind.I1)
                argTop <- callBase
                let innerS = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(innerS); w.WriteAscii(" = scf.if "); w.WriteSsa(keep); w.WriteAscii(" -> (memref<?xi8>) {\n")
                w.WriteIndent(indent + 2); w.WriteAscii("scf.yield "); w.WriteSsa(optBuf); w.WriteAscii(" : memref<?xi8>\n")
                w.WriteIndent(indent + 1); w.WriteAscii("} else {\n")
                let noneInner = this.EmitOptionAlloc(indent + 2, false, 0, MlirValKind.I8)
                w.WriteIndent(indent + 2); w.WriteAscii("scf.yield "); w.WriteSsa(noneInner); w.WriteAscii(" : memref<?xi8>\n")
                w.WriteIndent(indent + 1); w.WriteAscii("}\n")
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(innerS); w.WriteAscii(" : memref<?xi8>\n")
                w.WriteIndent(indent); w.WriteAscii("} else {\n")
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(optBuf); w.WriteAscii(" : memref<?xi8>\n")
                w.WriteIndent(indent); w.WriteAscii("}\n")
                struct (resS, MlirValKind.MemRefI8)
            elif qualCall = 16 && cnt = 2 then // Option.iter fn opt
                let optBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let struct (inPayK, _) = this.InferContainerPayloadKinds(baseId + ws.ArgLocalScratch.[argBase + 1], regKind, regKind)
                let tag8 = this.LoadBytesPortable(indent, optBuf, 0, MlirValKind.I8)
                let c1 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : i8\n")
                let isSome = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(isSome); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(c1); w.WriteAscii(" : i8\n")
                w.WriteIndent(indent); w.WriteAscii("scf.if "); w.WriteSsa(isSome); w.WriteAscii(" {\n")
                let pay = this.LoadBytesPortable(indent + 1, optBuf, 8, inPayK)
                let callBase = argTop
                ws.EnsureArgScratch(callBase + 2)
                argTop <- callBase + 1
                ws.ArgSsaScratch.[callBase] <- pay; ws.ArgKindScratch.[callBase] <- inPayK
                this.EmitInvokeCallback(f, indent + 1, ws.ArgLocalScratch.[argBase], ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], callBase, 1, MlirValKind.I32) |> ignore
                argTop <- callBase
                w.WriteIndent(indent); w.WriteAscii("}\n")
                let u = this.EmitZeroValue(indent, MlirValKind.I32)
                struct (u, MlirValKind.I32)
            elif (qualCall = 17 || qualCall = 18) && cnt >= 3 then // Option.fold / Option.foldBack (including over-application!)
                let isBack = qualCall = 18
                let stateIdx = if isBack then argBase + 2 else argBase + 1
                let optIdx = if isBack then argBase + 1 else argBase + 2
                let stateS = ws.ArgSsaScratch.[stateIdx]
                let stateK = ws.ArgKindScratch.[stateIdx]
                let optBuf = this.Coerce(indent, ws.ArgSsaScratch.[optIdx], ws.ArgKindScratch.[optIdx], MlirValKind.MemRefI8)
                let struct (inPayK, _) = this.InferContainerPayloadKinds(baseId + ws.ArgLocalScratch.[optIdx], regKind, regKind)
                let tag8 = this.LoadBytesPortable(indent, optBuf, 0, MlirValKind.I8)
                let c1 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : i8\n")
                let isSome = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(isSome); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(c1); w.WriteAscii(" : i8\n")
                let resS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(resS); w.WriteAscii(" = scf.if "); w.WriteSsa(isSome); w.WriteAscii(" -> ("); writeValKind w stateK; w.WriteAscii(") {\n")
                let pay = this.LoadBytesPortable(indent + 1, optBuf, 8, inPayK)
                let callBase = argTop
                ws.EnsureArgScratch(callBase + 3)
                argTop <- callBase + 2
                if isBack then
                    ws.ArgSsaScratch.[callBase] <- pay; ws.ArgKindScratch.[callBase] <- inPayK
                    ws.ArgSsaScratch.[callBase + 1] <- stateS; ws.ArgKindScratch.[callBase + 1] <- stateK
                else
                    ws.ArgSsaScratch.[callBase] <- stateS; ws.ArgKindScratch.[callBase] <- stateK
                    ws.ArgSsaScratch.[callBase + 1] <- pay; ws.ArgKindScratch.[callBase + 1] <- inPayK
                let struct (folded, _) = this.EmitInvokeCallback(f, indent + 1, ws.ArgLocalScratch.[argBase], ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], callBase, 2, stateK)
                argTop <- callBase
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(folded); w.WriteAscii(" : "); writeValKind w stateK; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("} else {\n")
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(stateS); w.WriteAscii(" : "); writeValKind w stateK; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("}\n")
                if cnt > 3 && stateK = MlirValKind.MemRefI8 then
                    this.EmitInvokeClosure(indent, resS, argBase + 3, cnt - 3, nodeMlirK)
                else
                    struct (resS, stateK)
            elif (qualCall = 19 || qualCall = 20) && cnt = 2 then // Option.exists / Option.forall
                let isForall = qualCall = 20
                let optBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let struct (inPayK, _) = this.InferContainerPayloadKinds(baseId + ws.ArgLocalScratch.[argBase + 1], regKind, regKind)
                let tag8 = this.LoadBytesPortable(indent, optBuf, 0, MlirValKind.I8)
                let c1 = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : i8\n")
                let isSome = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(isSome); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(c1); w.WriteAscii(" : i8\n")
                let resS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(resS); w.WriteAscii(" = scf.if "); w.WriteSsa(isSome); w.WriteAscii(" -> (i1) {\n")
                let pay = this.LoadBytesPortable(indent + 1, optBuf, 8, inPayK)
                let callBase = argTop
                ws.EnsureArgScratch(callBase + 2)
                argTop <- callBase + 1
                ws.ArgSsaScratch.[callBase] <- pay; ws.ArgKindScratch.[callBase] <- inPayK
                let struct (bRes, _) = this.EmitInvokeCallback(f, indent + 1, ws.ArgLocalScratch.[argBase], ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], callBase, 1, MlirValKind.I1)
                argTop <- callBase
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(bRes); w.WriteAscii(" : i1\n")
                w.WriteIndent(indent); w.WriteAscii("} else {\n")
                let defB = this.FreshSsa()
                w.WriteIndent(indent + 1); w.WriteSsa(defB); w.WriteAscii(if isForall then " = arith.constant true\n" else " = arith.constant false\n")
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(defB); w.WriteAscii(" : i1\n")
                w.WriteIndent(indent); w.WriteAscii("}\n")
                struct (resS, MlirValKind.I1)
            elif qualCall = 21 && cnt = 1 then // Option.count opt
                let optBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let tag8 = this.LoadBytesPortable(indent, optBuf, 0, MlirValKind.I8)
                let ext = this.Coerce(indent, tag8, MlirValKind.I8, regKind)
                struct (ext, regKind)
            // --- Result.* (30..38) (`Ok` tag = 0, `Error` tag = 1) ---
            elif (qualCall = 30 || qualCall = 31) && cnt = 1 then // Result.isOk / Result.isError
                let resBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                let tag8 = this.LoadBytesPortable(indent, resBuf, 0, MlirValKind.I8)
                let cmpC = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(cmpC); w.WriteAscii(" = arith.constant "); w.WriteInt(if qualCall = 30 then 0 else 1); w.WriteAscii(" : i8\n")
                let b = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(b); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(cmpC); w.WriteAscii(" : i8\n")
                struct (b, MlirValKind.I1)
            elif qualCall = 32 && cnt = 2 then // Result.defaultValue defVal res
                let defS = ws.ArgSsaScratch.[argBase]
                let defK = ws.ArgKindScratch.[argBase]
                let resBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let tag8 = this.LoadBytesPortable(indent, resBuf, 0, MlirValKind.I8)
                let c0 = this.EmitZeroValue(indent, MlirValKind.I8)
                let isOk = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(isOk); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : i8\n")
                let resS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(resS); w.WriteAscii(" = scf.if "); w.WriteSsa(isOk); w.WriteAscii(" -> ("); writeValKind w defK; w.WriteAscii(") {\n")
                let pay = this.LoadBytesPortable(indent + 1, resBuf, 8, defK)
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(pay); w.WriteAscii(" : "); writeValKind w defK; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("} else {\n")
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(defS); w.WriteAscii(" : "); writeValKind w defK; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("}\n")
                struct (resS, defK)
            elif qualCall = 33 && cnt = 2 then // Result.defaultWith (err -> ok) res
                let resBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let resNodeG = baseId + ws.ArgLocalScratch.[argBase + 1]
                let struct (inOkK, errPayK) = this.InferContainerPayloadKinds(resNodeG, nodeMlirK, regKind)
                let tag8 = this.LoadBytesPortable(indent, resBuf, 0, MlirValKind.I8)
                let c0 = this.EmitZeroValue(indent, MlirValKind.I8)
                let isOk = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(isOk); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : i8\n")
                let resTy = if resNodeG >= 0 && resNodeG < sn then ts.Find(rev.NodeType.[resNodeG]) else -1
                let resK =
                    if resTy >= 0 && ts.Kinds.[resTy] = PhgTypeKind.Result && ts.Kinds.[ts.Find(ts.Data0.[resTy])] <> PhgTypeKind.TypeVar then
                        inOkK
                    else this.InferCallbackRetKind(f, ws.ArgLocalScratch.[argBase], nodeMlirK)
                let resS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(resS); w.WriteAscii(" = scf.if "); w.WriteSsa(isOk); w.WriteAscii(" -> ("); writeValKind w resK; w.WriteAscii(") {\n")
                let pay = this.LoadBytesPortable(indent + 1, resBuf, 8, resK)
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(pay); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("} else {\n")
                let errPay = this.LoadBytesPortable(indent + 1, resBuf, 8, errPayK)
                let callBase = argTop
                ws.EnsureArgScratch(callBase + 2)
                argTop <- callBase + 1
                ws.ArgSsaScratch.[callBase] <- errPay; ws.ArgKindScratch.[callBase] <- errPayK
                let struct (fbS, _) = this.EmitInvokeCallback(f, indent + 1, ws.ArgLocalScratch.[argBase], ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], callBase, 1, resK)
                argTop <- callBase
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(fbS); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("}\n")
                struct (resS, resK)
            elif qualCall = 34 && cnt = 2 then // Result.map fn res
                let resBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let struct (inOkK, _) = this.InferContainerPayloadKinds(baseId + ws.ArgLocalScratch.[argBase + 1], regKind, regKind)
                let cbOkK = this.InferCallbackRetKind(f, ws.ArgLocalScratch.[argBase], regKind)
                let struct (outOkK, _) = this.InferContainerPayloadKinds(g, cbOkK, regKind)
                let tag8 = this.LoadBytesPortable(indent, resBuf, 0, MlirValKind.I8)
                let c0 = this.EmitZeroValue(indent, MlirValKind.I8)
                let isOk = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(isOk); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : i8\n")
                let resS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(resS); w.WriteAscii(" = scf.if "); w.WriteSsa(isOk); w.WriteAscii(" -> (memref<?xi8>) {\n")
                let pay = this.LoadBytesPortable(indent + 1, resBuf, 8, inOkK)
                let callBase = argTop
                ws.EnsureArgScratch(callBase + 2)
                argTop <- callBase + 1
                ws.ArgSsaScratch.[callBase] <- pay; ws.ArgKindScratch.[callBase] <- inOkK
                let struct (mapped, _) = this.EmitInvokeCallback(f, indent + 1, ws.ArgLocalScratch.[argBase], ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], callBase, 1, outOkK)
                argTop <- callBase
                let okBuf = this.EmitResultAlloc(indent + 1, false, mapped, outOkK)
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(okBuf); w.WriteAscii(" : memref<?xi8>\n")
                w.WriteIndent(indent); w.WriteAscii("} else {\n")
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(resBuf); w.WriteAscii(" : memref<?xi8>\n")
                w.WriteIndent(indent); w.WriteAscii("}\n")
                struct (resS, MlirValKind.MemRefI8)
            elif qualCall = 35 && cnt = 2 then // Result.mapError fn res
                let resBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let struct (_, inErrK) = this.InferContainerPayloadKinds(baseId + ws.ArgLocalScratch.[argBase + 1], regKind, regKind)
                let cbErrK = this.InferCallbackRetKind(f, ws.ArgLocalScratch.[argBase], regKind)
                let struct (_, outErrK) = this.InferContainerPayloadKinds(g, regKind, cbErrK)
                let tag8 = this.LoadBytesPortable(indent, resBuf, 0, MlirValKind.I8)
                let c0 = this.EmitZeroValue(indent, MlirValKind.I8)
                let isOk = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(isOk); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : i8\n")
                let resS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(resS); w.WriteAscii(" = scf.if "); w.WriteSsa(isOk); w.WriteAscii(" -> (memref<?xi8>) {\n")
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(resBuf); w.WriteAscii(" : memref<?xi8>\n")
                w.WriteIndent(indent); w.WriteAscii("} else {\n")
                let errPay = this.LoadBytesPortable(indent + 1, resBuf, 8, inErrK)
                let callBase = argTop
                ws.EnsureArgScratch(callBase + 2)
                argTop <- callBase + 1
                ws.ArgSsaScratch.[callBase] <- errPay; ws.ArgKindScratch.[callBase] <- inErrK
                let struct (mapped, _) = this.EmitInvokeCallback(f, indent + 1, ws.ArgLocalScratch.[argBase], ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], callBase, 1, outErrK)
                argTop <- callBase
                let errBuf = this.EmitResultAlloc(indent + 1, true, mapped, outErrK)
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(errBuf); w.WriteAscii(" : memref<?xi8>\n")
                w.WriteIndent(indent); w.WriteAscii("}\n")
                struct (resS, MlirValKind.MemRefI8)
            elif qualCall = 36 && cnt = 2 then // Result.bind fn res
                let resBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let struct (inOkK, _) = this.InferContainerPayloadKinds(baseId + ws.ArgLocalScratch.[argBase + 1], regKind, regKind)
                let tag8 = this.LoadBytesPortable(indent, resBuf, 0, MlirValKind.I8)
                let c0 = this.EmitZeroValue(indent, MlirValKind.I8)
                let isOk = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(isOk); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : i8\n")
                let resS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(resS); w.WriteAscii(" = scf.if "); w.WriteSsa(isOk); w.WriteAscii(" -> (memref<?xi8>) {\n")
                let pay = this.LoadBytesPortable(indent + 1, resBuf, 8, inOkK)
                let callBase = argTop
                ws.EnsureArgScratch(callBase + 2)
                argTop <- callBase + 1
                ws.ArgSsaScratch.[callBase] <- pay; ws.ArgKindScratch.[callBase] <- inOkK
                let struct (boundRes, _) = this.EmitInvokeCallback(f, indent + 1, ws.ArgLocalScratch.[argBase], ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], callBase, 1, MlirValKind.MemRefI8)
                argTop <- callBase
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(boundRes); w.WriteAscii(" : memref<?xi8>\n")
                w.WriteIndent(indent); w.WriteAscii("} else {\n")
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(resBuf); w.WriteAscii(" : memref<?xi8>\n")
                w.WriteIndent(indent); w.WriteAscii("}\n")
                struct (resS, MlirValKind.MemRefI8)
            elif qualCall = 37 && cnt = 2 then // Result.iter fn res
                let resBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1], MlirValKind.MemRefI8)
                let struct (inOkK, _) = this.InferContainerPayloadKinds(baseId + ws.ArgLocalScratch.[argBase + 1], regKind, regKind)
                let tag8 = this.LoadBytesPortable(indent, resBuf, 0, MlirValKind.I8)
                let c0 = this.EmitZeroValue(indent, MlirValKind.I8)
                let isOk = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(isOk); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : i8\n")
                w.WriteIndent(indent); w.WriteAscii("scf.if "); w.WriteSsa(isOk); w.WriteAscii(" {\n")
                let pay = this.LoadBytesPortable(indent + 1, resBuf, 8, inOkK)
                let callBase = argTop
                ws.EnsureArgScratch(callBase + 2)
                argTop <- callBase + 1
                ws.ArgSsaScratch.[callBase] <- pay; ws.ArgKindScratch.[callBase] <- inOkK
                this.EmitInvokeCallback(f, indent + 1, ws.ArgLocalScratch.[argBase], ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], callBase, 1, MlirValKind.I32) |> ignore
                argTop <- callBase
                w.WriteIndent(indent); w.WriteAscii("}\n")
                let u = this.EmitZeroValue(indent, MlirValKind.I32)
                struct (u, MlirValKind.I32)
            elif qualCall = 38 && cnt = 3 then // Result.fold folder state res
                let stateS = ws.ArgSsaScratch.[argBase + 1]
                let stateK = ws.ArgKindScratch.[argBase + 1]
                let resBuf = this.Coerce(indent, ws.ArgSsaScratch.[argBase + 2], ws.ArgKindScratch.[argBase + 2], MlirValKind.MemRefI8)
                let struct (inOkK, _) = this.InferContainerPayloadKinds(baseId + ws.ArgLocalScratch.[argBase + 2], regKind, regKind)
                let tag8 = this.LoadBytesPortable(indent, resBuf, 0, MlirValKind.I8)
                let c0 = this.EmitZeroValue(indent, MlirValKind.I8)
                let isOk = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(isOk); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : i8\n")
                let resS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(resS); w.WriteAscii(" = scf.if "); w.WriteSsa(isOk); w.WriteAscii(" -> ("); writeValKind w stateK; w.WriteAscii(") {\n")
                let pay = this.LoadBytesPortable(indent + 1, resBuf, 8, inOkK)
                let callBase = argTop
                ws.EnsureArgScratch(callBase + 3)
                argTop <- callBase + 2
                ws.ArgSsaScratch.[callBase] <- stateS; ws.ArgKindScratch.[callBase] <- stateK
                ws.ArgSsaScratch.[callBase + 1] <- pay; ws.ArgKindScratch.[callBase + 1] <- inOkK
                let struct (folded, _) = this.EmitInvokeCallback(f, indent + 1, ws.ArgLocalScratch.[argBase], ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], callBase, 2, stateK)
                argTop <- callBase
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(folded); w.WriteAscii(" : "); writeValKind w stateK; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("} else {\n")
                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(stateS); w.WriteAscii(" : "); writeValKind w stateK; w.WriteByte('\n'B)
                w.WriteIndent(indent); w.WriteAscii("}\n")
                struct (resS, stateK)
            // --- Partially-Applied Option.* / Result.* Intrinsics (`30000 + qOp` closure handles!) ---
            elif cnt = 1 && (qualCall = 6 || qualCall = 7 || qualCall = 8 || qualCall = 9 || qualCall = 13 || qualCall = 14 || qualCall = 15 || qualCall = 16 || qualCall = 32 || qualCall = 33 || qualCall = 34 || qualCall = 35 || qualCall = 36 || qualCall = 37) then
                let env = this.AllocHeapBytes(indent, 24)
                let tagS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(tagS); w.WriteAscii(" = arith.constant "); w.WriteInt(30000 + qualCall); w.WriteAscii(" : i64\n")
                this.StoreBytesPortable(indent, env, 0, tagS, MlirValKind.I64)
                this.StoreBytesPortable(indent, env, 8, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase])
                lastEmittedRetKind <-
                    match qualCall with
                    | 6 | 32 -> ws.ArgKindScratch.[argBase]
                    | 7 | 33 -> this.InferCallbackRetKind(f, ws.ArgLocalScratch.[argBase], 255uy)
                    | 8 | 9 | 13 | 14 | 15 | 34 | 35 | 36 -> MlirValKind.MemRefI8
                    | 16 | 37 -> MlirValKind.I32
                    | _ -> 255uy
                struct (env, MlirValKind.MemRefI8)
            elif cnt = 2 && (qualCall = 17 || qualCall = 18 || qualCall = 38) then
                let env = this.AllocHeapBytes(indent, 32)
                let tagS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(tagS); w.WriteAscii(" = arith.constant "); w.WriteInt(30000 + qualCall); w.WriteAscii(" : i64\n")
                this.StoreBytesPortable(indent, env, 0, tagS, MlirValKind.I64)
                this.StoreBytesPortable(indent, env, 8, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase])
                this.StoreBytesPortable(indent, env, 16, ws.ArgSsaScratch.[argBase + 1], ws.ArgKindScratch.[argBase + 1])
                lastEmittedRetKind <- if qualCall = 18 then regKind else ws.ArgKindScratch.[argBase + 1]
                struct (env, MlirValKind.MemRefI8)
            // --- Union Case Constructors (`Some`, `Ok`, `Error`, user DU) ---
            elif byte (a.Nodes.[curLocal].Header &&& 0xFF) = NodeKind.ExprIdent && a.Nodes.[curLocal].Token >= 0 && cnt = 1 &&
                 (let ct = this.ResolveUnionCaseTag(a.TokenSpan(a.Nodes.[curLocal].Token)) in ct >= 0) then
                let ct = this.ResolveUnionCaseTag(a.TokenSpan(a.Nodes.[curLocal].Token))
                if ct = 1 && spanEq (a.TokenSpan(a.Nodes.[curLocal].Token)) "Some" && this.IsNullNicheViewOptionTy(rev.NodeType.[g]) then
                    let v = this.Coerce(indent, ws.ArgSsaScratch.[argBase], ws.ArgKindScratch.[argBase], MlirValKind.MemRefI8)
                    struct (v, MlirValKind.MemRefI8)
                else
                    let cast = this.AllocHeapBytes(indent, 16)
                    let tagS = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(tagS); w.WriteAscii(" = arith.constant "); w.WriteInt(ct); w.WriteAscii(" : i8\n")
                    this.StoreBytesPortable(indent, cast, 0, tagS, MlirValKind.I8)
                    let argG = baseId + ws.ArgLocalScratch.[argBase]
                    let argS = ws.ArgSsaScratch.[argBase]
                    let argK = ws.ArgKindScratch.[argBase]
                    let canonicalPayK =
                        if argG >= 0 && argG < sn then
                            let pk = classifyPhgType ts regBits rev.NodeType.[argG]
                            if (isIntKind argK && argK <> MlirValKind.I1 && isIntKind pk) || (argK >= MlirValKind.MemRefI8 && pk >= MlirValKind.MemRefI8) then pk
                            else argK
                        else argK
                    let payS = this.CoerceSigned(indent, argS, argK, canonicalPayK, isUnsignedNode ts rev argG)
                    this.StoreBytesPortable(indent, cast, 8, payS, canonicalPayK)
                    struct (cast, MlirValKind.MemRefI8)
            // --- Polymorphic Non-Recursive Top-Level Function: inline monomorphization with concrete call-site arg kinds & types! ---
            elif isTopFnTarget && depth < 24 && this.IsPolymorphicNonRecursiveFn(targetG) then
                let tf = int rev.NodeFile.[targetG]
                let ta = arenas.[tf]
                let tBase = rev.FileNodeBases.[tf]
                let tbn = ta.Nodes.[rev.SyntaxOrigin.[targetG]]
                let thp = ta.Extra.[tbn.Left]
                let tRhs = ta.Extra.[tbn.Left + 1]
                let tpn = ta.Nodes.[thp]
                let savedSsa = Array.zeroCreate<int> cnt
                let savedKind = Array.zeroCreate<byte> cnt
                let savedSlot = Array.zeroCreate<byte> cnt
                let savedTy = Array.zeroCreate<int> cnt
                for i = 0 to cnt - 1 do
                    let pLoc = ta.Extra.[tpn.Left + 1 + i]
                    let pG = tBase + pLoc
                    savedSsa.[i] <- ws.DefSsa.[pG]; savedKind.[i] <- ws.DefKind.[pG]; savedSlot.[i] <- ws.DefIsSlot.[pG]; savedTy.[i] <- ws.DefTypeOverride.[pG]
                    this.BindPatternToSsa(tf, pLoc, ws.ArgSsaScratch.[argBase + i], ws.ArgKindScratch.[argBase + i], 0uy)
                    let argLoc = ws.ArgLocalScratch.[argBase + i]
                    if argLoc >= 0 && argLoc < a.NodeCount then
                        this.BindPatternTypeOverride(tf, pLoc, rev.NodeType.[baseId + argLoc])
                let struct (inS, inK) = this.EmitExpr(tBase + tRhs, indent, depth + 1)
                for i = 0 to cnt - 1 do
                    let pLoc = ta.Extra.[tpn.Left + 1 + i]
                    let pG = tBase + pLoc
                    ws.DefSsa.[pG] <- savedSsa.[i]; ws.DefKind.[pG] <- savedKind.[i]; ws.DefIsSlot.[pG] <- savedSlot.[i]; ws.DefTypeOverride.[pG] <- savedTy.[i]
                struct (inS, inK)
            // --- Direct Top-Level Function Call (exact arity) ---
            elif isTopFnTarget then
                let pStart = ws.FnParamStart.[targetG]
                for i = 0 to cnt - 1 do
                    let pk = ws.FnParamKinds.[pStart + i]
                    let argG = baseId + ws.ArgLocalScratch.[argBase + i]
                    ws.ArgSsaScratch.[argBase + i] <- this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + i], ws.ArgKindScratch.[argBase + i], pk, isUnsignedNode ts rev argG)
                    ws.ArgKindScratch.[argBase + i] <- pk
                let rk = ws.FnRetKind.[targetG]
                let callS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(callS); w.WriteAscii(" = func.call ")
                this.WriteBindingSymbol(targetG)
                w.WriteByte('('B)
                for i = 0 to cnt - 1 do
                    if i > 0 then w.WriteAscii(", ")
                    w.WriteSsa(ws.ArgSsaScratch.[argBase + i])
                w.WriteAscii(") : (")
                for i = 0 to cnt - 1 do
                    if i > 0 then w.WriteAscii(", ")
                    writeValKind w ws.ArgKindScratch.[argBase + i]
                w.WriteAscii(") -> "); writeValKind w rk; w.WriteByte('\n'B)
                struct (callS, rk)
            // --- Over-applied Top-Level Function returning a closure (`makeAdder 10 5`) ---
            elif targetG >= 0 && targetG < sn && ws.FnIsTop.[targetG] = 1uy && ws.FnParamCount.[targetG] < cnt && ws.FnRetKind.[targetG] = MlirValKind.MemRefI8 then
                let ar1 = ws.FnParamCount.[targetG]
                let pStart = ws.FnParamStart.[targetG]
                let callS = this.FreshSsa()
                let coerced1 = Array.zeroCreate<int> (max 1 ar1)
                for i = 0 to ar1 - 1 do
                    coerced1.[i] <- this.Coerce(indent, ws.ArgSsaScratch.[argBase + i], ws.ArgKindScratch.[argBase + i], ws.FnParamKinds.[pStart + i])
                w.WriteIndent(indent); w.WriteSsa(callS); w.WriteAscii(" = func.call ")
                this.WriteBindingSymbol(targetG)
                w.WriteByte('('B)
                for i = 0 to ar1 - 1 do
                    if i > 0 then w.WriteAscii(", ")
                    w.WriteSsa(coerced1.[i])
                w.WriteAscii(") : (")
                for i = 0 to ar1 - 1 do
                    if i > 0 then w.WriteAscii(", ")
                    writeValKind w ws.FnParamKinds.[pStart + i]
                w.WriteAscii(") -> memref<?xi8>\n")
                this.EmitInvokeClosure(indent, callS, argBase + ar1, cnt - ar1, nodeMlirK)
            // --- Direct Lifted Local Function Call ---
            elif targetG >= 0 && targetG < sn && ws.FnIsTop.[targetG] = 3uy && ws.FnParamCount.[targetG] = cnt then
                let capStart = ws.LocalFnCapStart.[targetG]
                let capCnt = ws.LocalFnCapCount.[targetG]
                let pStart = ws.FnParamStart.[targetG]
                let totalArgs = capCnt + cnt
                ws.EnsureArgScratch(argBase + totalArgs)
                if argTop < argBase + totalArgs then argTop <- argBase + totalArgs
                for i = cnt - 1 downto 0 do
                    let pk = ws.FnParamKinds.[pStart + i]
                    let argG = baseId + ws.ArgLocalScratch.[argBase + i]
                    ws.ArgSsaScratch.[argBase + capCnt + i] <- this.CoerceSigned(indent, ws.ArgSsaScratch.[argBase + i], ws.ArgKindScratch.[argBase + i], pk, isUnsignedNode ts rev argG)
                    ws.ArgKindScratch.[argBase + capCnt + i] <- pk
                for ci = 0 to capCnt - 1 do
                    let capDef = ws.LiftedCapDefs.[capStart + ci]
                    let capK = ws.LiftedCapKinds.[capStart + ci]
                    let cs =
                        if ws.DefSsa.[capDef] >= 0 then
                            let struct (ds, dk) = this.ReadDefSsa(indent, capDef)
                            this.CoerceSigned(indent, ds, dk, capK, isUnsignedNode ts rev capDef)
                        else this.EmitZeroValue(indent, capK)
                    ws.ArgSsaScratch.[argBase + ci] <- cs
                    ws.ArgKindScratch.[argBase + ci] <- capK
                let rk = ws.FnRetKind.[targetG]
                let callS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(callS); w.WriteAscii(" = func.call @__local_"); w.WriteInt(targetG)
                w.WriteByte('('B)
                for i = 0 to totalArgs - 1 do
                    if i > 0 then w.WriteAscii(", ")
                    w.WriteSsa(ws.ArgSsaScratch.[argBase + i])
                w.WriteAscii(") : (")
                for i = 0 to totalArgs - 1 do
                    if i > 0 then w.WriteAscii(", ")
                    writeValKind w ws.ArgKindScratch.[argBase + i]
                w.WriteAscii(") -> "); writeValKind w rk; w.WriteByte('\n'B)
                struct (callS, rk)
            // --- Closure / First-Class Function Invocation ---
            else
                let hk = rev.NodeKind.[headG]
                let canBeClosure =
                    if hk = NodeKind.ExprIdent || hk = NodeKind.ExprLongIdent then
                        let rt = rev.RefTarget.[headG]
                        rt >= 0 && rt < sn && (ws.DefSsa.[rt] >= 0 || ws.FnIsTop.[rt] = 1uy || ws.FnIsTop.[rt] = 3uy)
                    else true
                if canBeClosure then
                    let struct (closS, closK) = this.EmitExpr(headG, indent, depth + 1)
                    if closK = MlirValKind.MemRefI8 then
                        let headDef = rev.RefTarget.[headG]
                        let ov = if headDef >= 0 && headDef < sn then ws.DefRetKindOverride.[headDef] else 255uy
                        let callResK =
                            if ov = 254uy then MlirValKind.MemRefI8
                            elif ov <> 255uy then ov
                            else nodeMlirK
                        let res = this.EmitInvokeClosure(indent, closS, argBase, cnt, callResK)
                        if ov = 254uy && cnt >= 1 then lastEmittedRetKind <- ws.ArgKindScratch.[argBase]
                        res
                    else
                        this.RecordUnsupported(g, "unresolved non-callable application head")
                        let s = this.EmitZeroValue(indent, nodeMlirK)
                        struct (s, nodeMlirK)
                else
                    // Describe the unresolved callee token if available for crisp diagnostics
                    let calleeDesc =
                        if curLocal >= 0 && curLocal < a.NodeCount then
                            let cn = a.Nodes.[curLocal]
                            if cn.Token >= 0 && cn.Token < a.TokenCount then
                                System.Text.Encoding.UTF8.GetString(a.TokenSpan(cn.Token))
                            elif byte (cn.Header &&& 0xFF) = NodeKind.ExprLongIdent && cn.Right >= 2 then
                                let t0 = a.Extra.[cn.Left + cn.Right - 2]
                                let t1 = a.Extra.[cn.Left + cn.Right - 1]
                                if t0 >= 0 && t0 < a.TokenCount && t1 >= 0 && t1 < a.TokenCount then
                                    $"{System.Text.Encoding.UTF8.GetString(a.TokenSpan(t0))}.{System.Text.Encoding.UTF8.GetString(a.TokenSpan(t1))}"
                                else "qualified-call"
                            elif byte (cn.Header &&& 0xFF) = NodeKind.ExprDotGet && cn.Left >= 0 && cn.Left < a.NodeCount then
                                let t0 = a.Nodes.[cn.Left].Token
                                let t1 = if cn.Right >= 0 && cn.Right < a.NodeCount then a.Nodes.[cn.Right].Token else cn.Token
                                if t0 >= 0 && t0 < a.TokenCount && t1 >= 0 && t1 < a.TokenCount then
                                    $"{System.Text.Encoding.UTF8.GetString(a.TokenSpan(t0))}.{System.Text.Encoding.UTF8.GetString(a.TokenSpan(t1))}"
                                else "dot-call"
                            else "call"
                        else "call"
                    this.RecordUnsupported(g, $"unsupported or unresolved call '{calleeDesc}' (arity {cnt})")
                    let s = this.EmitZeroValue(indent, nodeMlirK)
                    struct (s, nodeMlirK)

    /// Emit expression node `g` in direct postorder, returning `struct (ssaId * valKind)`.
    /// Emit a decision-tree `scf.index_switch` match (shared between `ExprMatch` and `ExprMatchLambda`),
    /// supporting DU payload bindings, tuple payload destructuring, and `PatConst` string/int DU sub-patterns (`| Primitive "int" -> ...`).
    member private this.EmitMatchDecision(f: int, g: int, clausesLoc: int, scrutLoc: int, scrutS: int, scrutK: byte, resK: byte, indent: int, depth: int) : struct (int * byte) =
        let a = arenas.[f]
        let baseId = rev.FileNodeBases.[f]
        let planIdx = ws.MatchPlanByNode.[g]
        if planIdx >= 0 && planIdx < rev.Decisions.PlanCount then
            let plan = rev.Decisions.Plans.[planIdx]
            let scrutIsNullNicheViewOpt =
                scrutK = MlirValKind.MemRefI8 &&
                scrutLoc >= 0 && scrutLoc < a.NodeCount &&
                this.IsNullNicheViewOptionNode(baseId + scrutLoc)
            let selIdx =
                if isIntKind scrutK then this.Coerce(indent, scrutS, scrutK, MlirValKind.Index)
                elif scrutIsNullNicheViewOpt then
                    let isSome = this.EmitNullViewIsSome(indent, scrutS)
                    let c1 = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : index\n")
                    let c0 = this.EmitZeroValue(indent, MlirValKind.Index)
                    let sel = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(sel); w.WriteAscii(" = arith.select "); w.WriteSsa(isSome); w.WriteAscii(", "); w.WriteSsa(c1); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : index\n")
                    sel
                elif scrutK = MlirValKind.MemRefI8 then
                    let tag8 = this.LoadBytesPortable(indent, scrutS, 0, MlirValKind.I8)
                    this.Coerce(indent, tag8, MlirValKind.I8, MlirValKind.Index)
                else this.EmitZeroValue(indent, MlirValKind.Index)
            let dNodes = rev.Decisions.Nodes
            let mutable hasGuardOrStr = plan.HasGuards
            let mutable chkCur = plan.RootDecisionIdx
            let mutable chkSteps = 0
            while chkCur >= 0 && chkCur < rev.Decisions.NodeCount && chkSteps < 64 && not hasGuardOrStr do
                let cdn = dNodes.[chkCur]
                if cdn.Kind = PhgDecisionKind.SwitchStr || cdn.Kind = PhgDecisionKind.GuardCheck then
                    hasGuardOrStr <- true
                elif cdn.TrueTarget >= 0 && cdn.TrueTarget < rev.Decisions.NodeCount &&
                     (cdn.Kind = PhgDecisionKind.SwitchTag || cdn.Kind = PhgDecisionKind.SwitchInt || cdn.Kind = PhgDecisionKind.SwitchBool) &&
                     dNodes.[cdn.TrueTarget].Kind = PhgDecisionKind.GuardCheck then
                    hasGuardOrStr <- true
                chkCur <- cdn.FalseTarget
                chkSteps <- chkSteps + 1

            let resolveClauseDuTag (patLoc: int) : int =
                if patLoc < 0 || patLoc >= a.NodeCount then -1
                else
                    let pn = a.Nodes.[patLoc]
                    let ctorTok =
                        match byte (pn.Header &&& 0xFF) with
                        | NodeKind.PatNamed -> pn.Token
                        | NodeKind.PatLongIdent ->
                            let fl = byte ((pn.Header >>> 8) &&& 0xFF)
                            if fl = 0uy && pn.Right >= 1 then a.Extra.[pn.Left + pn.Right - 1]
                            elif pn.Right >= 1 then
                                let h = a.Extra.[pn.Left]
                                if h >= 0 && h < a.NodeCount then
                                    let hn = a.Nodes.[h]
                                    if byte (hn.Header &&& 0xFF) = NodeKind.PatLongIdent && hn.Right >= 1 then
                                        a.Extra.[hn.Left + hn.Right - 1]
                                    else hn.Token
                                else pn.Token
                            else pn.Token
                        | _ -> -1
                    if ctorTok >= 0 && ctorTok < a.TokenCount then this.ResolveUnionCaseTag(a.TokenSpan(ctorTok)) else -1

            if hasGuardOrStr then
                let bindClausePat (ind: int) (clauseOrd: int) (isDuTag: bool) (caseVal: int) =
                    if clauseOrd >= 0 && clausesLoc >= 0 && clausesLoc < a.NodeCount then
                        let cn = a.Nodes.[clausesLoc]
                        if clauseOrd < cn.Right then
                            let cl = a.Nodes.[a.Extra.[cn.Left + clauseOrd]]
                            if cl.Right >= 1 then
                                let patLoc = a.Extra.[cl.Left]
                                if isDuTag && scrutK = MlirValKind.MemRefI8 then
                                    let mutable payK = regKind
                                    if patLoc >= 0 && patLoc < a.NodeCount then
                                        let pn = a.Nodes.[patLoc]
                                        if byte (pn.Header &&& 0xFF) = NodeKind.PatLongIdent && byte ((pn.Header >>> 8) &&& 0xFF) <> 0uy && pn.Right >= 2 then
                                            let payPat = a.Extra.[pn.Left + 1]
                                            if payPat >= 0 && payPat < a.NodeCount then
                                                let patTy = ts.Find(rev.NodeType.[baseId + payPat])
                                                let pk = classifyPhgType ts regBits patTy
                                                if pk <= MlirValKind.MemRefF32 then payK <- pk
                                    let payVal =
                                        if scrutIsNullNicheViewOpt then scrutS
                                        else this.LoadBytesPortable(ind, scrutS, 8, payK)
                                    this.BindPatternWithIndent(ind, f, patLoc, payVal, payK, 0uy)
                                else
                                    this.BindPatternWithIndent(ind, f, patLoc, scrutS, scrutK, 0uy)
                let rec emitDecisionTree (dIdx: int) (ind: int) (dDepth: int) : int =
                    if dIdx < 0 || dIdx >= rev.Decisions.NodeCount || dDepth > 64 then
                        this.EmitZeroValue(ind, resK)
                    else
                        let dn = dNodes.[dIdx]
                        match dn.Kind with
                        | PhgDecisionKind.LeafBody ->
                            bindClausePat ind dn.TestValueOrTag false -1
                            if dn.TrueTarget >= 0 && dn.TrueTarget < sn then
                                let struct (bs, bk) = this.EmitExpr(dn.TrueTarget, ind, depth + 1)
                                this.Coerce(ind, bs, bk, resK)
                            else this.EmitZeroValue(ind, resK)
                        | PhgDecisionKind.GuardCheck ->
                            bindClausePat ind dn.TestValueOrTag false -1
                            let condS =
                                if dn.GuardNodeId >= 0 && dn.GuardNodeId < sn then
                                    let struct (gs, gk) = this.EmitExpr(dn.GuardNodeId, ind, depth + 1)
                                    this.Coerce(ind, gs, gk, MlirValKind.I1)
                                else
                                    let ct = this.FreshSsa()
                                    w.WriteIndent(ind); w.WriteSsa(ct); w.WriteAscii(" = arith.constant true\n")
                                    ct
                            let ifR = this.FreshSsa()
                            w.WriteIndent(ind); w.WriteSsa(ifR); w.WriteAscii(" = scf.if "); w.WriteSsa(condS); w.WriteAscii(" -> ("); writeValKind w resK; w.WriteAscii(") {\n")
                            let tS = emitDecisionTree dn.TrueTarget (ind + 1) (dDepth + 1)
                            w.WriteIndent(ind + 1); w.WriteAscii("scf.yield "); w.WriteSsa(tS); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                            w.WriteIndent(ind); w.WriteAscii("} else {\n")
                            let fS = emitDecisionTree dn.FalseTarget (ind + 1) (dDepth + 1)
                            w.WriteIndent(ind + 1); w.WriteAscii("scf.yield "); w.WriteSsa(fS); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                            w.WriteIndent(ind); w.WriteAscii("}\n")
                            ifR
                        | PhgDecisionKind.SwitchStr ->
                            usesStrEq <- true
                            let tokIdx = dn.TestValueOrTag
                            let litBuf =
                                if tokIdx >= 0 && tokIdx < a.TokenCount then
                                    let tok = a.Tokens.[tokIdx]
                                    let rawSp = a.TokenSpan(tokIdx)
                                    let s0 = if rawSp.Length >= 2 && rawSp.[0] = '"'B then tok.Start + 1 else tok.Start
                                    let e0 = if rawSp.Length >= 2 && rawSp.[rawSp.Length - 1] = '"'B then tok.Start + tok.Length - 1 else tok.Start + tok.Length
                                    let len = max 0 (e0 - s0)
                                    let cLen = this.FreshSsa()
                                    w.WriteIndent(ind); w.WriteSsa(cLen); w.WriteAscii(" = arith.constant "); w.WriteInt(len); w.WriteAscii(" : index\n")
                                    let buf = this.FreshSsa()
                                    w.WriteIndent(ind); w.WriteSsa(buf); w.WriteAscii(" = memref.alloc("); w.WriteSsa(cLen); w.WriteAscii(") : memref<?xi8>\n")
                                    for bi = 0 to len - 1 do
                                        let cb = this.FreshSsa()
                                        w.WriteIndent(ind); w.WriteSsa(cb); w.WriteAscii(" = arith.constant "); w.WriteInt(int a.Source.[s0 + bi]); w.WriteAscii(" : i8\n")
                                        let ci = this.FreshSsa()
                                        w.WriteIndent(ind); w.WriteSsa(ci); w.WriteAscii(" = arith.constant "); w.WriteInt(bi); w.WriteAscii(" : index\n")
                                        w.WriteIndent(ind); w.WriteAscii("memref.store "); w.WriteSsa(cb); w.WriteAscii(", "); w.WriteSsa(buf); w.WriteByte('['B); w.WriteSsa(ci); w.WriteAscii("] : memref<?xi8>\n")
                                    buf
                                else this.EmitZeroValue(ind, MlirValKind.MemRefI8)
                            let sBuf = this.Coerce(ind, scrutS, scrutK, MlirValKind.MemRefI8)
                            let eqS = this.FreshSsa()
                            w.WriteIndent(ind); w.WriteSsa(eqS); w.WriteAscii(" = func.call @__phg_str_eq(")
                            w.WriteSsa(sBuf); w.WriteAscii(", "); w.WriteSsa(litBuf); w.WriteAscii(") : (memref<?xi8>, memref<?xi8>) -> i1\n")
                            let ifR = this.FreshSsa()
                            w.WriteIndent(ind); w.WriteSsa(ifR); w.WriteAscii(" = scf.if "); w.WriteSsa(eqS); w.WriteAscii(" -> ("); writeValKind w resK; w.WriteAscii(") {\n")
                            let tS = emitDecisionTree dn.TrueTarget (ind + 1) (dDepth + 1)
                            w.WriteIndent(ind + 1); w.WriteAscii("scf.yield "); w.WriteSsa(tS); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                            w.WriteIndent(ind); w.WriteAscii("} else {\n")
                            let fS = emitDecisionTree dn.FalseTarget (ind + 1) (dDepth + 1)
                            w.WriteIndent(ind + 1); w.WriteAscii("scf.yield "); w.WriteSsa(fS); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                            w.WriteIndent(ind); w.WriteAscii("}\n")
                            ifR
                        | PhgDecisionKind.SwitchTag | PhgDecisionKind.SwitchInt | PhgDecisionKind.SwitchBool ->
                            let mutable caseVal = dn.TestValueOrTag
                            let trueNode = if dn.TrueTarget >= 0 && dn.TrueTarget < rev.Decisions.NodeCount then dNodes.[dn.TrueTarget] else dn
                            let clauseOrd =
                                if trueNode.Kind = PhgDecisionKind.LeafBody || trueNode.Kind = PhgDecisionKind.GuardCheck then trueNode.TestValueOrTag
                                else -1
                            if dn.Kind = PhgDecisionKind.SwitchTag && clausesLoc >= 0 && clausesLoc < a.NodeCount && clauseOrd >= 0 then
                                let cn = a.Nodes.[clausesLoc]
                                if clauseOrd < cn.Right then
                                    let cl = a.Nodes.[a.Extra.[cn.Left + clauseOrd]]
                                    if cl.Right >= 1 then
                                        let resolved = resolveClauseDuTag a.Extra.[cl.Left]
                                        if resolved >= 0 then caseVal <- resolved
                            let cCase = this.FreshSsa()
                            w.WriteIndent(ind); w.WriteSsa(cCase); w.WriteAscii(" = arith.constant "); w.WriteInt(caseVal); w.WriteAscii(" : index\n")
                            let eqS = this.FreshSsa()
                            w.WriteIndent(ind); w.WriteSsa(eqS); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(selIdx); w.WriteAscii(", "); w.WriteSsa(cCase); w.WriteAscii(" : index\n")
                            let ifR = this.FreshSsa()
                            w.WriteIndent(ind); w.WriteSsa(ifR); w.WriteAscii(" = scf.if "); w.WriteSsa(eqS); w.WriteAscii(" -> ("); writeValKind w resK; w.WriteAscii(") {\n")
                            if dn.Kind = PhgDecisionKind.SwitchTag then
                                bindClausePat (ind + 1) clauseOrd true caseVal
                            let tS =
                                if trueNode.Kind = PhgDecisionKind.GuardCheck then
                                    let condS =
                                        if trueNode.GuardNodeId >= 0 && trueNode.GuardNodeId < sn then
                                            let struct (gs, gk) = this.EmitExpr(trueNode.GuardNodeId, ind + 1, depth + 1)
                                            this.Coerce(ind + 1, gs, gk, MlirValKind.I1)
                                        else
                                            let ct = this.FreshSsa()
                                            w.WriteIndent(ind + 1); w.WriteSsa(ct); w.WriteAscii(" = arith.constant true\n")
                                            ct
                                    let gIf = this.FreshSsa()
                                    w.WriteIndent(ind + 1); w.WriteSsa(gIf); w.WriteAscii(" = scf.if "); w.WriteSsa(condS); w.WriteAscii(" -> ("); writeValKind w resK; w.WriteAscii(") {\n")
                                    let gtS =
                                        if trueNode.TrueTarget >= 0 && trueNode.TrueTarget < rev.Decisions.NodeCount then
                                            let bNode = dNodes.[trueNode.TrueTarget]
                                            if bNode.TrueTarget >= 0 && bNode.TrueTarget < sn then
                                                let struct (bs, bk) = this.EmitExpr(bNode.TrueTarget, ind + 2, depth + 1)
                                                this.Coerce(ind + 2, bs, bk, resK)
                                            else this.EmitZeroValue(ind + 2, resK)
                                        else this.EmitZeroValue(ind + 2, resK)
                                    w.WriteIndent(ind + 2); w.WriteAscii("scf.yield "); w.WriteSsa(gtS); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                                    w.WriteIndent(ind + 1); w.WriteAscii("} else {\n")
                                    let gfS = emitDecisionTree dn.FalseTarget (ind + 2) (dDepth + 1)
                                    w.WriteIndent(ind + 2); w.WriteAscii("scf.yield "); w.WriteSsa(gfS); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                                    w.WriteIndent(ind + 1); w.WriteAscii("}\n")
                                    gIf
                                else
                                    if trueNode.Kind = PhgDecisionKind.LeafBody && trueNode.TrueTarget >= 0 && trueNode.TrueTarget < sn then
                                        let struct (bs, bk) = this.EmitExpr(trueNode.TrueTarget, ind + 1, depth + 1)
                                        this.Coerce(ind + 1, bs, bk, resK)
                                    else emitDecisionTree dn.TrueTarget (ind + 1) (dDepth + 1)
                            w.WriteIndent(ind + 1); w.WriteAscii("scf.yield "); w.WriteSsa(tS); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                            w.WriteIndent(ind); w.WriteAscii("} else {\n")
                            let fS = emitDecisionTree dn.FalseTarget (ind + 1) (dDepth + 1)
                            w.WriteIndent(ind + 1); w.WriteAscii("scf.yield "); w.WriteSsa(fS); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                            w.WriteIndent(ind); w.WriteAscii("}\n")
                            ifR
                        | _ -> this.EmitZeroValue(ind, resK)
                let treeRes = emitDecisionTree plan.RootDecisionIdx indent 0
                struct (treeRes, resK)
            else
            let resS = this.FreshSsa()
            // Pre-locate default body `defBodyG` and clause ordinal `defClauseOrd` by scanning the decision chain once
            let mutable defBodyG = -1
            let mutable defClauseOrd = -1
            let mutable scanCur = plan.RootDecisionIdx
            let mutable scanSteps = 0
            while scanCur >= 0 && scanCur < rev.Decisions.NodeCount && scanSteps < 64 do
                let sdn = dNodes.[scanCur]
                match sdn.Kind with
                | PhgDecisionKind.SwitchTag | PhgDecisionKind.SwitchInt | PhgDecisionKind.SwitchBool ->
                    scanCur <- sdn.FalseTarget
                | PhgDecisionKind.LeafBody ->
                    defBodyG <- sdn.TrueTarget
                    defClauseOrd <- sdn.TestValueOrTag
                    scanCur <- -1
                | PhgDecisionKind.GuardCheck ->
                    if sdn.TrueTarget >= 0 && sdn.TrueTarget < rev.Decisions.NodeCount then
                        defBodyG <- dNodes.[sdn.TrueTarget].TrueTarget
                        defClauseOrd <- dNodes.[sdn.TrueTarget].TestValueOrTag
                    scanCur <- -1
                | _ -> scanCur <- -1
                scanSteps <- scanSteps + 1

            w.WriteIndent(indent); w.WriteSsa(resS); w.WriteAscii(" = scf.index_switch "); w.WriteSsa(selIdx)
            w.WriteAscii(" -> "); writeValKind w resK; w.WriteByte('\n'B)
            let mutable cur = plan.RootDecisionIdx
            let mutable steps = 0
            let mutable seenCaseCount = 0
            while cur >= 0 && cur < rev.Decisions.NodeCount && steps < 32 do
                let dn = dNodes.[cur]
                match dn.Kind with
                | PhgDecisionKind.SwitchTag | PhgDecisionKind.SwitchInt | PhgDecisionKind.SwitchBool ->
                    let mutable caseVal = dn.TestValueOrTag
                    let trueNode = if dn.TrueTarget >= 0 && dn.TrueTarget < rev.Decisions.NodeCount then dNodes.[dn.TrueTarget] else dn
                    let clauseOrd = if trueNode.Kind = PhgDecisionKind.LeafBody then trueNode.TestValueOrTag else -1
                    if dn.Kind = PhgDecisionKind.SwitchTag && clausesLoc >= 0 && clausesLoc < a.NodeCount && clauseOrd >= 0 then
                        let cn = a.Nodes.[clausesLoc]
                        if clauseOrd < cn.Right then
                            let cl = a.Nodes.[a.Extra.[cn.Left + clauseOrd]]
                            if cl.Right >= 1 then
                                let resolved = resolveClauseDuTag a.Extra.[cl.Left]
                                if resolved >= 0 then caseVal <- resolved
                    let mutable isDup = false
                    for ci = 0 to seenCaseCount - 1 do
                        if ws.SwitchCaseScratch.[ci] = caseVal then isDup <- true
                    if not isDup && seenCaseCount < ws.SwitchCaseScratch.Length then
                        ws.SwitchCaseScratch.[seenCaseCount] <- caseVal
                        seenCaseCount <- seenCaseCount + 1
                        let armBodyG =
                            if trueNode.Kind = PhgDecisionKind.LeafBody then trueNode.TrueTarget
                            elif trueNode.Kind = PhgDecisionKind.GuardCheck && trueNode.TrueTarget >= 0 then dNodes.[trueNode.TrueTarget].TrueTarget
                            else -1
                        w.WriteIndent(indent); w.WriteAscii("case "); w.WriteInt(caseVal); w.WriteAscii(" {\n")
                        // Check if this DU constructor clause matches a literal `PatConst` payload (e.g. `| Primitive "int" -> ... | Primitive "string" -> ...`)
                        let mutable handledConstSubPats = false
                        if dn.Kind = PhgDecisionKind.SwitchTag && scrutK = MlirValKind.MemRefI8 && clausesLoc >= 0 && clausesLoc < a.NodeCount && clauseOrd >= 0 then
                            let cn = a.Nodes.[clausesLoc]
                            if clauseOrd < cn.Right then
                                let cl0 = a.Nodes.[a.Extra.[cn.Left + clauseOrd]]
                                if cl0.Right >= 1 then
                                    let p0 = a.Extra.[cl0.Left]
                                    if p0 >= 0 && p0 < a.NodeCount then
                                        let pn0 = a.Nodes.[p0]
                                        if byte (pn0.Header &&& 0xFF) = NodeKind.PatLongIdent && byte ((pn0.Header >>> 8) &&& 0xFF) <> 0uy && pn0.Right >= 2 then
                                            let payP0 = a.Extra.[pn0.Left + 1]
                                            if payP0 >= 0 && payP0 < a.NodeCount && byte (a.Nodes.[payP0].Header &&& 0xFF) = NodeKind.PatConst then
                                                handledConstSubPats <- true
                                                let tok0 = a.Nodes.[payP0].Token
                                                let isStrPay = tok0 >= 0 && tok0 < a.TokenCount && (a.Tokens.[tok0].Kind = TokKind.String || a.Tokens.[tok0].Kind = TokKind.InterpFull)
                                                let payK = if isStrPay then MlirValKind.MemRefI8 else regKind
                                                let payVal = this.LoadBytesPortable(indent + 1, scrutS, 8, payK)
                                                // Collect all clauses matching this DU `caseVal` with `PatConst` payloads
                                                let subClauses = ResizeArray<struct (int * int)>(4)
                                                let mutable subFallbackG = defBodyG
                                                for cj = clauseOrd to cn.Right - 1 do
                                                    let clj = a.Nodes.[a.Extra.[cn.Left + cj]]
                                                    if clj.Right >= 2 then
                                                        let pj = a.Extra.[clj.Left]
                                                        let bj = baseId + a.Extra.[clj.Left + clj.Right - 1]
                                                        if resolveClauseDuTag pj = caseVal then
                                                            let pnj = a.Nodes.[pj]
                                                            if byte (pnj.Header &&& 0xFF) = NodeKind.PatLongIdent && byte ((pnj.Header >>> 8) &&& 0xFF) <> 0uy && pnj.Right >= 2 then
                                                                let payPj = a.Extra.[pnj.Left + 1]
                                                                if payPj >= 0 && payPj < a.NodeCount && byte (a.Nodes.[payPj].Header &&& 0xFF) = NodeKind.PatConst then
                                                                    subClauses.Add(struct (payPj, bj))
                                                                elif subFallbackG = defBodyG then
                                                                    subFallbackG <- bj
                                                let rec emitSubChain (idx: int) (ind: int) : int =
                                                    if idx >= subClauses.Count then
                                                        if subFallbackG >= 0 && subFallbackG < sn then
                                                            let struct (bs, bk) = this.EmitExpr(subFallbackG, ind, depth + 1)
                                                            this.Coerce(ind, bs, bk, resK)
                                                        else this.EmitZeroValue(ind, resK)
                                                    else
                                                        let struct (patConstLoc, bodyG) = subClauses.[idx]
                                                        let cmpS =
                                                            if isStrPay then
                                                                usesStrEq <- true
                                                                let poolId = rev.StringPoolId.[baseId + patConstLoc]
                                                                let rawLen = if poolId >= 0 && poolId < rev.Strings.EntryCount then rev.Strings.GetSpan(poolId).Length else 0
                                                                let gLen = rawLen + 1
                                                                let gRef = this.FreshSsa()
                                                                w.WriteIndent(ind); w.WriteSsa(gRef); w.WriteAscii(" = memref.get_global @str_"); w.WriteInt(max 0 poolId)
                                                                w.WriteAscii(" : memref<"); w.WriteInt(gLen); w.WriteAscii("xi8>\n")
                                                                let svRef = this.FreshSsa()
                                                                w.WriteIndent(ind); w.WriteSsa(svRef); w.WriteAscii(" = memref.subview "); w.WriteSsa(gRef)
                                                                w.WriteAscii("[0]["); w.WriteInt(rawLen); w.WriteAscii("][1] : memref<"); w.WriteInt(gLen); w.WriteAscii("xi8> to memref<"); w.WriteInt(rawLen); w.WriteAscii("xi8>\n")
                                                                let litBuf = this.FreshSsa()
                                                                w.WriteIndent(ind); w.WriteSsa(litBuf); w.WriteAscii(" = memref.cast "); w.WriteSsa(svRef)
                                                                w.WriteAscii(" : memref<"); w.WriteInt(rawLen); w.WriteAscii("xi8> to memref<?xi8>\n")
                                                                let eqS = this.FreshSsa()
                                                                w.WriteIndent(ind); w.WriteSsa(eqS); w.WriteAscii(" = func.call @__phg_str_eq(")
                                                                w.WriteSsa(payVal); w.WriteAscii(", "); w.WriteSsa(litBuf); w.WriteAscii(") : (memref<?xi8>, memref<?xi8>) -> i1\n")
                                                                eqS
                                                            else
                                                                let tok = a.Nodes.[patConstLoc].Token
                                                                let mutable iv = 0L
                                                                if tok >= 0 && tok < a.TokenCount then
                                                                    let tk = a.Tokens.[tok]
                                                                    tryParseInt64Lit a.Source tk.Start tk.Length &iv |> ignore
                                                                let cLit = this.FreshSsa()
                                                                w.WriteIndent(ind); w.WriteSsa(cLit); w.WriteAscii(" = arith.constant "); w.WriteInt64(iv); w.WriteAscii(" : "); writeValKind w regKind; w.WriteByte('\n'B)
                                                                let eqS = this.FreshSsa()
                                                                w.WriteIndent(ind); w.WriteSsa(eqS); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(payVal); w.WriteAscii(", "); w.WriteSsa(cLit); w.WriteAscii(" : "); writeValKind w regKind; w.WriteByte('\n'B)
                                                                eqS
                                                        let ifR = this.FreshSsa()
                                                        w.WriteIndent(ind); w.WriteSsa(ifR); w.WriteAscii(" = scf.if "); w.WriteSsa(cmpS); w.WriteAscii(" -> ("); writeValKind w resK; w.WriteAscii(") {\n")
                                                        let struct (ts0, tk0) = this.EmitExpr(bodyG, ind + 1, depth + 1)
                                                        let tc0 = this.Coerce(ind + 1, ts0, tk0, resK)
                                                        w.WriteIndent(ind + 1); w.WriteAscii("scf.yield "); w.WriteSsa(tc0); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                                                        w.WriteIndent(ind); w.WriteAscii("} else {\n")
                                                        let elseS = emitSubChain (idx + 1) (ind + 1)
                                                        w.WriteIndent(ind + 1); w.WriteAscii("scf.yield "); w.WriteSsa(elseS); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                                                        w.WriteIndent(ind); w.WriteAscii("}\n")
                                                        ifR
                                                let chainS = emitSubChain 0 (indent + 1)
                                                w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(chainS); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                                                w.WriteIndent(indent); w.WriteAscii("}\n")
                        if not handledConstSubPats then
                            if clausesLoc >= 0 && clausesLoc < a.NodeCount && clauseOrd >= 0 then
                                let cn = a.Nodes.[clausesLoc]
                                if clauseOrd < cn.Right then
                                    let cl = a.Nodes.[a.Extra.[cn.Left + clauseOrd]]
                                    if cl.Right >= 1 && scrutK = MlirValKind.MemRefI8 then
                                        let patLoc = a.Extra.[cl.Left]
                                        let mutable payK = regKind
                                        if patLoc >= 0 && patLoc < a.NodeCount then
                                            let pn = a.Nodes.[patLoc]
                                            if byte (pn.Header &&& 0xFF) = NodeKind.PatLongIdent && byte ((pn.Header >>> 8) &&& 0xFF) <> 0uy && pn.Right >= 2 then
                                                let payPat = a.Extra.[pn.Left + 1]
                                                if payPat >= 0 && payPat < a.NodeCount then
                                                    let patTy = ts.Find(rev.NodeType.[baseId + payPat])
                                                    if ts.Kinds.[patTy] = PhgTypeKind.TypeVar && scrutLoc >= 0 then
                                                        let scrutDef = rev.RefTarget.[baseId + scrutLoc]
                                                        let ovTy = if scrutDef >= 0 && scrutDef < sn && ws.DefTypeOverride.[scrutDef] >= 0 then ts.Find(ws.DefTypeOverride.[scrutDef]) else ts.Find(rev.NodeType.[baseId + scrutLoc])
                                                        if ts.Kinds.[ovTy] = PhgTypeKind.Option then
                                                            payK <- classifyPhgType ts regBits ts.Data0.[ovTy]
                                                        elif ts.Kinds.[ovTy] = PhgTypeKind.Result then
                                                            payK <- classifyPhgType ts regBits (if caseVal = 0 then ts.Data0.[ovTy] else ts.Data1.[ovTy])
                                                    else
                                                        let pk = classifyPhgType ts regBits patTy
                                                        if pk <= MlirValKind.MemRefF32 then payK <- pk
                                        let payVal =
                                            if scrutIsNullNicheViewOpt then scrutS
                                            else this.LoadBytesPortable(indent + 1, scrutS, 8, payK)
                                        this.BindPatternWithIndent(indent + 1, f, patLoc, payVal, payK, 0uy)
                            let armS =
                                if armBodyG >= 0 && armBodyG < sn then
                                    let struct (bs, bk) = this.EmitExpr(armBodyG, indent + 1, depth + 1)
                                    this.Coerce(indent + 1, bs, bk, resK)
                                else this.EmitZeroValue(indent + 1, resK)
                            w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(armS); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                            w.WriteIndent(indent); w.WriteAscii("}\n")
                    cur <- dn.FalseTarget
                | PhgDecisionKind.LeafBody | PhgDecisionKind.GuardCheck -> cur <- -1
                | _ -> cur <- -1
                steps <- steps + 1
            w.WriteIndent(indent); w.WriteAscii("default {\n")
            if defClauseOrd >= 0 && clausesLoc >= 0 && clausesLoc < a.NodeCount then
                let cn = a.Nodes.[clausesLoc]
                if defClauseOrd < cn.Right then
                    let cl = a.Nodes.[a.Extra.[cn.Left + defClauseOrd]]
                    if cl.Right >= 1 then
                        this.BindPatternWithIndent(indent + 1, f, a.Extra.[cl.Left], scrutS, scrutK, 0uy)
            let defS =
                if defBodyG >= 0 && defBodyG < sn then
                    let struct (bs, bk) = this.EmitExpr(defBodyG, indent + 1, depth + 1)
                    this.Coerce(indent + 1, bs, bk, resK)
                else this.EmitZeroValue(indent + 1, resK)
            w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(defS); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
            w.WriteIndent(indent); w.WriteAscii("}\n")
            struct (resS, resK)
        else
            let s = this.EmitZeroValue(indent, resK)
            struct (s, resK)

    member private this.EmitExpr(g: int, indent: int, depth: int) : struct (int * byte) =
        if g < 0 || g >= sn then
            let s = this.EmitZeroValue(indent, regKind)
            struct (s, regKind)
        elif depth > 192 then
            this.RecordUnsupported(g, "expression nesting depth exceeded 192")
            let s = this.EmitZeroValue(indent, regKind)
            struct (s, regKind)
        else
            let f = int rev.NodeFile.[g]
            let a = arenas.[f]
            let baseId = rev.FileNodeBases.[f]
            let loc = rev.SyntaxOrigin.[g]
            let n = a.Nodes.[loc]
            let k = rev.NodeKind.[g]
            let nodeMlirK = classifyNodeMlirKind rev ts regBits g

            match k with
            | NodeKind.ExprUnit ->
                let s = this.EmitZeroValue(indent, MlirValKind.I32)
                struct (s, MlirValKind.I32)

            | NodeKind.ExprBool ->
                let isTrue = n.Token >= 0 && n.Token < a.TokenCount && a.Tokens.[n.Token].Kind = TokKind.KwTrue
                let s = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(s)
                if isTrue then w.WriteAscii(" = arith.constant true\n")
                else w.WriteAscii(" = arith.constant false\n")
                struct (s, MlirValKind.I1)

            | NodeKind.ExprConst | NodeKind.ExprConstMeasure ->
                let spId = rev.StringPoolId.[g]
                if spId >= 0 && spId < rev.Strings.EntryCount then
                    let rawLen = rev.Strings.EntryLen.[spId]
                    let gLen = rawLen + 1
                    let gSsa = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(gSsa); w.WriteAscii(" = memref.get_global @str_"); w.WriteInt(spId)
                    w.WriteAscii(" : memref<"); w.WriteInt(gLen); w.WriteAscii("xi8>\n")
                    let svSsa = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(svSsa); w.WriteAscii(" = memref.subview "); w.WriteSsa(gSsa)
                    w.WriteAscii("[0]["); w.WriteInt(rawLen); w.WriteAscii("][1] : memref<"); w.WriteInt(gLen); w.WriteAscii("xi8> to memref<"); w.WriteInt(rawLen); w.WriteAscii("xi8>\n")
                    let castSsa = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(castSsa); w.WriteAscii(" = memref.cast "); w.WriteSsa(svSsa)
                    w.WriteAscii(" : memref<"); w.WriteInt(rawLen); w.WriteAscii("xi8> to memref<?xi8>\n")
                    struct (castSsa, MlirValKind.MemRefI8)
                elif n.Token >= 0 && n.Token < a.TokenCount then
                    let tok = a.Tokens.[n.Token]
                    match tok.Kind with
                    | TokKind.Int ->
                        let mutable iv = 0L
                        tryParseInt64Lit a.Source tok.Start tok.Length &iv |> ignore
                        let rawTargetK = if isIntKind nodeMlirK || nodeMlirK = MlirValKind.Index then nodeMlirK else regKind
                        let targetK =
                            match rawTargetK with
                            | MlirValKind.I8 when iv < -128L || iv > 255L -> regKind
                            | MlirValKind.I16 when iv < -32768L || iv > 65535L -> regKind
                            | MlirValKind.I32 when iv < int64 Int32.MinValue || iv > int64 UInt32.MaxValue -> regKind
                            | _ -> rawTargetK
                        let s = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(s); w.WriteAscii(" = arith.constant "); w.WriteInt64(iv)
                        w.WriteAscii(" : "); writeValKind w targetK; w.WriteByte('\n'B)
                        struct (s, targetK)
                    | TokKind.Float ->
                        let mutable fv = 0.0
                        tryParseFloat64Lit a.Source tok.Start tok.Length &fv |> ignore
                        let targetK = if isFloatKind nodeMlirK then nodeMlirK else MlirValKind.F64
                        let s = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(s); w.WriteAscii(" = arith.constant "); w.WriteFloat64(fv)
                        w.WriteAscii(" : "); writeValKind w targetK; w.WriteByte('\n'B)
                        struct (s, targetK)
                    | TokKind.Char ->
                        let ch =
                            if tok.Length >= 4 && a.Source.[tok.Start + 1] = '\\'B then
                                match a.Source.[tok.Start + 2] with
                                | 110uy -> 10L // \n
                                | 114uy -> 13L // \r
                                | 116uy -> 9L  // \t
                                | 92uy  -> 92L // \\
                                | 39uy  -> 39L // \'
                                | 34uy  -> 34L // \"
                                | 48uy  -> 0L  // \0
                                | 98uy  -> 8L  // \b
                                | 97uy  -> 7L  // \a
                                | 102uy -> 12L // \f
                                | 118uy -> 11L // \v
                                | other -> int64 other
                            elif tok.Length >= 2 then int64 a.Source.[tok.Start + 1]
                            else 0L
                        let s = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(s); w.WriteAscii(" = arith.constant "); w.WriteInt64(ch); w.WriteAscii(" : i32\n")
                        struct (s, MlirValKind.I32)
                    | TokKind.KwTrue | TokKind.KwFalse ->
                        let s = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(s)
                        if tok.Kind = TokKind.KwTrue then w.WriteAscii(" = arith.constant true\n")
                        else w.WriteAscii(" = arith.constant false\n")
                        struct (s, MlirValKind.I1)
                    | _ ->
                        let s = this.EmitZeroValue(indent, nodeMlirK)
                        struct (s, nodeMlirK)
                else
                    let s = this.EmitZeroValue(indent, nodeMlirK)
                    struct (s, nodeMlirK)

            | NodeKind.ExprParen | NodeKind.ExprEager ->
                if n.Left >= 0 && n.Left < a.NodeCount then
                    this.EmitExpr(baseId + n.Left, indent, depth + 1)
                else
                    let s = this.EmitZeroValue(indent, nodeMlirK)
                    struct (s, nodeMlirK)

            | NodeKind.ExprTyped ->
                if n.Left >= 0 && n.Left < a.NodeCount then
                    let struct (innerS, innerK) = this.EmitExpr(baseId + n.Left, indent, depth + 1)
                    let c = this.Coerce(indent, innerS, innerK, nodeMlirK)
                    struct (c, nodeMlirK)
                else
                    let s = this.EmitZeroValue(indent, nodeMlirK)
                    struct (s, nodeMlirK)

            | NodeKind.ExprIdent | NodeKind.ExprLongIdent ->
                let qVal = this.ClassifyQualifiedCallDeep(f, loc)
                if qVal = 10 || qVal = 11 || qVal = 12 || qVal = 21 || qVal = 30 || qVal = 31 || qVal = 69 then
                    if qVal = 69 then usesSeqRuntime <- true
                    let env = this.AllocHeapBytes(indent, 16)
                    let tagS = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(tagS); w.WriteAscii(" = arith.constant "); w.WriteInt(30000 + qVal); w.WriteAscii(" : i64\n")
                    this.StoreBytesPortable(indent, env, 0, tagS, MlirValKind.I64)
                    if qVal = 69 then lastEmittedRetKind <- MlirValKind.MemRefI8
                    struct (env, MlirValKind.MemRefI8)
                else
                let defG = rev.RefTarget.[g]
                let isLongIdentLength =
                    k = NodeKind.ExprLongIdent && n.Right >= 2 && (defG < 0 || rev.NodeKind.[defG] <> NodeKind.RecordField) &&
                    (let lt = a.Extra.[n.Left + n.Right - 1] in lt >= 0 && lt < a.TokenCount && spanEq (a.TokenSpan(lt)) "Length")
                if isLongIdentLength then
                    let recvTok = a.Extra.[n.Left]
                    let recvDef =
                        if recvTok >= 0 && recvTok < a.TokenCount then this.FindActiveDefByName(f, a.TokenSpan(recvTok))
                        else -1
                    let mutable curS = -1
                    let mutable curK = MlirValKind.I64
                    let mutable curTy = -1
                    if recvDef >= 0 && ws.DefSsa.[recvDef] >= 0 then
                        let struct (dS, dK) = this.ReadDefSsa(indent, recvDef)
                        curS <- dS; curK <- dK; curTy <- rev.NodeType.[recvDef]
                    if curS >= 0 then
                        for segI = 1 to n.Right - 2 do
                            let fldTok = a.Extra.[n.Left + segI]
                            if curK = MlirValKind.MemRefI8 && fldTok >= 0 && fldTok < a.TokenCount then
                                let struct (off, fk, fTy) = this.ResolveRecordFieldFull(curTy, a.TokenSpan(fldTok))
                                curS <- this.LoadBytesPortable(indent, curS, off, fk)
                                curK <- fk
                                curTy <- fTy
                        if curK >= MlirValKind.MemRefI8 then
                            let c0 = this.EmitZeroValue(indent, MlirValKind.Index)
                            let dimS = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(dimS); w.WriteAscii(" = memref.dim "); w.WriteSsa(curS); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : "); writeValKind w curK; w.WriteByte('\n'B)
                            let lenR = this.Coerce(indent, dimS, MlirValKind.Index, regKind)
                            struct (lenR, regKind)
                        else
                            let s = this.EmitZeroValue(indent, nodeMlirK)
                            struct (s, nodeMlirK)
                    else
                        let s = this.EmitZeroValue(indent, nodeMlirK)
                        struct (s, nodeMlirK)
                elif k = NodeKind.ExprLongIdent && n.Right >= 2 && defG >= 0 && rev.NodeKind.[defG] = NodeKind.RecordField then
                    // Record field projection chain `p.Field`, `c.Person.Name`, or `Mod.value.Field`!
                    let recvTok = a.Extra.[n.Left]
                    let recvDef = if recvTok >= 0 && recvTok < a.TokenCount then this.FindActiveDefByName(f, a.TokenSpan(recvTok)) else -1
                    let mutable curS = -1
                    let mutable curK = MlirValKind.I64
                    let mutable curTy = -1
                    let mutable startFieldIdx = 1
                    if recvDef >= 0 && ws.DefSsa.[recvDef] >= 0 then
                        let struct (dS, dK) = this.ReadDefSsa(indent, recvDef)
                        curS <- dS; curK <- dK; curTy <- rev.NodeType.[recvDef]; startFieldIdx <- 1
                    elif n.Right >= 3 then
                        // Module-qualified 0-arg value receiver (`Mod.val.Field`, e.g. `Spaces.linux.Spaces` / `Config.defaults.Name`)!
                        let mutable matchTop = -1
                        let mutable matchSeg = -1
                        let mutable sIdx = n.Right - 2
                        while sIdx >= 0 && matchTop < 0 do
                            let segTok = a.Extra.[n.Left + sIdx]
                            if segTok >= 0 && segTok < a.TokenCount then
                                let segSpan = a.TokenSpan(segTok)
                                let mutable ti = 0
                                while ti < topFuncCount && matchTop < 0 do
                                    let tg = ws.TopFuncs.[ti]
                                    if ws.FnParamCount.[tg] = 0 && ws.FnRetKind.[tg] = MlirValKind.MemRefI8 then
                                        let tf = int rev.NodeFile.[tg]
                                        let ta = arenas.[tf]
                                        let tbn = ta.Nodes.[rev.SyntaxOrigin.[tg]]
                                        if tbn.Right >= 1 then
                                            let mutable hp = ta.Extra.[tbn.Left]
                                            while hp >= 0 && hp < ta.NodeCount && (byte (ta.Nodes.[hp].Header &&& 0xFF) = NodeKind.PatParen || byte (ta.Nodes.[hp].Header &&& 0xFF) = NodeKind.PatTyped) do
                                                hp <- ta.Nodes.[hp].Left
                                            if hp >= 0 && hp < ta.NodeCount then
                                                let htok = ta.Nodes.[hp].Token
                                                if htok >= 0 && htok < ta.TokenCount && ta.TokenSpan(htok).SequenceEqual(segSpan) then
                                                    matchTop <- tg
                                                    matchSeg <- sIdx
                                    ti <- ti + 1
                            sIdx <- sIdx - 1
                        if matchTop >= 0 then
                            let callS = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(callS); w.WriteAscii(" = func.call ")
                            this.WriteBindingSymbol(matchTop)
                            w.WriteAscii("() : () -> memref<?xi8>\n")
                            curS <- callS; curK <- MlirValKind.MemRefI8; curTy <- rev.NodeType.[matchTop]; startFieldIdx <- matchSeg + 1
                    if curS >= 0 then
                        for segI = startFieldIdx to n.Right - 1 do
                            let fldTok = a.Extra.[n.Left + segI]
                            if curK = MlirValKind.MemRefI8 && fldTok >= 0 && fldTok < a.TokenCount then
                                let struct (off, fk, fTy) = this.ResolveRecordFieldFull(curTy, a.TokenSpan(fldTok))
                                let isLast = (segI = n.Right - 1)
                                let hasConcreteFieldTy = fTy >= 0 && ts.Kinds.[ts.Find(fTy)] <> PhgTypeKind.TypeVar
                                let loadK = if hasConcreteFieldTy || fk >= MlirValKind.MemRefI8 then fk elif isLast && isScalarKind nodeMlirK then nodeMlirK else fk
                                curS <- this.LoadBytesPortable(indent, curS, off, loadK)
                                curK <- loadK
                                curTy <- fTy
                        struct (curS, curK)
                    else
                        let s = this.EmitZeroValue(indent, nodeMlirK)
                        struct (s, nodeMlirK)
                elif defG >= 0 && defG < sn && rev.NodeKind.[defG] <> NodeKind.UnionCase then
                    if ws.DefSsa.[defG] >= 0 then
                        let struct (dS, dK) = this.ReadDefSsa(indent, defG)
                        if k = NodeKind.ExprLongIdent && n.Right >= 2 && dK = MlirValKind.MemRefI8 then
                            let mutable curS = dS
                            let mutable curK = dK
                            let mutable curTy = rev.NodeType.[defG]
                            for segI = 1 to n.Right - 1 do
                                let fldTok = a.Extra.[n.Left + segI]
                                if curK = MlirValKind.MemRefI8 && fldTok >= 0 && fldTok < a.TokenCount then
                                    let struct (off, fk, fTy) = this.ResolveRecordFieldFull(curTy, a.TokenSpan(fldTok))
                                    let isLast = (segI = n.Right - 1)
                                    let hasConcreteFieldTy = fTy >= 0 && ts.Kinds.[ts.Find(fTy)] <> PhgTypeKind.TypeVar
                                    let loadK = if hasConcreteFieldTy || fk >= MlirValKind.MemRefI8 then fk elif isLast && isScalarKind nodeMlirK then nodeMlirK else fk
                                    curS <- this.LoadBytesPortable(indent, curS, off, loadK)
                                    curK <- loadK
                                    curTy <- fTy
                            struct (curS, curK)
                        else struct (dS, dK)
                    elif ws.FnIsTop.[defG] = 2uy then
                        // Module-level `let mutable` global (`memref.global @gmut_<defG> : memref<1xT>`)
                        let gk = ws.FnRetKind.[defG]
                        let gRef = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(gRef); w.WriteAscii(" = memref.get_global @gmut_"); w.WriteInt(defG)
                        w.WriteAscii(" : memref<1x"); writeValKind w gk; w.WriteAscii(">\n")
                        let c0 = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(c0); w.WriteAscii(" = arith.constant 0 : index\n")
                        let ld = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(ld); w.WriteAscii(" = memref.load "); w.WriteSsa(gRef); w.WriteByte('['B); w.WriteSsa(c0); w.WriteAscii("] : memref<1x"); writeValKind w gk; w.WriteAscii(">\n")
                        struct (ld, gk)
                    elif ws.FnIsTop.[defG] = 1uy && ws.FnParamCount.[defG] = 0 then
                        let rk = ws.FnRetKind.[defG]
                        if Bitset.test rev.RangeValid defG && rev.RangeMin.[defG] = rev.RangeMax.[defG] && isIntKind rk then
                            let s = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(s); w.WriteAscii(" = arith.constant ")
                            w.WriteInt64(rev.RangeMin.[defG]); w.WriteAscii(" : "); writeValKind w rk; w.WriteByte('\n'B)
                            struct (s, rk)
                        else
                            let callS = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(callS); w.WriteAscii(" = func.call ")
                            this.WriteBindingSymbol(defG)
                            w.WriteAscii("() : () -> "); writeValKind w rk; w.WriteByte('\n'B)
                            struct (callS, rk)
                    elif ws.FnIsTop.[defG] = 1uy && ws.FnParamCount.[defG] >= 1 then
                        // First-class top-level function value -> box closure tag `10000 + fi`!
                        let mutable fnIdx = -1
                        let mutable fi = 0
                        while fi < topFuncCount && fnIdx < 0 do
                            if ws.TopFuncs.[fi] = defG then fnIdx <- fi
                            fi <- fi + 1
                        if fnIdx >= 0 then
                            let env = this.AllocHeapBytes(indent, 16)
                            let idS = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(idS); w.WriteAscii(" = arith.constant "); w.WriteInt(10000 + fnIdx); w.WriteAscii(" : i64\n")
                            this.StoreBytesPortable(indent, env, 0, idS, MlirValKind.I64)
                            struct (env, MlirValKind.MemRefI8)
                        else
                            let s = this.EmitZeroValue(indent, nodeMlirK)
                            struct (s, nodeMlirK)
                    elif ws.FnIsTop.[defG] = 3uy then
                        // First-class lifted local function value -> box closure tag `20000 + li` + captures!
                        let mutable lIdx = -1
                        let mutable li = 0
                        while li < localFnCount && lIdx < 0 do
                            if ws.LocalFnIds.[li] = defG then lIdx <- li
                            li <- li + 1
                        if lIdx >= 0 then
                            let capStart = ws.LocalFnCapStart.[defG]
                            let capCnt = ws.LocalFnCapCount.[defG]
                            let env = this.AllocHeapBytes(indent, max 16 (8 + capCnt * 8))
                            let idS = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(idS); w.WriteAscii(" = arith.constant "); w.WriteInt(20000 + lIdx); w.WriteAscii(" : i64\n")
                            this.StoreBytesPortable(indent, env, 0, idS, MlirValKind.I64)
                            for ci = 0 to capCnt - 1 do
                                let capDef = ws.LiftedCapDefs.[capStart + ci]
                                let capK = ws.LiftedCapKinds.[capStart + ci]
                                if ws.DefSsa.[capDef] >= 0 then
                                    let struct (ds, dk) = this.ReadDefSsa(indent, capDef)
                                    let cv = this.Coerce(indent, ds, dk, capK)
                                    this.StoreBytesPortable(indent, env, 8 + ci * 8, cv, capK)
                            struct (env, MlirValKind.MemRefI8)
                        else
                            let s = this.EmitZeroValue(indent, nodeMlirK)
                            struct (s, nodeMlirK)
                    else
                        let s = this.EmitZeroValue(indent, nodeMlirK)
                        struct (s, nodeMlirK)
                else
                    // Nullary collection constants (`Map.empty`, `Set.empty`, `List.empty`, `Seq.empty`) & first-class built-ins (`fst`, `snd`, `max`, `min`)
                    let mutable emptyMod = 0
                    if k = NodeKind.ExprLongIdent && n.Right >= 2 then
                        let ms = a.TokenSpan(a.Extra.[n.Left + n.Right - 2])
                        let os = a.TokenSpan(a.Extra.[n.Left + n.Right - 1])
                        if spanEq os "empty" then
                            if spanEq ms "List" || spanEq ms "Seq" then emptyMod <- 1
                            elif spanEq ms "Map" then emptyMod <- 2
                            elif spanEq ms "Set" then emptyMod <- 3
                    let builtinTag =
                        if k = NodeKind.ExprIdent && n.Token >= 0 && n.Token < a.TokenCount then
                            let sp = a.TokenSpan(n.Token)
                            if spanEq sp "fst" then 30201
                            elif spanEq sp "snd" then 30202
                            elif spanEq sp "max" then 30203
                            elif spanEq sp "min" then 30204
                            else 0
                        else 0
                    if emptyMod = 1 then
                        usesListRuntime <- true
                        let r = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__list_empty() : () -> memref<?xi8>\n")
                        struct (r, MlirValKind.MemRefI8)
                    elif emptyMod = 2 then
                        usesMapRuntime <- true
                        let r = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__map_empty() : () -> memref<?xi8>\n")
                        struct (r, MlirValKind.MemRefI8)
                    elif emptyMod = 3 then
                        usesSetRuntime <- true
                        let r = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__set_empty() : () -> memref<?xi8>\n")
                        struct (r, MlirValKind.MemRefI8)
                    elif builtinTag > 0 then
                        usesSeqRuntime <- true
                        let env = this.AllocHeapBytes(indent, 16)
                        let tagS = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(tagS); w.WriteAscii(" = arith.constant "); w.WriteInt(builtinTag); w.WriteAscii(" : i64\n")
                        this.StoreBytesPortable(indent, env, 0, tagS, MlirValKind.I64)
                        struct (env, MlirValKind.MemRefI8)
                    else
                    // Nullary union constructors (`None`, user nullary DU cases like `Point`)
                    let tag =
                        if k = NodeKind.ExprIdent && n.Token >= 0 && n.Token < a.TokenCount then
                            this.ResolveUnionCaseTag(a.TokenSpan(n.Token))
                        else -1
                    if tag >= 0 then
                        if tag = 0 && spanEq (a.TokenSpan(n.Token)) "None" && this.IsNullNicheViewOptionTy(rev.NodeType.[g]) then
                            struct (this.EmitNullViewNone(indent), MlirValKind.MemRefI8)
                        else
                            let cast = this.AllocHeapBytes(indent, 16)
                            let tagS = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(tagS); w.WriteAscii(" = arith.constant "); w.WriteInt(tag); w.WriteAscii(" : i8\n")
                            this.StoreBytesPortable(indent, cast, 0, tagS, MlirValKind.I8)
                            struct (cast, MlirValKind.MemRefI8)
                    else
                        let s = this.EmitZeroValue(indent, nodeMlirK)
                        struct (s, nodeMlirK)

            | NodeKind.ExprPrefix ->
                if n.Left >= 0 && n.Left < a.NodeCount then
                    let innerG = baseId + n.Left
                    let struct (vS, vK) = this.EmitExpr(innerG, indent, depth + 1)
                    let opK = if n.Token >= 0 && n.Token < a.TokenCount then a.Tokens.[n.Token].Kind else 0uy
                    let isBitNot = n.Token >= 0 && n.Token < a.TokenCount && spanEq (a.TokenSpan(n.Token)) "~~~"
                    if isBitNot && isIntKind vK then
                        let targetK = if isIntKind nodeMlirK && intBitsOf nodeMlirK >= intBitsOf vK then nodeMlirK else vK
                        let vc = this.CoerceSigned(indent, vS, vK, targetK, isUnsignedNode ts rev innerG)
                        let allOnes = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(allOnes); w.WriteAscii(" = arith.constant -1 : "); writeValKind w targetK; w.WriteByte('\n'B)
                        let dst = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(dst); w.WriteAscii(" = arith.xori "); w.WriteSsa(vc); w.WriteAscii(", "); w.WriteSsa(allOnes); w.WriteAscii(" : "); writeValKind w targetK; w.WriteByte('\n'B)
                        struct (dst, targetK)
                    elif opK = TokKind.Minus then
                        if isFloatKind vK then
                            let dst = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(dst); w.WriteAscii(" = arith.negf "); w.WriteSsa(vS); w.WriteAscii(" : "); writeValKind w vK; w.WriteByte('\n'B)
                            struct (dst, vK)
                        elif isIntKind vK then
                            let targetK = if isIntKind nodeMlirK && intBitsOf nodeMlirK >= intBitsOf vK then nodeMlirK else vK
                            let vc = this.CoerceSigned(indent, vS, vK, targetK, isUnsignedNode ts rev innerG)
                            let z = this.EmitZeroValue(indent, targetK)
                            let dst = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(dst); w.WriteAscii(" = arith.subi "); w.WriteSsa(z); w.WriteAscii(", "); w.WriteSsa(vc); w.WriteAscii(" : "); writeValKind w targetK; w.WriteByte('\n'B)
                            struct (dst, targetK)
                        else struct (vS, vK)
                    else struct (vS, vK)
                else
                    let s = this.EmitZeroValue(indent, nodeMlirK)
                    struct (s, nodeMlirK)

            | NodeKind.ExprInfix ->
                if n.Left >= 0 && n.Right >= 0 && n.Left < a.NodeCount && n.Right < a.NodeCount then
                    let tag = rev.IntrinsicTag.[g]
                    let opId = PhgIntrinsicTag.opOf tag
                    // Packed Geometric Algebra infix operators (`+`, `-`, `*`, `^`, `spec/grade-discipline.md` §5.3)
                    let isCaretOp = n.Token >= 0 && n.Token < a.TokenCount && a.Tokens.[n.Token].Kind = TokKind.Caret
                    if rev.Grades.AlgebraCount > 0 && g < rev.Grades.NodeCount && rev.Grades.NodeHasSupport.[g] <> 0uy &&
                       (opId = PhgIntrinsicOp.Add || opId = PhgIntrinsicOp.Sub || opId = PhgIntrinsicOp.Mul || isCaretOp) then
                        let lG = baseId + n.Left
                        let rG = baseId + n.Right
                        let struct (lS, _) = this.EmitExpr(lG, indent, depth + 1)
                        let struct (rS, _) = this.EmitExpr(rG, indent, depth + 1)
                        let betaL = if lG < rev.Grades.NodeCount then rev.Grades.NodeSupport.[lG] else 1UL
                        let betaR = if rG < rev.Grades.NodeCount then rev.Grades.NodeSupport.[rG] else 1UL
                        let betaO = rev.Grades.NodeSupport.[g]
                        let algId = int rev.Grades.NodeAlgId.[g]
                        let dst =
                            if opId = PhgIntrinsicOp.Add || opId = PhgIntrinsicOp.Sub then
                                this.EmitPackedMvAddSub(indent, lS, betaL, rS, betaR, betaO, (opId = PhgIntrinsicOp.Sub))
                            elif opId = PhgIntrinsicOp.Mul then
                                this.EmitPackedMvProduct(indent, algId, lS, betaL, rS, betaR, betaO, 0)
                            else
                                this.EmitPackedMvProduct(indent, algId, lS, betaL, rS, betaR, betaO, 1)
                        struct (dst, MlirValKind.MemRefF64)
                    // Short-circuit `&&` and `||` via `scf.if` per Clef `expressions.md` (NEVER evaluate RHS eagerly!)
                    elif opId = PhgIntrinsicOp.LogAnd || opId = PhgIntrinsicOp.LogOr then
                        let struct (lS, lK) = this.EmitExpr(baseId + n.Left, indent, depth + 1)
                        let lc = this.Coerce(indent, lS, lK, MlirValKind.I1)
                        let dst = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(dst); w.WriteAscii(" = scf.if "); w.WriteSsa(lc); w.WriteAscii(" -> (i1) {\n")
                        if opId = PhgIntrinsicOp.LogAnd then
                            let struct (rS, rK) = this.EmitExpr(baseId + n.Right, indent + 1, depth + 1)
                            let rc = this.Coerce(indent + 1, rS, rK, MlirValKind.I1)
                            w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(rc); w.WriteAscii(" : i1\n")
                            w.WriteIndent(indent); w.WriteAscii("} else {\n")
                            let cf = this.EmitZeroValue(indent + 1, MlirValKind.I1)
                            w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(cf); w.WriteAscii(" : i1\n")
                            w.WriteIndent(indent); w.WriteAscii("}\n")
                        else
                            let ct = this.FreshSsa()
                            w.WriteIndent(indent + 1); w.WriteSsa(ct); w.WriteAscii(" = arith.constant true\n")
                            w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(ct); w.WriteAscii(" : i1\n")
                            w.WriteIndent(indent); w.WriteAscii("} else {\n")
                            let struct (rS, rK) = this.EmitExpr(baseId + n.Right, indent + 1, depth + 1)
                            let rc = this.Coerce(indent + 1, rS, rK, MlirValKind.I1)
                            w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(rc); w.WriteAscii(" : i1\n")
                            w.WriteIndent(indent); w.WriteAscii("}\n")
                        struct (dst, MlirValKind.I1)
                    // Handle forward pipe `lhs |> (f a0 ... ak)` and backward pipe `(f a0 ... ak) <| rhs`
                    elif opId = PhgIntrinsicOp.Pipe then
                        let isBackward = n.Token >= 0 && n.Token < a.TokenCount && spanEq (a.TokenSpan(n.Token)) "<|"
                        let fnExprLoc, pipeArgLoc = if isBackward then n.Left, n.Right else n.Right, n.Left
                        // Flatten `fnExprLoc` if it is an `ExprApp` chain `((f a0) ... ak)`
                        let mutable subCnt = 0
                        let mutable headLoc = fnExprLoc
                        while headLoc >= 0 && headLoc < a.NodeCount && byte (a.Nodes.[headLoc].Header &&& 0xFF) = NodeKind.ExprApp && subCnt < 31 do
                            subCnt <- subCnt + 1
                            headLoc <- a.Nodes.[headLoc].Left
                        let totalCnt = subCnt + 1
                        let argBase = argTop
                        ws.EnsureArgScratch(argBase + totalCnt + 16)
                        argTop <- argBase + totalCnt
                        let mutable walk = fnExprLoc
                        for i = subCnt - 1 downto 0 do
                            ws.ArgLocalScratch.[argBase + i] <- a.Nodes.[walk].Right
                            walk <- a.Nodes.[walk].Left
                        ws.ArgLocalScratch.[argBase + subCnt] <- pipeArgLoc
                        if not isBackward then
                            // Forward pipe: evaluate piped LHS FIRST, then remaining RHS sub-args left-to-right!
                            let struct (pS, pK) = this.EmitExpr(baseId + pipeArgLoc, indent, depth + 1)
                            ws.ArgSsaScratch.[argBase + subCnt] <- pS
                            ws.ArgKindScratch.[argBase + subCnt] <- pK
                            for i = 0 to subCnt - 1 do
                                let struct (aS, aK) = this.EmitExpr(baseId + ws.ArgLocalScratch.[argBase + i], indent, depth + 1)
                                ws.ArgSsaScratch.[argBase + i] <- aS
                                ws.ArgKindScratch.[argBase + i] <- aK
                        else
                            // Backward pipe: evaluate LHS sub-args left-to-right, then piped RHS!
                            for i = 0 to subCnt - 1 do
                                let struct (aS, aK) = this.EmitExpr(baseId + ws.ArgLocalScratch.[argBase + i], indent, depth + 1)
                                ws.ArgSsaScratch.[argBase + i] <- aS
                                ws.ArgKindScratch.[argBase + i] <- aK
                            let struct (pS, pK) = this.EmitExpr(baseId + pipeArgLoc, indent, depth + 1)
                            ws.ArgSsaScratch.[argBase + subCnt] <- pS
                            ws.ArgKindScratch.[argBase + subCnt] <- pK
                        let res = this.EmitDispatchedApp(f, g, nodeMlirK, headLoc, argBase, totalCnt, indent, depth)
                        argTop <- argBase
                        res
                    elif opId = PhgIntrinsicOp.Cons then
                        usesListRuntime <- true
                        let struct (hS, hK) = this.EmitExpr(baseId + n.Left, indent, depth + 1)
                        let hB = this.EmitToBits64(indent, hS, hK)
                        let struct (tS, tK) = this.EmitExpr(baseId + n.Right, indent, depth + 1)
                        let tBuf = this.Coerce(indent, tS, tK, MlirValKind.MemRefI8)
                        let r = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__list_cons("); w.WriteSsa(hB); w.WriteAscii(", "); w.WriteSsa(tBuf); w.WriteAscii(") : (i64, memref<?xi8>) -> memref<?xi8>\n")
                        struct (r, MlirValKind.MemRefI8)
                    elif opId = PhgIntrinsicOp.Append && PhgIntrinsicTag.moduleOf tag = PhgIntrinsicModule.List then
                        usesListRuntime <- true
                        let struct (lS, lK) = this.EmitExpr(baseId + n.Left, indent, depth + 1)
                        let struct (rS, rK) = this.EmitExpr(baseId + n.Right, indent, depth + 1)
                        let lBuf = this.Coerce(indent, lS, lK, MlirValKind.MemRefI8)
                        let rBuf = this.Coerce(indent, rS, rK, MlirValKind.MemRefI8)
                        let r = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__list_append("); w.WriteSsa(lBuf); w.WriteAscii(", "); w.WriteSsa(rBuf); w.WriteAscii(") : (memref<?xi8>, memref<?xi8>) -> memref<?xi8>\n")
                        struct (r, MlirValKind.MemRefI8)
                    else
                        let struct (lS, lK) = this.EmitExpr(baseId + n.Left, indent, depth + 1)
                        let struct (rS, rK) = this.EmitExpr(baseId + n.Right, indent, depth + 1)
                        let isCmp = opId >= PhgIntrinsicOp.Eq && opId <= PhgIntrinsicOp.Ge
                        if isCmp && (opId = PhgIntrinsicOp.Eq || opId = PhgIntrinsicOp.Neq) && lK = MlirValKind.MemRefI8 && rK = MlirValKind.MemRefI8 then
                            usesStrEq <- true
                            let eqS = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(eqS); w.WriteAscii(" = func.call @__phg_str_eq(")
                            w.WriteSsa(lS); w.WriteAscii(", "); w.WriteSsa(rS); w.WriteAscii(") : (memref<?xi8>, memref<?xi8>) -> i1\n")
                            if opId = PhgIntrinsicOp.Neq then
                                let cT = this.FreshSsa()
                                w.WriteIndent(indent); w.WriteSsa(cT); w.WriteAscii(" = arith.constant true\n")
                                let neS = this.FreshSsa()
                                w.WriteIndent(indent); w.WriteSsa(neS); w.WriteAscii(" = arith.xori "); w.WriteSsa(eqS); w.WriteAscii(", "); w.WriteSsa(cT); w.WriteAscii(" : i1\n")
                                struct (neS, MlirValKind.I1)
                            else
                                struct (eqS, MlirValKind.I1)
                        elif isCmp then
                            let lUns = isUnsignedNode ts rev (baseId + n.Left)
                            let rUns = isUnsignedNode ts rev (baseId + n.Right)
                            let isUnsCmp = lUns && rUns
                            let mutable opK =
                                if isFloatKind lK || isFloatKind rK then MlirValKind.F64
                                elif isIntKind lK && isIntKind rK then (if intBitsOf lK >= intBitsOf rK then lK else rK)
                                elif isIntKind lK then lK
                                else regKind
                            // Mixed-sign soundness: widen one tier so unsigned [0..255] vs signed [-128..127] compares exactly!
                            if isIntKind opK && lUns <> rUns && intBitsOf opK < 64 then
                                opK <-
                                    match opK with
                                    | MlirValKind.I1 | MlirValKind.I8 -> MlirValKind.I16
                                    | MlirValKind.I16 -> MlirValKind.I32
                                    | _ -> MlirValKind.I64
                            let lc = this.CoerceSigned(indent, lS, lK, opK, lUns)
                            let rc = this.CoerceSigned(indent, rS, rK, opK, rUns)
                            let dst = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(dst)
                            if isFloatKind opK then
                                w.WriteAscii(" = arith.cmpf ")
                                match opId with
                                | PhgIntrinsicOp.Eq -> w.WriteAscii("oeq")
                                | PhgIntrinsicOp.Neq -> w.WriteAscii("one")
                                | PhgIntrinsicOp.Lt -> w.WriteAscii("olt")
                                | PhgIntrinsicOp.Le -> w.WriteAscii("ole")
                                | PhgIntrinsicOp.Gt -> w.WriteAscii("ogt")
                                | _ -> w.WriteAscii("oge")
                            else
                                w.WriteAscii(" = arith.cmpi ")
                                match opId with
                                | PhgIntrinsicOp.Eq -> w.WriteAscii("eq")
                                | PhgIntrinsicOp.Neq -> w.WriteAscii("ne")
                                | PhgIntrinsicOp.Lt -> w.WriteAscii(if isUnsCmp then "ult" else "slt")
                                | PhgIntrinsicOp.Le -> w.WriteAscii(if isUnsCmp then "ule" else "sle")
                                | PhgIntrinsicOp.Gt -> w.WriteAscii(if isUnsCmp then "ugt" else "sgt")
                                | _ -> w.WriteAscii(if isUnsCmp then "uge" else "sge")
                            w.WriteAscii(", "); w.WriteSsa(lc); w.WriteAscii(", "); w.WriteSsa(rc); w.WriteAscii(" : "); writeValKind w opK; w.WriteByte('\n'B)
                            struct (dst, MlirValKind.I1)
                        else
                            let lUns = isUnsignedNode ts rev (baseId + n.Left)
                            let rUns = isUnsignedNode ts rev (baseId + n.Right)
                            let isUnsDiv = lUns && rUns
                            let isUnsShr = lUns
                            let targetK =
                                if isFloatKind nodeMlirK then nodeMlirK
                                elif isIntKind nodeMlirK then nodeMlirK
                                elif isFloatKind lK then lK
                                elif isIntKind lK then lK
                                else regKind
                            // Compute in a carrier wide enough for both operands AND result (sound for `/`, `%`, `>>>`, mixed-sign)!
                            let mutable opK = targetK
                            if isIntKind targetK then
                                if opId <> PhgIntrinsicOp.BitAnd then
                                    if isIntKind lK && intBitsOf lK > intBitsOf opK then opK <- lK
                                    if isIntKind rK && intBitsOf rK > intBitsOf opK then opK <- rK
                                if (opId = PhgIntrinsicOp.Div || opId = PhgIntrinsicOp.Rem) && lUns <> rUns && intBitsOf opK < 64 then
                                    opK <-
                                        match opK with
                                        | MlirValKind.I1 | MlirValKind.I8 -> MlirValKind.I16
                                        | MlirValKind.I16 -> MlirValKind.I32
                                        | _ -> MlirValKind.I64
                            let lc = this.CoerceSigned(indent, lS, lK, opK, lUns)
                            let rc = this.CoerceSigned(indent, rS, rK, opK, rUns)
                            // Emit `cf.assert` divisor guard ONLY if not statically discharged AND not SMT-discharged (O(1) precomputed set)!
                            if (opId = PhgIntrinsicOp.Div || opId = PhgIntrinsicOp.Rem) && isIntKind opK then
                                if needsDivGuardSites.Contains(g) then
                                    let z = this.EmitZeroValue(indent, opK)
                                    let nz = this.FreshSsa()
                                    w.WriteIndent(indent); w.WriteSsa(nz); w.WriteAscii(" = arith.cmpi ne, "); w.WriteSsa(rc); w.WriteAscii(", "); w.WriteSsa(z); w.WriteAscii(" : "); writeValKind w opK; w.WriteByte('\n'B)
                                    w.WriteIndent(indent); w.WriteAscii("cf.assert "); w.WriteSsa(nz); w.WriteAscii(", \"division by zero\"\n")
                            let dst = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(dst)
                            if isFloatKind opK then
                                match opId with
                                | PhgIntrinsicOp.Sub -> w.WriteAscii(" = arith.subf ")
                                | PhgIntrinsicOp.Mul -> w.WriteAscii(" = arith.mulf ")
                                | PhgIntrinsicOp.Div -> w.WriteAscii(" = arith.divf ")
                                | _ -> w.WriteAscii(" = arith.addf ")
                            else
                                match opId with
                                | PhgIntrinsicOp.Sub -> w.WriteAscii(" = arith.subi ")
                                | PhgIntrinsicOp.Mul -> w.WriteAscii(" = arith.muli ")
                                | PhgIntrinsicOp.Div -> w.WriteAscii(if isUnsDiv then " = arith.divui " else " = arith.divsi ")
                                | PhgIntrinsicOp.Rem -> w.WriteAscii(if isUnsDiv then " = arith.remui " else " = arith.remsi ")
                                | PhgIntrinsicOp.BitAnd -> w.WriteAscii(" = arith.andi ")
                                | PhgIntrinsicOp.BitOr -> w.WriteAscii(" = arith.ori ")
                                | PhgIntrinsicOp.BitXor -> w.WriteAscii(" = arith.xori ")
                                | PhgIntrinsicOp.Shl -> w.WriteAscii(" = arith.shli ")
                                | PhgIntrinsicOp.Shr -> w.WriteAscii(if isUnsShr then " = arith.shrui " else " = arith.shrsi ")
                                | _ -> w.WriteAscii(" = arith.addi ")
                            w.WriteSsa(lc); w.WriteAscii(", "); w.WriteSsa(rc); w.WriteAscii(" : "); writeValKind w opK; w.WriteByte('\n'B)
                            if isIntKind targetK && intBitsOf targetK < intBitsOf opK then
                                let trunc = this.CoerceSigned(indent, dst, opK, targetK, isUnsignedNode ts rev g)
                                struct (trunc, targetK)
                            else
                                struct (dst, opK)
                else
                    let s = this.EmitZeroValue(indent, nodeMlirK)
                    struct (s, nodeMlirK)

            | NodeKind.ExprSeq ->
                // Walk right-recursive `ExprSeq` statement chains iteratively without bumping `depth` so large `main` functions (>96 statements) never hit recursion depth caps!
                let mutable curS = loc
                while curS >= 0 && curS < a.NodeCount && byte (a.Nodes.[curS].Header &&& 0xFF) = NodeKind.ExprSeq do
                    let snS = a.Nodes.[curS]
                    if snS.Left >= 0 && snS.Left < a.NodeCount then
                        this.EmitExpr(baseId + snS.Left, indent, depth + 1) |> ignore
                    curS <- snS.Right
                if curS >= 0 && curS < a.NodeCount then
                    this.EmitExpr(baseId + curS, indent, depth + 1)
                else
                    let s = this.EmitZeroValue(indent, MlirValKind.I32)
                    struct (s, MlirValKind.I32)

            | NodeKind.ExprLetOrUse | NodeKind.ExprLetBang ->
                let bindCount = n.Right - 1
                for j = 0 to bindCount - 1 do
                    let bLocal = a.Extra.[n.Left + j]
                    if bLocal >= 0 && bLocal < a.NodeCount then
                        let bn = a.Nodes.[bLocal]
                        if byte (bn.Header &&& 0xFF) = NodeKind.Binding && bn.Right >= 2 then
                            let bG = baseId + bLocal
                            let headPat = a.Extra.[bn.Left]
                            let rhsLocal = a.Extra.[bn.Left + 1]
                            if ws.FnIsTop.[bG] = 3uy then
                                // Lifted local function (`let add value = ...`, `let rec sum count = ...`) -> already emitted at module level!
                                ()
                            else
                                let isMut = (byte ((bn.Header >>> 8) &&& 0xFF) &&& 2uy) <> 0uy
                                lastEmittedRetKind <- 255uy
                                let struct (rawRhsS, rawRhsK) = this.EmitExpr(baseId + rhsLocal, indent, depth + 1)
                                let struct (rhsS, rhsK) =
                                    if k = NodeKind.ExprLetBang then
                                        if inIncrComp then
                                            usesSignals <- true
                                            let srcId = this.Coerce(indent, rawRhsS, rawRhsK, MlirValKind.I64)
                                            let rvBits = this.FreshSsa()
                                            w.WriteIndent(indent); w.WriteSsa(rvBits); w.WriteAscii(" = func.call @__rv_get("); w.WriteSsa(srcId); w.WriteAscii(") : (i64) -> i64\n")
                                            let expectedK = classifyNodeMlirKind rev ts regBits bG
                                            let rvV = this.EmitFromBits64(indent, rvBits, expectedK)
                                            struct (rvV, expectedK)
                                        else
                                            usesAsyncRuntime <- true
                                            let compB = this.Coerce(indent, rawRhsS, rawRhsK, MlirValKind.MemRefI8)
                                            let awBits = this.FreshSsa()
                                            w.WriteIndent(indent); w.WriteSsa(awBits); w.WriteAscii(" = func.call @__async_run("); w.WriteSsa(compB); w.WriteAscii(") : (memref<?xi8>) -> i64\n")
                                            let expectedK = classifyPhgType ts regBits (ts.Find(rev.NodeType.[bG]))
                                            let awV = this.EmitFromBits64(indent, awBits, expectedK)
                                            struct (awV, expectedK)
                                    else struct (rawRhsS, rawRhsK)
                                let capturedRetK = lastEmittedRetKind
                                lastEmittedRetKind <- 255uy
                                let rhsPos = this.ResolveArenaPosSsa(baseId + rhsLocal)
                                if rhsPos >= 0 then
                                    arenaPosSsa.[bG] <- rhsPos
                                    if headPat >= 0 && headPat < a.NodeCount then arenaPosSsa.[baseId + headPat] <- rhsPos
                                if capturedRetK <> 255uy then
                                    ws.DefRetKindOverride.[bG] <- capturedRetK
                                    this.BindPatternRetKindOverride(f, headPat, capturedRetK)
                                if isMut && ws.NodeIsCapturedMut.[bG] <> 0uy && isScalarKind rhsK then
                                    // Captured local mutable -> store into lifted module global `@gmut_<bG>`!
                                    let gk = ws.FnRetKind.[bG]
                                    let cv = this.Coerce(indent, rhsS, rhsK, gk)
                                    let gRef = this.FreshSsa()
                                    w.WriteIndent(indent); w.WriteSsa(gRef); w.WriteAscii(" = memref.get_global @gmut_"); w.WriteInt(bG)
                                    w.WriteAscii(" : memref<1x"); writeValKind w gk; w.WriteAscii(">\n")
                                    let c0 = this.FreshSsa()
                                    w.WriteIndent(indent); w.WriteSsa(c0); w.WriteAscii(" = arith.constant 0 : index\n")
                                    w.WriteIndent(indent); w.WriteAscii("memref.store "); w.WriteSsa(cv); w.WriteAscii(", "); w.WriteSsa(gRef); w.WriteByte('['B); w.WriteSsa(c0); w.WriteAscii("] : memref<1x"); writeValKind w gk; w.WriteAscii(">\n")
                                    ws.DefSsa.[bG] <- bG; ws.DefKind.[bG] <- gk; ws.DefIsSlot.[bG] <- 2uy
                                    this.BindPatternToGlobal(f, headPat, bG, gk)
                                elif isMut && isScalarKind rhsK then
                                    let bSlotK =
                                        let bk = classifyNodeMlirKind rev ts regBits bG
                                        if isIntKind bk && isIntKind rhsK then
                                            if intBitsOf bk >= intBitsOf rhsK then bk else rhsK
                                        else rhsK
                                    let initC = this.CoerceSigned(indent, rhsS, rhsK, bSlotK, isUnsignedNode ts rev (baseId + rhsLocal))
                                    let slot = this.FreshSsa()
                                    w.WriteIndent(indent); w.WriteSsa(slot); w.WriteAscii(" = memref.alloca() : memref<"); writeValKind w bSlotK; w.WriteAscii(">\n")
                                    w.WriteIndent(indent); w.WriteAscii("memref.store "); w.WriteSsa(initC); w.WriteAscii(", "); w.WriteSsa(slot); w.WriteAscii("[] : memref<"); writeValKind w bSlotK; w.WriteAscii(">\n")
                                    ws.DefSsa.[bG] <- slot; ws.DefKind.[bG] <- bSlotK; ws.DefIsSlot.[bG] <- 1uy
                                    this.BindPatternToSsa(f, headPat, slot, bSlotK, 1uy)
                                elif isMut && rhsK >= MlirValKind.MemRefI8 then
                                    let slot = this.FreshSsa()
                                    w.WriteIndent(indent); w.WriteSsa(slot); w.WriteAscii(" = memref.alloca() : memref<1x"); writeValKind w rhsK; w.WriteAscii(">\n")
                                    let c0 = this.FreshSsa()
                                    w.WriteIndent(indent); w.WriteSsa(c0); w.WriteAscii(" = arith.constant 0 : index\n")
                                    w.WriteIndent(indent); w.WriteAscii("memref.store "); w.WriteSsa(rhsS); w.WriteAscii(", "); w.WriteSsa(slot); w.WriteByte('['B); w.WriteSsa(c0); w.WriteAscii("] : memref<1x"); writeValKind w rhsK; w.WriteAscii(">\n")
                                    ws.DefSsa.[bG] <- slot; ws.DefKind.[bG] <- rhsK; ws.DefIsSlot.[bG] <- 3uy
                                    this.BindPatternToSsa(f, headPat, slot, rhsK, 3uy)
                                else
                                    ws.DefSsa.[bG] <- rhsS; ws.DefKind.[bG] <- rhsK; ws.DefIsSlot.[bG] <- 0uy
                                    this.BindPatternWithIndent(indent, f, headPat, rhsS, rhsK, 0uy)
                if n.Right >= 1 then
                    this.EmitExpr(baseId + a.Extra.[n.Left + n.Right - 1], indent, depth)
                else
                    let s = this.EmitZeroValue(indent, MlirValKind.I32)
                    struct (s, MlirValKind.I32)

            | NodeKind.ExprLongIdentSet | NodeKind.ExprDotSet | NodeKind.ExprSet ->
                if n.Left >= 0 && n.Right >= 0 && n.Left < a.NodeCount && n.Right < a.NodeCount then
                    let lhsG = baseId + n.Left
                    let lhsN = a.Nodes.[n.Left]
                    let lhsK = byte (lhsN.Header &&& 0xFF)
                    let defG = rev.RefTarget.[lhsG]
                    let struct (valS, valK) = this.EmitExpr(baseId + n.Right, indent, depth + 1)
                    if lhsK = NodeKind.ExprLongIdent && lhsN.Right >= 2 && (defG < 0 || ws.FnIsTop.[defG] <> 2uy) then
                        // Mutable record field assignment `w.Position <- expr` (excluding module-qualified `Mod.mutVar <- expr`)!
                        let recvTok = a.Extra.[lhsN.Left]
                        let recvDef = if recvTok >= 0 && recvTok < a.TokenCount then this.FindActiveDefByName(f, a.TokenSpan(recvTok)) else -1
                        if recvDef >= 0 && ws.DefSsa.[recvDef] >= 0 then
                            let struct (dS, dK) = this.ReadDefSsa(indent, recvDef)
                            let mutable curS = dS
                            let mutable curK = dK
                            let mutable curTy = rev.NodeType.[recvDef]
                            for segI = 1 to lhsN.Right - 2 do
                                let fTok = a.Extra.[lhsN.Left + segI]
                                if curK = MlirValKind.MemRefI8 && fTok >= 0 && fTok < a.TokenCount then
                                    let struct (o, fk, fTy) = this.ResolveRecordFieldFull(curTy, a.TokenSpan(fTok))
                                    curS <- this.LoadBytesPortable(indent, curS, o, fk)
                                    curK <- fk
                                    curTy <- fTy
                            let lastTok = a.Extra.[lhsN.Left + lhsN.Right - 1]
                            if curK = MlirValKind.MemRefI8 && lastTok >= 0 && lastTok < a.TokenCount then
                                let struct (off, fk, _) = this.ResolveRecordFieldFull(curTy, a.TokenSpan(lastTok))
                                let rhsUns = isUnsignedNode ts rev (baseId + n.Right)
                                let cv = if isScalarKind fk || (fk >= MlirValKind.MemRefI8 && valK >= MlirValKind.MemRefI8) then this.CoerceSigned(indent, valS, valK, fk, rhsUns) else valS
                                let stK = if isScalarKind fk || (fk >= MlirValKind.MemRefI8 && valK >= MlirValKind.MemRefI8) then fk else valK
                                this.StoreBytesPortable(indent, curS, off, cv, stK)
                    elif lhsK = NodeKind.ExprDotGet && lhsN.Left >= 0 && lhsN.Left < a.NodeCount then
                        let tgtG = baseId + lhsN.Left
                        let struct (tgtS, tgtK) = this.EmitExpr(tgtG, indent, depth + 1)
                        let propTok = if lhsN.Right >= 0 && lhsN.Right < a.TokenCount then lhsN.Right else lhsN.Token
                        if tgtK = MlirValKind.MemRefI8 && propTok >= 0 && propTok < a.TokenCount then
                            let struct (off, fk, _) = this.ResolveRecordFieldFull(rev.NodeType.[tgtG], a.TokenSpan(propTok))
                            let rhsUns = isUnsignedNode ts rev (baseId + n.Right)
                            let cv = if isScalarKind fk || (fk >= MlirValKind.MemRefI8 && valK >= MlirValKind.MemRefI8) then this.CoerceSigned(indent, valS, valK, fk, rhsUns) else valS
                            let stK = if isScalarKind fk || (fk >= MlirValKind.MemRefI8 && valK >= MlirValKind.MemRefI8) then fk else valK
                            this.StoreBytesPortable(indent, tgtS, off, cv, stK)
                    elif defG >= 0 && defG < sn then
                        let rhsUns = isUnsignedNode ts rev (baseId + n.Right)
                        if ws.DefSsa.[defG] >= 0 && ws.DefIsSlot.[defG] = 1uy then
                            let dk = ws.DefKind.[defG]
                            let cv = this.CoerceSigned(indent, valS, valK, dk, rhsUns)
                            w.WriteIndent(indent); w.WriteAscii("memref.store "); w.WriteSsa(cv); w.WriteAscii(", ")
                            w.WriteSsa(ws.DefSsa.[defG]); w.WriteAscii("[] : memref<"); writeValKind w dk; w.WriteAscii(">\n")
                        elif ws.DefSsa.[defG] >= 0 && ws.DefIsSlot.[defG] = 3uy then
                            let dk = ws.DefKind.[defG]
                            let cv = this.CoerceSigned(indent, valS, valK, dk, rhsUns)
                            let c0 = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(c0); w.WriteAscii(" = arith.constant 0 : index\n")
                            w.WriteIndent(indent); w.WriteAscii("memref.store "); w.WriteSsa(cv); w.WriteAscii(", ")
                            w.WriteSsa(ws.DefSsa.[defG]); w.WriteByte('['B); w.WriteSsa(c0); w.WriteAscii("] : memref<1x"); writeValKind w dk; w.WriteAscii(">\n")
                        elif ws.DefSsa.[defG] >= 0 && ws.DefIsSlot.[defG] = 2uy then
                            let globG = ws.DefSsa.[defG]
                            let dk = ws.DefKind.[defG]
                            let cv = this.CoerceSigned(indent, valS, valK, dk, rhsUns)
                            let gRef = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(gRef); w.WriteAscii(" = memref.get_global @gmut_"); w.WriteInt(globG)
                            w.WriteAscii(" : memref<1x"); writeValKind w dk; w.WriteAscii(">\n")
                            let c0 = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(c0); w.WriteAscii(" = arith.constant 0 : index\n")
                            w.WriteIndent(indent); w.WriteAscii("memref.store "); w.WriteSsa(cv); w.WriteAscii(", "); w.WriteSsa(gRef); w.WriteByte('['B); w.WriteSsa(c0); w.WriteAscii("] : memref<1x"); writeValKind w dk; w.WriteAscii(">\n")
                        elif ws.FnIsTop.[defG] = 2uy then
                            let gk = ws.FnRetKind.[defG]
                            let cv = this.CoerceSigned(indent, valS, valK, gk, rhsUns)
                            let gRef = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(gRef); w.WriteAscii(" = memref.get_global @gmut_"); w.WriteInt(defG)
                            w.WriteAscii(" : memref<1x"); writeValKind w gk; w.WriteAscii(">\n")
                            let c0 = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(c0); w.WriteAscii(" = arith.constant 0 : index\n")
                            w.WriteIndent(indent); w.WriteAscii("memref.store "); w.WriteSsa(cv); w.WriteAscii(", "); w.WriteSsa(gRef); w.WriteByte('['B); w.WriteSsa(c0); w.WriteAscii("] : memref<1x"); writeValKind w gk; w.WriteAscii(">\n")
                let u = this.EmitZeroValue(indent, MlirValKind.I32)
                struct (u, MlirValKind.I32)

            | NodeKind.ExprIf ->
                if n.Right >= 2 then
                    let struct (condS, condK) = this.EmitExpr(baseId + a.Extra.[n.Left], indent, depth + 1)
                    let c1 = this.Coerce(indent, condS, condK, MlirValKind.I1)
                    let resK = if n.Right >= 3 then nodeMlirK else MlirValKind.I32
                    let resS = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(resS); w.WriteAscii(" = scf.if "); w.WriteSsa(c1)
                    w.WriteAscii(" -> ("); writeValKind w resK; w.WriteAscii(") {\n")
                    let tG = baseId + a.Extra.[n.Left + 1]
                    let struct (tS, tK) = this.EmitExpr(tG, indent + 1, depth + 1)
                    let tc = this.CoerceSigned(indent + 1, tS, tK, resK, isUnsignedNode ts rev tG)
                    w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(tc); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                    w.WriteIndent(indent); w.WriteAscii("} else {\n")
                    let ec =
                        if n.Right >= 3 then
                            let eG = baseId + a.Extra.[n.Left + 2]
                            let struct (eS, eK) = this.EmitExpr(eG, indent + 1, depth + 1)
                            this.CoerceSigned(indent + 1, eS, eK, resK, isUnsignedNode ts rev eG)
                        else
                            this.EmitZeroValue(indent + 1, resK)
                    w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(ec); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                    w.WriteIndent(indent); w.WriteAscii("}\n")
                    struct (resS, resK)
                else
                    let s = this.EmitZeroValue(indent, nodeMlirK)
                    struct (s, nodeMlirK)

            | NodeKind.ExprFor ->
                if n.Right >= 4 then
                    let isDownto = byte ((n.Header >>> 8) &&& 0xFF) <> 0uy
                    let loG = baseId + a.Extra.[n.Left + 1]
                    let hiG = baseId + a.Extra.[n.Left + 2]
                    let struct (loS, loK) = this.EmitExpr(loG, indent, depth + 1)
                    let struct (hiS, hiK) = this.EmitExpr(hiG, indent, depth + 1)
                    let loVal = this.CoerceSigned(indent, loS, loK, regKind, isUnsignedNode ts rev loG)
                    let hiVal = this.CoerceSigned(indent, hiS, hiK, regKind, isUnsignedNode ts rev hiG)
                    let c0 = this.EmitZeroValue(indent, MlirValKind.Index)
                    let c1 = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : index\n")
                    let diffS = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(diffS); w.WriteAscii(" = arith.subi ")
                    if isDownto then
                        w.WriteSsa(loVal); w.WriteAscii(", "); w.WriteSsa(hiVal)
                    else
                        w.WriteSsa(hiVal); w.WriteAscii(", "); w.WriteSsa(loVal)
                    w.WriteAscii(" : "); writeValKind w regKind; w.WriteByte('\n'B)
                    let c1Reg = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(c1Reg); w.WriteAscii(" = arith.constant 1 : "); writeValKind w regKind; w.WriteByte('\n'B)
                    let cntReg = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(cntReg); w.WriteAscii(" = arith.addi "); w.WriteSsa(diffS); w.WriteAscii(", "); w.WriteSsa(c1Reg); w.WriteAscii(" : "); writeValKind w regKind; w.WriteByte('\n'B)
                    let zReg = this.EmitZeroValue(indent, regKind)
                    let cntPos = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(cntPos); w.WriteAscii(" = arith.maxsi "); w.WriteSsa(cntReg); w.WriteAscii(", "); w.WriteSsa(zReg); w.WriteAscii(" : "); writeValKind w regKind; w.WriteByte('\n'B)
                    let cntIdx = this.Coerce(indent, cntPos, regKind, MlirValKind.Index)
                    let stepIdx = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteAscii("scf.for "); w.WriteSsa(stepIdx); w.WriteAscii(" = "); w.WriteSsa(c0)
                    w.WriteAscii(" to "); w.WriteSsa(cntIdx); w.WriteAscii(" step "); w.WriteSsa(c1); w.WriteAscii(" {\n")
                    let stepReg = this.Coerce(indent + 1, stepIdx, MlirValKind.Index, regKind)
                    let ivVal = this.FreshSsa()
                    w.WriteIndent(indent + 1); w.WriteSsa(ivVal)
                    if isDownto then w.WriteAscii(" = arith.subi ") else w.WriteAscii(" = arith.addi ")
                    w.WriteSsa(loVal); w.WriteAscii(", "); w.WriteSsa(stepReg); w.WriteAscii(" : "); writeValKind w regKind; w.WriteByte('\n'B)
                    ws.DefSsa.[g] <- ivVal; ws.DefKind.[g] <- regKind; ws.DefIsSlot.[g] <- 0uy
                    this.EmitExpr(baseId + a.Extra.[n.Left + 3], indent + 1, depth + 1) |> ignore
                    w.WriteIndent(indent); w.WriteAscii("}\n")
                let u = this.EmitZeroValue(indent, MlirValKind.I32)
                struct (u, MlirValKind.I32)

            | NodeKind.ExprForEach ->
                // Check for direct integer range `for x in lo .. hi do` (including parenthesized `(-1 .. 1)`)!
                let mutable rangeLocal = -1
                if n.Right >= 3 then
                    let mutable srcL = a.Extra.[n.Left + 1]
                    while srcL >= 0 && srcL < a.NodeCount && byte (a.Nodes.[srcL].Header &&& 0xFF) = NodeKind.ExprParen do
                        srcL <- a.Nodes.[srcL].Left
                    if srcL >= 0 && srcL < a.NodeCount && byte (a.Nodes.[srcL].Header &&& 0xFF) = NodeKind.ExprIndexRange then
                        rangeLocal <- srcL
                if rangeLocal >= 0 then
                    let patLocal = a.Extra.[n.Left]
                    let bodyLocal = a.Extra.[n.Left + 2]
                    let rn = a.Nodes.[rangeLocal]
                    let isThree = byte ((rn.Header >>> 8) &&& 0xFF) = 1uy
                    let loLoc, hiLoc =
                        if isThree && rn.Right >= 3 then a.Extra.[rn.Left], a.Extra.[rn.Left + 2]
                        else rn.Left, rn.Right
                    let struct (loS, loK) = this.EmitExpr(baseId + loLoc, indent, depth + 1)
                    let struct (hiS, hiK) = this.EmitExpr(baseId + hiLoc, indent, depth + 1)
                    let loVal = this.Coerce(indent, loS, loK, regKind)
                    let hiVal = this.Coerce(indent, hiS, hiK, regKind)
                    let c0 = this.EmitZeroValue(indent, MlirValKind.Index)
                    let c1 = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : index\n")
                    let diffS = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(diffS); w.WriteAscii(" = arith.subi "); w.WriteSsa(hiVal); w.WriteAscii(", "); w.WriteSsa(loVal); w.WriteAscii(" : "); writeValKind w regKind; w.WriteByte('\n'B)
                    let c1Reg = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(c1Reg); w.WriteAscii(" = arith.constant 1 : "); writeValKind w regKind; w.WriteByte('\n'B)
                    let cntReg = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(cntReg); w.WriteAscii(" = arith.addi "); w.WriteSsa(diffS); w.WriteAscii(", "); w.WriteSsa(c1Reg); w.WriteAscii(" : "); writeValKind w regKind; w.WriteByte('\n'B)
                    let zReg = this.EmitZeroValue(indent, regKind)
                    let cntPos = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(cntPos); w.WriteAscii(" = arith.maxsi "); w.WriteSsa(cntReg); w.WriteAscii(", "); w.WriteSsa(zReg); w.WriteAscii(" : "); writeValKind w regKind; w.WriteByte('\n'B)
                    let cntIdx = this.Coerce(indent, cntPos, regKind, MlirValKind.Index)
                    let stepIdx = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteAscii("scf.for "); w.WriteSsa(stepIdx); w.WriteAscii(" = "); w.WriteSsa(c0)
                    w.WriteAscii(" to "); w.WriteSsa(cntIdx); w.WriteAscii(" step "); w.WriteSsa(c1); w.WriteAscii(" {\n")
                    let stepReg = this.Coerce(indent + 1, stepIdx, MlirValKind.Index, regKind)
                    let ivVal = this.FreshSsa()
                    w.WriteIndent(indent + 1); w.WriteSsa(ivVal); w.WriteAscii(" = arith.addi "); w.WriteSsa(loVal); w.WriteAscii(", "); w.WriteSsa(stepReg); w.WriteAscii(" : "); writeValKind w regKind; w.WriteByte('\n'B)
                    this.BindPatternToSsa(f, patLocal, ivVal, regKind, 0uy)
                    this.EmitExpr(baseId + bodyLocal, indent + 1, depth + 1) |> ignore
                    w.WriteIndent(indent); w.WriteAscii("}\n")
                // Iterate over arrays (`MemRefI64`/`I32`/`F64`/`F32`) directly via `scf.for`, or pull-based `seq<'T>` / `list<'T>` via `@__seq_move_next`!
                elif n.Right >= 3 then
                    let patLocal = a.Extra.[n.Left]
                    let seqExprLocal = a.Extra.[n.Left + 1]
                    let bodyLocal = a.Extra.[n.Left + 2]
                    let struct (seqDescS, seqDescK) = this.EmitExpr(baseId + seqExprLocal, indent, depth + 1)
                    let patK = if patLocal >= 0 && patLocal < a.NodeCount then classifyNodeMlirKind rev ts regBits (baseId + patLocal) else regKind
                    let srcTy = ts.Find(rev.NodeType.[baseId + seqExprLocal])
                    let isArraySrc = seqDescK > MlirValKind.MemRefI8 || (seqDescK = MlirValKind.MemRefI8 && (ts.Kinds.[srcTy] = PhgTypeKind.Array || ts.Kinds.[srcTy] = PhgTypeKind.ByteArray))
                    if isArraySrc then
                        let c0 = this.EmitZeroValue(indent, MlirValKind.Index)
                        let c1 = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : index\n")
                        let dimS = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(dimS); w.WriteAscii(" = memref.dim "); w.WriteSsa(seqDescS); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : "); writeValKind w seqDescK; w.WriteByte('\n'B)
                        let iv = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteAscii("scf.for "); w.WriteSsa(iv); w.WriteAscii(" = "); w.WriteSsa(c0)
                        w.WriteAscii(" to "); w.WriteSsa(dimS); w.WriteAscii(" step "); w.WriteSsa(c1); w.WriteAscii(" {\n")
                        let struct (elS, elK) = this.EmitArrayRead(g, baseId + seqExprLocal, indent + 1, seqDescS, seqDescK, iv, patK)
                        this.BindPatternWithIndent(indent + 1, f, patLocal, elS, elK, 0uy)
                        this.EmitExpr(baseId + bodyLocal, indent + 1, depth + 1) |> ignore
                        w.WriteIndent(indent); w.WriteAscii("}\n")
                    else
                        usesSeqRuntime <- true
                        let descBuf = this.Coerce(indent, seqDescS, seqDescK, MlirValKind.MemRefI8)
                        let iterFrame = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(iterFrame); w.WriteAscii(" = func.call @__seq_alloc_frame() : () -> memref<?xi8>\n")
                        w.WriteIndent(indent); w.WriteAscii("scf.while : () -> () {\n")
                        let hasNext = this.FreshSsa()
                        w.WriteIndent(indent + 1); w.WriteSsa(hasNext); w.WriteAscii(" = func.call @__seq_move_next("); w.WriteSsa(descBuf); w.WriteAscii(", "); w.WriteSsa(iterFrame); w.WriteAscii(") : (memref<?xi8>, memref<?xi8>) -> i1\n")
                        w.WriteIndent(indent + 1); w.WriteAscii("scf.condition("); w.WriteSsa(hasNext); w.WriteAscii(")\n")
                        w.WriteIndent(indent); w.WriteAscii("} do {\n")
                        let curBits = this.LoadBytesPortable(indent + 1, iterFrame, 8, MlirValKind.I64)
                        let curVal = this.EmitFromBits64(indent + 1, curBits, patK)
                        this.BindPatternWithIndent(indent + 1, f, patLocal, curVal, patK, 0uy)
                        this.EmitExpr(baseId + bodyLocal, indent + 1, depth + 1) |> ignore
                        w.WriteIndent(indent + 1); w.WriteAscii("scf.yield\n")
                        w.WriteIndent(indent); w.WriteAscii("}\n")
                let u = this.EmitZeroValue(indent, MlirValKind.I32)
                struct (u, MlirValKind.I32)

            | NodeKind.ExprWhile | NodeKind.ExprWhileBang ->
                if n.Left >= 0 && n.Right >= 0 && n.Left < a.NodeCount && n.Right < a.NodeCount then
                    w.WriteIndent(indent); w.WriteAscii("scf.while : () -> () {\n")
                    let struct (cS, cK) = this.EmitExpr(baseId + n.Left, indent + 1, depth + 1)
                    let c1 = this.Coerce(indent + 1, cS, cK, MlirValKind.I1)
                    w.WriteIndent(indent + 1); w.WriteAscii("scf.condition("); w.WriteSsa(c1); w.WriteAscii(")\n")
                    w.WriteIndent(indent); w.WriteAscii("} do {\n")
                    this.EmitExpr(baseId + n.Right, indent + 1, depth + 1) |> ignore
                    w.WriteIndent(indent + 1); w.WriteAscii("scf.yield\n")
                    w.WriteIndent(indent); w.WriteAscii("}\n")
                let u = this.EmitZeroValue(indent, MlirValKind.I32)
                struct (u, MlirValKind.I32)

            | NodeKind.ExprMatch | NodeKind.ExprMatchBang ->
                // Check for 2-tuple DU match (`match a, b with | CaseA x, CaseB y -> ...`)!
                let isTupleDuMatch =
                    n.Left >= 0 && n.Left < a.NodeCount && byte (a.Nodes.[n.Left].Header &&& 0xFF) = NodeKind.ExprTuple && a.Nodes.[n.Left].Right = 2 &&
                    n.Right >= 0 && n.Right < a.NodeCount && a.Nodes.[n.Right].Right >= 1 &&
                    (let cl0 = a.Nodes.[a.Extra.[a.Nodes.[n.Right].Left]]
                     cl0.Right >= 1 && byte (a.Nodes.[a.Extra.[cl0.Left]].Header &&& 0xFF) = NodeKind.PatTuple && a.Nodes.[a.Extra.[cl0.Left]].Right = 2)
                if isTupleDuMatch then
                    let tn = a.Nodes.[n.Left]
                    let struct (s0, k0) = this.EmitExpr(baseId + a.Extra.[tn.Left], indent, depth + 1)
                    let struct (s1, k1) = this.EmitExpr(baseId + a.Extra.[tn.Left + 1], indent, depth + 1)
                    let t0 = if k0 = MlirValKind.MemRefI8 then this.Coerce(indent, this.LoadBytesPortable(indent, s0, 0, MlirValKind.I8), MlirValKind.I8, MlirValKind.Index) else this.Coerce(indent, s0, k0, MlirValKind.Index)
                    let t1 = if k1 = MlirValKind.MemRefI8 then this.Coerce(indent, this.LoadBytesPortable(indent, s1, 0, MlirValKind.I8), MlirValKind.I8, MlirValKind.Index) else this.Coerce(indent, s1, k1, MlirValKind.Index)
                    let c16 = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(c16); w.WriteAscii(" = arith.constant 16 : index\n")
                    let hi = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(hi); w.WriteAscii(" = arith.muli "); w.WriteSsa(t0); w.WriteAscii(", "); w.WriteSsa(c16); w.WriteAscii(" : index\n")
                    let selIdx = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(selIdx); w.WriteAscii(" = arith.addi "); w.WriteSsa(hi); w.WriteAscii(", "); w.WriteSsa(t1); w.WriteAscii(" : index\n")
                    let resK = nodeMlirK
                    let resS = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(resS); w.WriteAscii(" = scf.index_switch "); w.WriteSsa(selIdx); w.WriteAscii(" -> "); writeValKind w resK; w.WriteByte('\n'B)
                    let extractPatTag (patL: int) =
                        if patL < 0 || patL >= a.NodeCount then -1
                        else
                            let pn = a.Nodes.[patL]
                            let ctorTok =
                                match byte (pn.Header &&& 0xFF) with
                                | NodeKind.PatNamed -> pn.Token
                                | NodeKind.PatLongIdent ->
                                    let fl = byte ((pn.Header >>> 8) &&& 0xFF)
                                    if fl = 0uy && pn.Right >= 1 then a.Extra.[pn.Left + pn.Right - 1]
                                    elif pn.Right >= 1 then
                                        let h = a.Extra.[pn.Left]
                                        if h >= 0 && h < a.NodeCount then a.Nodes.[h].Token else pn.Token
                                    else pn.Token
                                | _ -> -1
                            if ctorTok >= 0 && ctorTok < a.TokenCount then this.ResolveUnionCaseTag(a.TokenSpan(ctorTok)) else -1
                    let bindDuPat (ind: int) (patL: int) (scrutSsa: int) (scrutKind: byte) =
                        if scrutKind = MlirValKind.MemRefI8 && patL >= 0 && patL < a.NodeCount then
                            let pn = a.Nodes.[patL]
                            if byte (pn.Header &&& 0xFF) = NodeKind.PatLongIdent && byte ((pn.Header >>> 8) &&& 0xFF) <> 0uy && pn.Right >= 2 then
                                let payPat = a.Extra.[pn.Left + 1]
                                let pk =
                                    if payPat >= 0 && payPat < a.NodeCount then
                                        let pty = ts.Find(rev.NodeType.[baseId + payPat])
                                        let k2 = classifyPhgType ts regBits pty
                                        if k2 <= MlirValKind.MemRefF32 then k2 else regKind
                                    else regKind
                                let pv = this.LoadBytesPortable(ind, scrutSsa, 8, pk)
                                this.BindPatternToSsa(f, patL, pv, pk, 0uy)
                    let cn = a.Nodes.[n.Right]
                    let mutable defBodyLoc = -1
                    for ci = 0 to cn.Right - 1 do
                        let cl = a.Nodes.[a.Extra.[cn.Left + ci]]
                        if cl.Right >= 2 then
                            let patL = a.Extra.[cl.Left]
                            let bodyL = a.Extra.[cl.Left + cl.Right - 1]
                            if byte (a.Nodes.[patL].Header &&& 0xFF) = NodeKind.PatTuple && a.Nodes.[patL].Right = 2 then
                                let p0L = a.Extra.[a.Nodes.[patL].Left]
                                let p1L = a.Extra.[a.Nodes.[patL].Left + 1]
                                let tag0 = extractPatTag p0L
                                let tag1 = extractPatTag p1L
                                if tag0 >= 0 && tag1 >= 0 then
                                    w.WriteIndent(indent); w.WriteAscii("case "); w.WriteInt(tag0 * 16 + tag1); w.WriteAscii(" {\n")
                                    bindDuPat (indent + 1) p0L s0 k0
                                    bindDuPat (indent + 1) p1L s1 k1
                                    let struct (bs, bk) = this.EmitExpr(baseId + bodyL, indent + 1, depth + 1)
                                    let cv = this.Coerce(indent + 1, bs, bk, resK)
                                    w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(cv); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                                    w.WriteIndent(indent); w.WriteAscii("}\n")
                                elif defBodyLoc < 0 then defBodyLoc <- bodyL
                            elif defBodyLoc < 0 then defBodyLoc <- bodyL
                    w.WriteIndent(indent); w.WriteAscii("default {\n")
                    let defS =
                        if defBodyLoc >= 0 then
                            let struct (bs, bk) = this.EmitExpr(baseId + defBodyLoc, indent + 1, depth + 1)
                            this.Coerce(indent + 1, bs, bk, resK)
                        else this.EmitZeroValue(indent + 1, resK)
                    w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(defS); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                    w.WriteIndent(indent); w.WriteAscii("}\n")
                    struct (resS, resK)
                else
                    if n.Left >= 0 && n.Left < a.NodeCount then
                        let struct (scrutS, scrutK) = this.EmitExpr(baseId + n.Left, indent, depth + 1)
                        this.EmitMatchDecision(f, g, n.Right, n.Left, scrutS, scrutK, nodeMlirK, indent, depth)
                    else
                        let s = this.EmitZeroValue(indent, nodeMlirK)
                        struct (s, nodeMlirK)

            | NodeKind.ExprApp ->
                // Flatten curried application `((f a0) a1)` with reentrant pooled argument stack frame!
                let mutable cnt = 0
                let mutable curLocal = loc
                while curLocal >= 0 && curLocal < a.NodeCount && byte (a.Nodes.[curLocal].Header &&& 0xFF) = NodeKind.ExprApp && cnt < 32 do
                    cnt <- cnt + 1
                    curLocal <- a.Nodes.[curLocal].Left
                let argBase = argTop
                ws.EnsureArgScratch(argBase + cnt + 16)
                argTop <- argBase + cnt
                let targetG = if curLocal >= 0 && curLocal < a.NodeCount then rev.RefTarget.[baseId + curLocal] else -1
                let isTopFnTarget = targetG >= 0 && targetG < sn && ws.FnIsTop.[targetG] = 1uy && ws.FnParamCount.[targetG] = cnt
                let preQual = this.ClassifyQualifiedCallDeep(f, curLocal)
                let mutable walk = loc
                for i = cnt - 1 downto 0 do
                    ws.ArgLocalScratch.[argBase + i] <- a.Nodes.[walk].Right
                    walk <- a.Nodes.[walk].Left
                for i = 0 to cnt - 1 do
                    let argLocal = ws.ArgLocalScratch.[argBase + i]
                    let mutable skipUnused = false
                    if isTopFnTarget then
                        let tf = int rev.NodeFile.[targetG]
                        let ta = arenas.[tf]
                        let tbn = ta.Nodes.[rev.SyntaxOrigin.[targetG]]
                        let tAttrsId = if tbn.Right >= 4 then ta.Extra.[tbn.Left + 3] else -1
                        if tbn.Right >= 2 && (tryExtractFidelityExternSymbol &arenas.[tf] tAttrsId).IsNone then
                            let thp = ta.Extra.[tbn.Left]
                            if thp >= 0 && thp < ta.NodeCount && i + 1 < ta.Nodes.[thp].Right then
                                if this.ParamHasZeroRefs(tf, ta.Extra.[ta.Nodes.[thp].Left + 1 + i]) then
                                    skipUnused <- true
                    // Skip emitting a dead closure `memref.alloc` when a reactive primitive or `FnPtr.ofFunction`
                    // receives a bare top-level function identifier (resolved directly to `10000 + fi` in `ResolveReactiveFnId`).
                    let isDirectTopCallback =
                        let expectsFn =
                            match preQual with
                            | 53 | 54 | 56 | 57 | 220 | 221 | 223 | 239 -> i = 0
                            | 229 -> i = 0 || i = 1 || i = 2
                            | 231 | 232 -> i = 0 || i = 1
                            | 233 | 238 | 244 -> i = 1
                            | _ -> false
                        if expectsFn && argLocal >= 0 && argLocal < a.NodeCount then
                            let mutable cc = argLocal
                            while cc >= 0 && cc < a.NodeCount && byte (a.Nodes.[cc].Header &&& 0xFF) = NodeKind.ExprParen && a.Nodes.[cc].Left >= 0 do
                                cc <- a.Nodes.[cc].Left
                            let tG = if cc >= 0 && cc < a.NodeCount then rev.RefTarget.[baseId + cc] else -1
                            tG >= 0 && tG < sn && ws.FnIsTop.[tG] = 1uy
                        else false
                    let isAtomicTargetArg = preQual >= 250 && preQual <= 258 && i = 0
                    if skipUnused then
                        let pk = ws.FnParamKinds.[ws.FnParamStart.[targetG] + i]
                        ws.ArgSsaScratch.[argBase + i] <- this.EmitZeroValue(indent, pk)
                        ws.ArgKindScratch.[argBase + i] <- pk
                    elif isDirectTopCallback || isAtomicTargetArg then
                        ws.ArgSsaScratch.[argBase + i] <- -1
                        ws.ArgKindScratch.[argBase + i] <- MlirValKind.I64
                    else
                        let struct (aS, aK) = this.EmitExpr(baseId + argLocal, indent, depth + 1)
                        ws.ArgSsaScratch.[argBase + i] <- aS
                        ws.ArgKindScratch.[argBase + i] <- aK

                let appResult = this.EmitDispatchedApp(f, g, nodeMlirK, curLocal, argBase, cnt, indent, depth)
                argTop <- argBase
                appResult

            | NodeKind.ExprRecord | NodeKind.ExprTuple ->
                let rTy = ts.Find(rev.NodeType.[g])
                let sz =
                    if k = NodeKind.ExprTuple then max 16 (n.Right * 8)
                    elif rTy >= 0 && rTy < layouts.TypeCount && layouts.SizeBytes.[rTy] > 0 then layouts.SizeBytes.[rTy]
                    else max 16 (n.Right * 8)
                let cast = this.AllocHeapBytes(indent, sz)
                let fStart = if rTy >= 0 && rTy < layouts.TypeCount then layouts.FieldStart.[rTy] else 0
                let fCnt = if rTy >= 0 && rTy < layouts.TypeCount then layouts.FieldCount.[rTy] else 0
                let isCopyUpdate = k = NodeKind.ExprRecord && byte ((n.Header >>> 8) &&& 0xFF) <> 0uy
                let startI = if isCopyUpdate then 1 else 0
                if isCopyUpdate && n.Right >= 1 then
                    let baseLocal = a.Extra.[n.Left]
                    if baseLocal >= 0 && baseLocal < a.NodeCount then
                        let struct (bS, bK) = this.EmitExpr(baseId + baseLocal, indent, depth + 1)
                        if bK = MlirValKind.MemRefI8 then
                            this.EmitByteCopy(indent, bS, cast, sz)
                for i = startI to n.Right - 1 do
                    let childLocal = a.Extra.[n.Left + i]
                    if k = NodeKind.ExprRecord && childLocal >= 0 && childLocal < a.NodeCount then
                        let cn = a.Nodes.[childLocal]
                        let valLocal = cn.Right
                        if valLocal >= 0 && valLocal < a.NodeCount then
                            let valG = baseId + valLocal
                            let struct (vS, vK) = this.EmitExpr(valG, indent, depth + 1)
                            let fi = i - startI
                            let off, fk =
                                if cn.Token >= 0 && cn.Token < a.TokenCount then
                                    let struct (o, k2) = this.ResolveRecordField(rTy, a.TokenSpan(cn.Token))
                                    o, k2
                                elif fi < fCnt then layouts.FieldOffsets.[fStart + fi], vK
                                else fi * 8, vK
                            let useFk = isScalarKind fk || (fk >= MlirValKind.MemRefI8 && vK >= MlirValKind.MemRefI8)
                            let cv = if useFk then this.CoerceSigned(indent, vS, vK, fk, isUnsignedNode ts rev valG) else vS
                            let storeK = if useFk then fk else vK
                            if off < sz then
                                this.StoreBytesPortable(indent, cast, off, cv, storeK)
                    elif childLocal >= 0 && childLocal < a.NodeCount then
                        let elG = baseId + childLocal
                        let struct (vS, vK) = this.EmitExpr(elG, indent, depth + 1)
                        let fi = i - startI
                        let off = if k = NodeKind.ExprTuple then fi * 8 elif fi < fCnt then layouts.FieldOffsets.[fStart + fi] else fi * 8
                        let slotK =
                            if k = NodeKind.ExprTuple then
                                let pk = classifyPhgType ts regBits rev.NodeType.[elG]
                                if (isIntKind vK && vK <> MlirValKind.I1 && isIntKind pk) || (vK >= MlirValKind.MemRefI8 && pk >= MlirValKind.MemRefI8) then pk
                                else vK
                            else vK
                        let cv = this.CoerceSigned(indent, vS, vK, slotK, isUnsignedNode ts rev elG)
                        if off < sz then
                            this.StoreBytesPortable(indent, cast, off, cv, slotK)
                struct (cast, MlirValKind.MemRefI8)

            | NodeKind.ExprDotGet ->
                let qVal = this.ClassifyQualifiedCallDeep(f, loc)
                if qVal = 10 || qVal = 11 || qVal = 12 || qVal = 21 || qVal = 30 || qVal = 31 || qVal = 69 then
                    if qVal = 69 then usesSeqRuntime <- true
                    let env = this.AllocHeapBytes(indent, 16)
                    let tagS = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(tagS); w.WriteAscii(" = arith.constant "); w.WriteInt(30000 + qVal); w.WriteAscii(" : i64\n")
                    this.StoreBytesPortable(indent, env, 0, tagS, MlirValKind.I64)
                    if qVal = 69 then lastEmittedRetKind <- MlirValKind.MemRefI8
                    struct (env, MlirValKind.MemRefI8)
                elif n.Left >= 0 && n.Left < a.NodeCount then
                    let tgtG = baseId + n.Left
                    let struct (tgtS, tgtK) = this.EmitExpr(tgtG, indent, depth + 1)
                    let propTok = if n.Right >= 0 && n.Right < a.TokenCount then n.Right else n.Token
                    let isLengthProp =
                        propTok >= 0 && propTok < a.TokenCount && spanEq (a.TokenSpan(propTok)) "Length"
                    let tgtTyKind =
                        let rt = rev.NodeType.[tgtG]
                        if rt >= 0 then ts.KindOf(rt) else PhgTypeKind.Unknown
                    if isLengthProp && tgtK >= MlirValKind.MemRefI8 &&
                       (tgtTyKind = PhgTypeKind.Array || tgtTyKind = PhgTypeKind.ByteArray || tgtTyKind = PhgTypeKind.String || tgtTyKind = PhgTypeKind.ReadOnlyView || tgtK > MlirValKind.MemRefI8) then
                        let c0 = this.EmitZeroValue(indent, MlirValKind.Index)
                        let dimS = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(dimS); w.WriteAscii(" = memref.dim "); w.WriteSsa(tgtS); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : "); writeValKind w tgtK; w.WriteByte('\n'B)
                        let lenR = this.Coerce(indent, dimS, MlirValKind.Index, regKind)
                        struct (lenR, regKind)
                    elif tgtK = MlirValKind.MemRefI8 then
                        let off, fk =
                            if propTok >= 0 && propTok < a.TokenCount then
                                let struct (o, k2) = this.ResolveRecordField(rev.NodeType.[tgtG], a.TokenSpan(propTok))
                                o, k2
                            else 0, nodeMlirK
                        let loadK = if fk >= MlirValKind.MemRefI8 then fk elif isScalarKind nodeMlirK then nodeMlirK else fk
                        let v = this.LoadBytesPortable(indent, tgtS, off, loadK)
                        struct (v, loadK)
                    else
                        let s = this.EmitZeroValue(indent, nodeMlirK)
                        struct (s, nodeMlirK)
                else
                    let s = this.EmitZeroValue(indent, nodeMlirK)
                    struct (s, nodeMlirK)

            | NodeKind.ExprList ->
                usesListRuntime <- true
                if n.Right = 1 && a.Extra.[n.Left] >= 0 && a.Extra.[n.Left] < a.NodeCount && byte (a.Nodes.[a.Extra.[n.Left]].Header &&& 0xFF) = NodeKind.ExprIndexRange then
                    let rn = a.Nodes.[a.Extra.[n.Left]]
                    let isStepped = byte ((rn.Header >>> 8) &&& 0xFF) = 1uy
                    let struct (sS, sK) =
                        if isStepped && rn.Right >= 3 then this.EmitExpr(baseId + a.Extra.[rn.Left], indent, depth + 1)
                        else this.EmitExpr(baseId + rn.Left, indent, depth + 1)
                    let step64 =
                        if isStepped && rn.Right >= 3 then
                            let struct (stS, stK) = this.EmitExpr(baseId + a.Extra.[rn.Left + 1], indent, depth + 1)
                            this.Coerce(indent, stS, stK, MlirValKind.I64)
                        else
                            let c1 = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : i64\n")
                            c1
                    let struct (eS, eK) =
                        if isStepped && rn.Right >= 3 then this.EmitExpr(baseId + a.Extra.[rn.Left + 2], indent, depth + 1)
                        else this.EmitExpr(baseId + rn.Right, indent, depth + 1)
                    let start64 = this.Coerce(indent, sS, sK, MlirValKind.I64)
                    let end64 = this.Coerce(indent, eS, eK, MlirValKind.I64)
                    let r = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__list_range(")
                    w.WriteSsa(start64); w.WriteAscii(", "); w.WriteSsa(step64); w.WriteAscii(", "); w.WriteSsa(end64)
                    w.WriteAscii(") : (i64, i64, i64) -> memref<?xi8>\n")
                    struct (r, MlirValKind.MemRefI8)
                else
                let mutable curS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(curS); w.WriteAscii(" = func.call @__list_empty() : () -> memref<?xi8>\n")
                for i = n.Right - 1 downto 0 do
                    let elLocal = a.Extra.[n.Left + i]
                    if elLocal >= 0 && elLocal < a.NodeCount then
                        let struct (eS, eK) = this.EmitExpr(baseId + elLocal, indent, depth + 1)
                        let eB = this.EmitToBits64(indent, eS, eK)
                        let nextS = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(nextS); w.WriteAscii(" = func.call @__list_cons("); w.WriteSsa(eB); w.WriteAscii(", "); w.WriteSsa(curS); w.WriteAscii(") : (i64, memref<?xi8>) -> memref<?xi8>\n")
                        curS <- nextS
                struct (curS, MlirValKind.MemRefI8)

            | NodeKind.ExprListComp ->
                usesListRuntime <- true
                if n.Left >= 0 && n.Left < a.NodeCount && byte (a.Nodes.[n.Left].Header &&& 0xFF) = NodeKind.ExprIndexRange then
                    let rn = a.Nodes.[n.Left]
                    let isStepped = byte ((rn.Header >>> 8) &&& 0xFF) = 1uy
                    let struct (sS, sK) =
                        if isStepped && rn.Right >= 3 then this.EmitExpr(baseId + a.Extra.[rn.Left], indent, depth + 1)
                        else this.EmitExpr(baseId + rn.Left, indent, depth + 1)
                    let step64 =
                        if isStepped && rn.Right >= 3 then
                            let struct (stS, stK) = this.EmitExpr(baseId + a.Extra.[rn.Left + 1], indent, depth + 1)
                            this.Coerce(indent, stS, stK, MlirValKind.I64)
                        else
                            let c1 = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : i64\n")
                            c1
                    let struct (eS, eK) =
                        if isStepped && rn.Right >= 3 then this.EmitExpr(baseId + a.Extra.[rn.Left + 2], indent, depth + 1)
                        else this.EmitExpr(baseId + rn.Right, indent, depth + 1)
                    let start64 = this.Coerce(indent, sS, sK, MlirValKind.I64)
                    let end64 = this.Coerce(indent, eS, eK, MlirValKind.I64)
                    let r = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__list_range(")
                    w.WriteSsa(start64); w.WriteAscii(", "); w.WriteSsa(step64); w.WriteAscii(", "); w.WriteSsa(end64)
                    w.WriteAscii(") : (i64, i64, i64) -> memref<?xi8>\n")
                    struct (r, MlirValKind.MemRefI8)
                else
                    let r = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(r); w.WriteAscii(" = func.call @__list_empty() : () -> memref<?xi8>\n")
                    struct (r, MlirValKind.MemRefI8)

            | NodeKind.ExprArrayComp ->
                let arrK = if nodeMlirK >= MlirValKind.MemRefI8 then nodeMlirK else MlirValKind.MemRefI64
                let elemK = elemKindOfMemRef arrK
                if n.Left >= 0 && n.Left < a.NodeCount && byte (a.Nodes.[n.Left].Header &&& 0xFF) = NodeKind.ExprIndexRange then
                    let rn = a.Nodes.[n.Left]
                    let isStepped = byte ((rn.Header >>> 8) &&& 0xFF) = 1uy
                    let struct (sS, sK) =
                        if isStepped && rn.Right >= 3 then this.EmitExpr(baseId + a.Extra.[rn.Left], indent, depth + 1)
                        else this.EmitExpr(baseId + rn.Left, indent, depth + 1)
                    let step64 =
                        if isStepped && rn.Right >= 3 then
                            let struct (stS, stK) = this.EmitExpr(baseId + a.Extra.[rn.Left + 1], indent, depth + 1)
                            this.Coerce(indent, stS, stK, MlirValKind.I64)
                        else
                            let c1 = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : i64\n")
                            c1
                    let struct (eS, eK) =
                        if isStepped && rn.Right >= 3 then this.EmitExpr(baseId + a.Extra.[rn.Left + 2], indent, depth + 1)
                        else this.EmitExpr(baseId + rn.Right, indent, depth + 1)
                    let start64 = this.Coerce(indent, sS, sK, MlirValKind.I64)
                    let end64 = this.Coerce(indent, eS, eK, MlirValKind.I64)
                    let z64 = this.EmitZeroValue(indent, MlirValKind.I64)
                    let o64 = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(o64); w.WriteAscii(" = arith.constant 1 : i64\n")
                    let isPos = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(isPos); w.WriteAscii(" = arith.cmpi sgt, "); w.WriteSsa(step64); w.WriteAscii(", "); w.WriteSsa(z64); w.WriteAscii(" : i64\n")
                    let cnt64 = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(cnt64); w.WriteAscii(" = scf.if "); w.WriteSsa(isPos); w.WriteAscii(" -> (i64) {\n")
                    let okP = this.FreshSsa()
                    w.WriteIndent(indent + 1); w.WriteSsa(okP); w.WriteAscii(" = arith.cmpi sge, "); w.WriteSsa(end64); w.WriteAscii(", "); w.WriteSsa(start64); w.WriteAscii(" : i64\n")
                    let rP = this.FreshSsa()
                    w.WriteIndent(indent + 1); w.WriteSsa(rP); w.WriteAscii(" = scf.if "); w.WriteSsa(okP); w.WriteAscii(" -> (i64) {\n")
                    let dP = this.FreshSsa()
                    w.WriteIndent(indent + 2); w.WriteSsa(dP); w.WriteAscii(" = arith.subi "); w.WriteSsa(end64); w.WriteAscii(", "); w.WriteSsa(start64); w.WriteAscii(" : i64\n")
                    let qP = this.FreshSsa()
                    w.WriteIndent(indent + 2); w.WriteSsa(qP); w.WriteAscii(" = arith.divsi "); w.WriteSsa(dP); w.WriteAscii(", "); w.WriteSsa(step64); w.WriteAscii(" : i64\n")
                    let nP = this.FreshSsa()
                    w.WriteIndent(indent + 2); w.WriteSsa(nP); w.WriteAscii(" = arith.addi "); w.WriteSsa(qP); w.WriteAscii(", "); w.WriteSsa(o64); w.WriteAscii(" : i64\n")
                    w.WriteIndent(indent + 2); w.WriteAscii("scf.yield "); w.WriteSsa(nP); w.WriteAscii(" : i64\n")
                    w.WriteIndent(indent + 1); w.WriteAscii("} else {\n")
                    w.WriteIndent(indent + 2); w.WriteAscii("scf.yield "); w.WriteSsa(z64); w.WriteAscii(" : i64\n")
                    w.WriteIndent(indent + 1); w.WriteAscii("}\n")
                    w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(rP); w.WriteAscii(" : i64\n")
                    w.WriteIndent(indent); w.WriteAscii("} else {\n")
                    let isNeg = this.FreshSsa()
                    w.WriteIndent(indent + 1); w.WriteSsa(isNeg); w.WriteAscii(" = arith.cmpi slt, "); w.WriteSsa(step64); w.WriteAscii(", "); w.WriteSsa(z64); w.WriteAscii(" : i64\n")
                    let okN = this.FreshSsa()
                    w.WriteIndent(indent + 1); w.WriteSsa(okN); w.WriteAscii(" = arith.cmpi sge, "); w.WriteSsa(start64); w.WriteAscii(", "); w.WriteSsa(end64); w.WriteAscii(" : i64\n")
                    let bothN = this.FreshSsa()
                    w.WriteIndent(indent + 1); w.WriteSsa(bothN); w.WriteAscii(" = arith.andi "); w.WriteSsa(isNeg); w.WriteAscii(", "); w.WriteSsa(okN); w.WriteAscii(" : i1\n")
                    let rN = this.FreshSsa()
                    w.WriteIndent(indent + 1); w.WriteSsa(rN); w.WriteAscii(" = scf.if "); w.WriteSsa(bothN); w.WriteAscii(" -> (i64) {\n")
                    let dN = this.FreshSsa()
                    w.WriteIndent(indent + 2); w.WriteSsa(dN); w.WriteAscii(" = arith.subi "); w.WriteSsa(start64); w.WriteAscii(", "); w.WriteSsa(end64); w.WriteAscii(" : i64\n")
                    let nsN = this.FreshSsa()
                    w.WriteIndent(indent + 2); w.WriteSsa(nsN); w.WriteAscii(" = arith.subi "); w.WriteSsa(z64); w.WriteAscii(", "); w.WriteSsa(step64); w.WriteAscii(" : i64\n")
                    let qN = this.FreshSsa()
                    w.WriteIndent(indent + 2); w.WriteSsa(qN); w.WriteAscii(" = arith.divsi "); w.WriteSsa(dN); w.WriteAscii(", "); w.WriteSsa(nsN); w.WriteAscii(" : i64\n")
                    let nN = this.FreshSsa()
                    w.WriteIndent(indent + 2); w.WriteSsa(nN); w.WriteAscii(" = arith.addi "); w.WriteSsa(qN); w.WriteAscii(", "); w.WriteSsa(o64); w.WriteAscii(" : i64\n")
                    w.WriteIndent(indent + 2); w.WriteAscii("scf.yield "); w.WriteSsa(nN); w.WriteAscii(" : i64\n")
                    w.WriteIndent(indent + 1); w.WriteAscii("} else {\n")
                    w.WriteIndent(indent + 2); w.WriteAscii("scf.yield "); w.WriteSsa(z64); w.WriteAscii(" : i64\n")
                    w.WriteIndent(indent + 1); w.WriteAscii("}\n")
                    w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(rN); w.WriteAscii(" : i64\n")
                    w.WriteIndent(indent); w.WriteAscii("}\n")
                    let cntIdx = this.Coerce(indent, cnt64, MlirValKind.I64, MlirValKind.Index)
                    let arrS = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(arrS); w.WriteAscii(" = memref.alloc("); w.WriteSsa(cntIdx); w.WriteAscii(") : "); writeValKind w arrK; w.WriteByte('\n'B)
                    let c0 = this.EmitZeroValue(indent, MlirValKind.Index)
                    let c1 = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : index\n")
                    let iv = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteAscii("scf.for "); w.WriteSsa(iv); w.WriteAscii(" = "); w.WriteSsa(c0)
                    w.WriteAscii(" to "); w.WriteSsa(cntIdx); w.WriteAscii(" step "); w.WriteSsa(c1); w.WriteAscii(" {\n")
                    let i64 = this.Coerce(indent + 1, iv, MlirValKind.Index, MlirValKind.I64)
                    let prod = this.FreshSsa()
                    w.WriteIndent(indent + 1); w.WriteSsa(prod); w.WriteAscii(" = arith.muli "); w.WriteSsa(i64); w.WriteAscii(", "); w.WriteSsa(step64); w.WriteAscii(" : i64\n")
                    let val64 = this.FreshSsa()
                    w.WriteIndent(indent + 1); w.WriteSsa(val64); w.WriteAscii(" = arith.addi "); w.WriteSsa(start64); w.WriteAscii(", "); w.WriteSsa(prod); w.WriteAscii(" : i64\n")
                    let cv = this.Coerce(indent + 1, val64, MlirValKind.I64, elemK)
                    w.WriteIndent(indent + 1); w.WriteAscii("memref.store "); w.WriteSsa(cv); w.WriteAscii(", "); w.WriteSsa(arrS); w.WriteByte('['B); w.WriteSsa(iv); w.WriteAscii("] : "); writeValKind w arrK; w.WriteByte('\n'B)
                    w.WriteIndent(indent); w.WriteAscii("}\n")
                    struct (arrS, arrK)
                else
                    let z0 = this.EmitZeroValue(indent, MlirValKind.Index)
                    let arrS = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(arrS); w.WriteAscii(" = memref.alloc("); w.WriteSsa(z0); w.WriteAscii(") : "); writeValKind w arrK; w.WriteByte('\n'B)
                    struct (arrS, arrK)

            | NodeKind.ExprArray ->
                let arrK = if nodeMlirK >= MlirValKind.MemRefI8 then nodeMlirK else MlirValKind.MemRefI64
                let elemK = elemKindOfMemRef arrK
                if n.Right = 1 && a.Extra.[n.Left] >= 0 && a.Extra.[n.Left] < a.NodeCount && byte (a.Nodes.[a.Extra.[n.Left]].Header &&& 0xFF) = NodeKind.ExprIndexRange then
                    let rn = a.Nodes.[a.Extra.[n.Left]]
                    let isStepped = byte ((rn.Header >>> 8) &&& 0xFF) = 1uy
                    let struct (sS, sK) =
                        if isStepped && rn.Right >= 3 then this.EmitExpr(baseId + a.Extra.[rn.Left], indent, depth + 1)
                        else this.EmitExpr(baseId + rn.Left, indent, depth + 1)
                    let step64 =
                        if isStepped && rn.Right >= 3 then
                            let struct (stS, stK) = this.EmitExpr(baseId + a.Extra.[rn.Left + 1], indent, depth + 1)
                            this.Coerce(indent, stS, stK, MlirValKind.I64)
                        else
                            let c1 = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : i64\n")
                            c1
                    let struct (eS, eK) =
                        if isStepped && rn.Right >= 3 then this.EmitExpr(baseId + a.Extra.[rn.Left + 2], indent, depth + 1)
                        else this.EmitExpr(baseId + rn.Right, indent, depth + 1)
                    let start64 = this.Coerce(indent, sS, sK, MlirValKind.I64)
                    let end64 = this.Coerce(indent, eS, eK, MlirValKind.I64)
                    let z64 = this.EmitZeroValue(indent, MlirValKind.I64)
                    let o64 = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(o64); w.WriteAscii(" = arith.constant 1 : i64\n")
                    let isPos = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(isPos); w.WriteAscii(" = arith.cmpi sgt, "); w.WriteSsa(step64); w.WriteAscii(", "); w.WriteSsa(z64); w.WriteAscii(" : i64\n")
                    let cnt64 = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(cnt64); w.WriteAscii(" = scf.if "); w.WriteSsa(isPos); w.WriteAscii(" -> (i64) {\n")
                    let okP = this.FreshSsa()
                    w.WriteIndent(indent + 1); w.WriteSsa(okP); w.WriteAscii(" = arith.cmpi sge, "); w.WriteSsa(end64); w.WriteAscii(", "); w.WriteSsa(start64); w.WriteAscii(" : i64\n")
                    let rP = this.FreshSsa()
                    w.WriteIndent(indent + 1); w.WriteSsa(rP); w.WriteAscii(" = scf.if "); w.WriteSsa(okP); w.WriteAscii(" -> (i64) {\n")
                    let dP = this.FreshSsa()
                    w.WriteIndent(indent + 2); w.WriteSsa(dP); w.WriteAscii(" = arith.subi "); w.WriteSsa(end64); w.WriteAscii(", "); w.WriteSsa(start64); w.WriteAscii(" : i64\n")
                    let qP = this.FreshSsa()
                    w.WriteIndent(indent + 2); w.WriteSsa(qP); w.WriteAscii(" = arith.divsi "); w.WriteSsa(dP); w.WriteAscii(", "); w.WriteSsa(step64); w.WriteAscii(" : i64\n")
                    let nP = this.FreshSsa()
                    w.WriteIndent(indent + 2); w.WriteSsa(nP); w.WriteAscii(" = arith.addi "); w.WriteSsa(qP); w.WriteAscii(", "); w.WriteSsa(o64); w.WriteAscii(" : i64\n")
                    w.WriteIndent(indent + 2); w.WriteAscii("scf.yield "); w.WriteSsa(nP); w.WriteAscii(" : i64\n")
                    w.WriteIndent(indent + 1); w.WriteAscii("} else {\n")
                    w.WriteIndent(indent + 2); w.WriteAscii("scf.yield "); w.WriteSsa(z64); w.WriteAscii(" : i64\n")
                    w.WriteIndent(indent + 1); w.WriteAscii("}\n")
                    w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(rP); w.WriteAscii(" : i64\n")
                    w.WriteIndent(indent); w.WriteAscii("} else {\n")
                    let isNeg = this.FreshSsa()
                    w.WriteIndent(indent + 1); w.WriteSsa(isNeg); w.WriteAscii(" = arith.cmpi slt, "); w.WriteSsa(step64); w.WriteAscii(", "); w.WriteSsa(z64); w.WriteAscii(" : i64\n")
                    let okN = this.FreshSsa()
                    w.WriteIndent(indent + 1); w.WriteSsa(okN); w.WriteAscii(" = arith.cmpi sge, "); w.WriteSsa(start64); w.WriteAscii(", "); w.WriteSsa(end64); w.WriteAscii(" : i64\n")
                    let bothN = this.FreshSsa()
                    w.WriteIndent(indent + 1); w.WriteSsa(bothN); w.WriteAscii(" = arith.andi "); w.WriteSsa(isNeg); w.WriteAscii(", "); w.WriteSsa(okN); w.WriteAscii(" : i1\n")
                    let rN = this.FreshSsa()
                    w.WriteIndent(indent + 1); w.WriteSsa(rN); w.WriteAscii(" = scf.if "); w.WriteSsa(bothN); w.WriteAscii(" -> (i64) {\n")
                    let dN = this.FreshSsa()
                    w.WriteIndent(indent + 2); w.WriteSsa(dN); w.WriteAscii(" = arith.subi "); w.WriteSsa(start64); w.WriteAscii(", "); w.WriteSsa(end64); w.WriteAscii(" : i64\n")
                    let nsN = this.FreshSsa()
                    w.WriteIndent(indent + 2); w.WriteSsa(nsN); w.WriteAscii(" = arith.subi "); w.WriteSsa(z64); w.WriteAscii(", "); w.WriteSsa(step64); w.WriteAscii(" : i64\n")
                    let qN = this.FreshSsa()
                    w.WriteIndent(indent + 2); w.WriteSsa(qN); w.WriteAscii(" = arith.divsi "); w.WriteSsa(dN); w.WriteAscii(", "); w.WriteSsa(nsN); w.WriteAscii(" : i64\n")
                    let nN = this.FreshSsa()
                    w.WriteIndent(indent + 2); w.WriteSsa(nN); w.WriteAscii(" = arith.addi "); w.WriteSsa(qN); w.WriteAscii(", "); w.WriteSsa(o64); w.WriteAscii(" : i64\n")
                    w.WriteIndent(indent + 2); w.WriteAscii("scf.yield "); w.WriteSsa(nN); w.WriteAscii(" : i64\n")
                    w.WriteIndent(indent + 1); w.WriteAscii("} else {\n")
                    w.WriteIndent(indent + 2); w.WriteAscii("scf.yield "); w.WriteSsa(z64); w.WriteAscii(" : i64\n")
                    w.WriteIndent(indent + 1); w.WriteAscii("}\n")
                    w.WriteIndent(indent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(rN); w.WriteAscii(" : i64\n")
                    w.WriteIndent(indent); w.WriteAscii("}\n")
                    let cntIdx = this.Coerce(indent, cnt64, MlirValKind.I64, MlirValKind.Index)
                    let arrS = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(arrS); w.WriteAscii(" = memref.alloc("); w.WriteSsa(cntIdx); w.WriteAscii(") : "); writeValKind w arrK; w.WriteByte('\n'B)
                    let c0 = this.EmitZeroValue(indent, MlirValKind.Index)
                    let c1 = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : index\n")
                    let iv = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteAscii("scf.for "); w.WriteSsa(iv); w.WriteAscii(" = "); w.WriteSsa(c0)
                    w.WriteAscii(" to "); w.WriteSsa(cntIdx); w.WriteAscii(" step "); w.WriteSsa(c1); w.WriteAscii(" {\n")
                    let i64 = this.Coerce(indent + 1, iv, MlirValKind.Index, MlirValKind.I64)
                    let prod = this.FreshSsa()
                    w.WriteIndent(indent + 1); w.WriteSsa(prod); w.WriteAscii(" = arith.muli "); w.WriteSsa(i64); w.WriteAscii(", "); w.WriteSsa(step64); w.WriteAscii(" : i64\n")
                    let val64 = this.FreshSsa()
                    w.WriteIndent(indent + 1); w.WriteSsa(val64); w.WriteAscii(" = arith.addi "); w.WriteSsa(start64); w.WriteAscii(", "); w.WriteSsa(prod); w.WriteAscii(" : i64\n")
                    let cv = this.Coerce(indent + 1, val64, MlirValKind.I64, elemK)
                    w.WriteIndent(indent + 1); w.WriteAscii("memref.store "); w.WriteSsa(cv); w.WriteAscii(", "); w.WriteSsa(arrS); w.WriteByte('['B); w.WriteSsa(iv); w.WriteAscii("] : "); writeValKind w arrK; w.WriteByte('\n'B)
                    w.WriteIndent(indent); w.WriteAscii("}\n")
                    struct (arrS, arrK)
                else
                let arrK = if nodeMlirK >= MlirValKind.MemRefI8 then nodeMlirK else MlirValKind.MemRefI64
                if n.Right = 0 then
                    let c0 = this.EmitZeroValue(indent, MlirValKind.Index)
                    let emp = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(emp); w.WriteAscii(" = memref.alloc("); w.WriteSsa(c0); w.WriteAscii(") : "); writeValKind w arrK; w.WriteByte('\n'B)
                    struct (emp, arrK)
                else
                let count = n.Right
                let elemK = elemKindOfMemRef arrK
                let raw = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(raw); w.WriteAscii(" = memref.alloc() : memref<"); w.WriteInt(count); w.WriteByte('x'B); writeValKind w elemK; w.WriteAscii(">\n")
                let cast = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(cast); w.WriteAscii(" = memref.cast "); w.WriteSsa(raw)
                w.WriteAscii(" : memref<"); w.WriteInt(count); w.WriteByte('x'B); writeValKind w elemK; w.WriteAscii("> to "); writeValKind w arrK; w.WriteByte('\n'B)
                for i = 0 to n.Right - 1 do
                    let elLocal = a.Extra.[n.Left + i]
                    if elLocal >= 0 && elLocal < a.NodeCount then
                        let elG = baseId + elLocal
                        let struct (eS, eK) = this.EmitExpr(elG, indent, depth + 1)
                        let ce =
                            if arrK = MlirValKind.MemRefI64 && eK = MlirValKind.MemRefI8 then
                                usesRefBoxing <- true
                                let h = this.FreshSsa()
                                w.WriteIndent(indent); w.WriteSsa(h); w.WriteAscii(" = func.call @__phg_box_ref("); w.WriteSsa(eS); w.WriteAscii(") : (memref<?xi8>) -> i64\n")
                                h
                            else this.CoerceSigned(indent, eS, eK, elemK, isUnsignedNode ts rev elG)
                        let idxS = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(idxS); w.WriteAscii(" = arith.constant "); w.WriteInt(i); w.WriteAscii(" : index\n")
                        w.WriteIndent(indent); w.WriteAscii("memref.store "); w.WriteSsa(ce); w.WriteAscii(", "); w.WriteSsa(cast)
                        w.WriteByte('['B); w.WriteSsa(idxS); w.WriteAscii("] : "); writeValKind w arrK; w.WriteByte('\n'B)
                struct (cast, arrK)

            | NodeKind.ExprIndexGet ->
                if n.Left >= 0 && n.Right >= 0 && n.Left < a.NodeCount && n.Right < a.NodeCount then
                    let arrG = baseId + n.Left
                    let idxG = baseId + n.Right
                    let struct (arrS, arrK) = this.EmitExpr(arrG, indent, depth + 1)
                    let struct (idxS, idxK) = this.EmitExpr(idxG, indent, depth + 1)
                    let iIdx = this.CoerceSigned(indent, idxS, idxK, MlirValKind.Index, isUnsignedNode ts rev idxG)
                    this.EmitArrayRead(g, arrG, indent, arrS, arrK, iIdx, nodeMlirK)
                else
                    let s = this.EmitZeroValue(indent, nodeMlirK)
                    struct (s, nodeMlirK)

            | NodeKind.ExprIndexSet ->
                if n.Left >= 0 && n.Right >= 0 && n.Left < a.NodeCount && n.Right < a.NodeCount then
                    let lhsN = a.Nodes.[n.Left]
                    if byte (lhsN.Header &&& 0xFF) = NodeKind.ExprIndexGet && lhsN.Left >= 0 && lhsN.Right >= 0 then
                        let struct (arrS, arrK) = this.EmitExpr(baseId + lhsN.Left, indent, depth + 1)
                        let idxG = baseId + lhsN.Right
                        let struct (idxS, idxK) = this.EmitExpr(idxG, indent, depth + 1)
                        let valG = baseId + n.Right
                        let struct (valS, valK) = this.EmitExpr(valG, indent, depth + 1)
                        let iIdx = this.CoerceSigned(indent, idxS, idxK, MlirValKind.Index, isUnsignedNode ts rev idxG)
                        if arrK >= MlirValKind.MemRefI8 then
                            let elemK = elemKindOfMemRef arrK
                            let vC =
                                if arrK = MlirValKind.MemRefI64 && valK = MlirValKind.MemRefI8 then
                                    usesRefBoxing <- true
                                    let h = this.FreshSsa()
                                    w.WriteIndent(indent); w.WriteSsa(h); w.WriteAscii(" = func.call @__phg_box_ref("); w.WriteSsa(valS); w.WriteAscii(") : (memref<?xi8>) -> i64\n")
                                    h
                                else this.CoerceSigned(indent, valS, valK, elemK, isUnsignedNode ts rev valG)
                            w.WriteIndent(indent); w.WriteAscii("memref.store "); w.WriteSsa(vC); w.WriteAscii(", "); w.WriteSsa(arrS)
                            w.WriteByte('['B); w.WriteSsa(iIdx); w.WriteAscii("] : "); writeValKind w arrK; w.WriteByte('\n'B)
                let u = this.EmitZeroValue(indent, MlirValKind.I32)
                struct (u, MlirValKind.I32)

            | NodeKind.ExprAddressOf ->
                if n.Left >= 0 && n.Left < a.NodeCount then
                    this.EmitExpr(baseId + n.Left, indent, depth + 1)
                else
                    let s = this.EmitZeroValue(indent, nodeMlirK)
                    struct (s, nodeMlirK)

            | NodeKind.ExprTypeApp ->
                if n.Right >= 1 then this.EmitExpr(baseId + a.Extra.[n.Left], indent, depth + 1)
                else
                    let s = this.EmitZeroValue(indent, nodeMlirK)
                    struct (s, nodeMlirK)

            | NodeKind.ExprLazy ->
                // Allocate heap-bump ContinuationFrame (`[0]=StateTag(0)`, `[4]=lazyId`, `[8]=cached`, `[16..]=captures`)
                let lid = ws.LazyIdByNode.[g]
                let capStart = ws.LocalFnCapStart.[g]
                let capCnt = ws.LocalFnCapCount.[g]
                let frameBytes = max 24 (16 + capCnt * 8)
                let frame = this.AllocHeapBytes(indent, frameBytes)
                let z32 = this.EmitZeroValue(indent, MlirValKind.I32)
                this.StoreBytesPortable(indent, frame, 0, z32, MlirValKind.I32)
                let idS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(idS); w.WriteAscii(" = arith.constant "); w.WriteInt(lid); w.WriteAscii(" : i32\n")
                this.StoreBytesPortable(indent, frame, 4, idS, MlirValKind.I32)
                for ci = 0 to capCnt - 1 do
                    let capDef = ws.LiftedCapDefs.[capStart + ci]
                    let capK = ws.LiftedCapKinds.[capStart + ci]
                    if ws.DefSsa.[capDef] >= 0 then
                        let struct (ds, dk) = this.ReadDefSsa(indent, capDef)
                        let cv = this.Coerce(indent, ds, dk, capK)
                        this.StoreBytesPortable(indent, frame, 16 + ci * 8, cv, capK)
                struct (frame, MlirValKind.MemRefI8)

            | NodeKind.ExprCompExpr ->
                if incrCompSet.Contains(g) then
                    // `incremental { let! ... return ... }` -> allocate lifted closure env, box, negate, and register as Ranvier Memo (`Incremental<'T>` = `Memo<'T>`)!
                    usesSignals <- true; usesSignalClosures <- true; usesRefBoxing <- true
                    let cid = ws.ClosureIdByNode.[g]
                    let capStart = ws.LocalFnCapStart.[g]
                    let capCnt = ws.LocalFnCapCount.[g]
                    let envBytes = max 16 (8 + capCnt * 8)
                    let env = this.AllocHeapBytes(indent, envBytes)
                    let idS = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(idS); w.WriteAscii(" = arith.constant "); w.WriteInt(cid); w.WriteAscii(" : i64\n")
                    this.StoreBytesPortable(indent, env, 0, idS, MlirValKind.I64)
                    for ci = 0 to capCnt - 1 do
                        let capDef = ws.LiftedCapDefs.[capStart + ci]
                        let capK = ws.LiftedCapKinds.[capStart + ci]
                        if ws.DefSsa.[capDef] >= 0 then
                            let struct (ds, dk) = this.ReadDefSsa(indent, capDef)
                            let cv = this.Coerce(indent, ds, dk, capK)
                            this.StoreBytesPortable(indent, env, 8 + ci * 8, cv, capK)
                    let h = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(h); w.WriteAscii(" = func.call @__phg_box_ref("); w.WriteSsa(env); w.WriteAscii(") : (memref<?xi8>) -> i64\n")
                    let z64 = this.EmitZeroValue(indent, MlirValKind.I64)
                    let negH = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(negH); w.WriteAscii(" = arith.subi "); w.WriteSsa(z64); w.WriteAscii(", "); w.WriteSsa(h); w.WriteAscii(" : i64\n")
                    let mid = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(mid); w.WriteAscii(" = func.call @__memo_create("); w.WriteSsa(negH); w.WriteAscii(") : (i64) -> i64\n")
                    struct (mid, MlirValKind.I64)
                else
                    // Allocate heap-bump descriptor (`[0]=seqId` for seq, `[0]=20000 - sid` for async, `[8..]=captured args`)
                    let sid = ws.SeqIdByNode.[g]
                    let tagVal = if sid < 0 then 20000 - sid else sid
                    let capStart = ws.LocalFnCapStart.[g]
                    let capCnt = ws.LocalFnCapCount.[g]
                    let descBytes = max 16 (8 + capCnt * 8)
                    let desc = this.AllocHeapBytes(indent, descBytes)
                    let idS = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(idS); w.WriteAscii(" = arith.constant "); w.WriteInt(tagVal); w.WriteAscii(" : i64\n")
                    this.StoreBytesPortable(indent, desc, 0, idS, MlirValKind.I64)
                    for ci = 0 to capCnt - 1 do
                        let capDef = ws.LiftedCapDefs.[capStart + ci]
                        let capK = ws.LiftedCapKinds.[capStart + ci]
                        if ws.DefSsa.[capDef] >= 0 then
                            let struct (ds, dk) = this.ReadDefSsa(indent, capDef)
                            let cv = this.Coerce(indent, ds, dk, capK)
                            this.StoreBytesPortable(indent, desc, 8 + ci * 8, cv, capK)
                    struct (desc, MlirValKind.MemRefI8)

            | NodeKind.ExprDoBang ->
                usesAsyncRuntime <- true
                if n.Left >= 0 && n.Left < a.NodeCount then
                    let struct (cS, cK) = this.EmitExpr(baseId + n.Left, indent, depth + 1)
                    let compB = this.Coerce(indent, cS, cK, MlirValKind.MemRefI8)
                    let ig = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(ig); w.WriteAscii(" = func.call @__async_run("); w.WriteSsa(compB); w.WriteAscii(") : (memref<?xi8>) -> i64\n")
                let u = this.EmitZeroValue(indent, MlirValKind.I32)
                struct (u, MlirValKind.I32)

            | NodeKind.ExprYieldOrReturn ->
                if n.Left >= 0 && n.Left < a.NodeCount then
                    this.EmitExpr(baseId + n.Left, indent, depth + 1)
                else
                    let u = this.EmitZeroValue(indent, MlirValKind.I32)
                    struct (u, MlirValKind.I32)

            | NodeKind.ExprYieldOrReturnFrom ->
                usesAsyncRuntime <- true
                if n.Left >= 0 && n.Left < a.NodeCount then
                    let struct (cS, cK) = this.EmitExpr(baseId + n.Left, indent, depth + 1)
                    let compB = this.Coerce(indent, cS, cK, MlirValKind.MemRefI8)
                    let rBits = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(rBits); w.WriteAscii(" = func.call @__async_run("); w.WriteSsa(compB); w.WriteAscii(") : (memref<?xi8>) -> i64\n")
                    let rv = this.EmitFromBits64(indent, rBits, nodeMlirK)
                    struct (rv, nodeMlirK)
                else
                    let u = this.EmitZeroValue(indent, nodeMlirK)
                    struct (u, nodeMlirK)

            | NodeKind.ExprLambda | NodeKind.ExprMatchLambda ->
                // Allocate heap-bump closure environment (`[0]=closureId`, `[8..]=aligned capture slots`)
                let cid = ws.ClosureIdByNode.[g]
                let capStart = ws.LocalFnCapStart.[g]
                let capCnt = ws.LocalFnCapCount.[g]
                let envBytes = max 16 (8 + capCnt * 8)
                let env = this.AllocHeapBytes(indent, envBytes)
                let idS = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(idS); w.WriteAscii(" = arith.constant "); w.WriteInt(cid); w.WriteAscii(" : i64\n")
                this.StoreBytesPortable(indent, env, 0, idS, MlirValKind.I64)
                for ci = 0 to capCnt - 1 do
                    let capDef = ws.LiftedCapDefs.[capStart + ci]
                    let capK = ws.LiftedCapKinds.[capStart + ci]
                    if ws.DefSsa.[capDef] >= 0 then
                        let struct (ds, dk) = this.ReadDefSsa(indent, capDef)
                        let cv = this.Coerce(indent, ds, dk, capK)
                        this.StoreBytesPortable(indent, env, 8 + ci * 8, cv, capK)
                struct (env, MlirValKind.MemRefI8)

            | NodeKind.ExprInterpString ->
                // Interpolated string `$"...{e1}...{e2}..."` -> pure portable MLIR concatenation via `@__phg_str_concat2`!
                let emitLiteralSlice (bytes: byte[]) (startIdx: int) (endIdx: int) : int =
                    let decoded = ResizeArray<byte>(max 0 (endIdx - startIdx))
                    let mutable i = startIdx
                    while i < endIdx do
                        let b = bytes.[i]
                        if b = '\\'B && i + 1 < endIdx then
                            let nb = bytes.[i + 1]
                            match nb with
                            | 'n'B -> decoded.Add(10uy); i <- i + 2
                            | 'r'B -> decoded.Add(13uy); i <- i + 2
                            | 't'B -> decoded.Add(9uy); i <- i + 2
                            | '"'B -> decoded.Add('"'B); i <- i + 2
                            | '\\'B -> decoded.Add('\\'B); i <- i + 2
                            | _ -> decoded.Add(nb); i <- i + 2
                        elif (b = '{'B || b = '}'B) && i + 1 < endIdx && bytes.[i + 1] = b then
                            decoded.Add(b); i <- i + 2
                        else
                            decoded.Add(b); i <- i + 1
                    if decoded.Count = 0 then -1
                    else
                        let lenS = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(lenS); w.WriteAscii(" = arith.constant "); w.WriteInt(decoded.Count); w.WriteAscii(" : index\n")
                        let buf = this.FreshSsa()
                        w.WriteIndent(indent); w.WriteSsa(buf); w.WriteAscii(" = memref.alloc("); w.WriteSsa(lenS); w.WriteAscii(") : memref<?xi8>\n")
                        for j = 0 to decoded.Count - 1 do
                            let idxS = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(idxS); w.WriteAscii(" = arith.constant "); w.WriteInt(j); w.WriteAscii(" : index\n")
                            let chS = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(chS); w.WriteAscii(" = arith.constant "); w.WriteInt(int decoded.[j]); w.WriteAscii(" : i8\n")
                            w.WriteIndent(indent); w.WriteAscii("memref.store "); w.WriteSsa(chS); w.WriteAscii(", "); w.WriteSsa(buf); w.WriteByte('['B); w.WriteSsa(idxS); w.WriteAscii("] : memref<?xi8>\n")
                        buf
                let mutable accS = -1
                let appendPiece (pieceS: int) =
                    if pieceS >= 0 then
                        if accS < 0 then accS <- pieceS
                        else
                            usesStrConcat2 <- true
                            let catS = this.FreshSsa()
                            w.WriteIndent(indent); w.WriteSsa(catS); w.WriteAscii(" = func.call @__phg_str_concat2(")
                            w.WriteSsa(accS); w.WriteAscii(", "); w.WriteSsa(pieceS); w.WriteAscii(") : (memref<?xi8>, memref<?xi8>) -> memref<?xi8>\n")
                            accS <- catS
                for j = 0 to n.Right - 1 do
                    let chLoc = a.Extra.[n.Left + j]
                    if chLoc >= 0 && chLoc < a.NodeCount then
                        let chN = a.Nodes.[chLoc]
                        let chK = byte (chN.Header &&& 0xFF)
                        let isInterpLit =
                            if chK = NodeKind.ExprConst && chN.Token >= 0 && chN.Token < a.TokenCount then
                                let tk = a.Tokens.[chN.Token].Kind
                                tk = TokKind.InterpStart || tk = TokKind.InterpPart || tk = TokKind.InterpEnd || tk = TokKind.InterpFull
                            else false
                        if isInterpLit then
                            let tok = a.Tokens.[chN.Token]
                            let trimL = if tok.Kind = TokKind.InterpStart || tok.Kind = TokKind.InterpFull then 2 else 1
                            let trimR = 1
                            let s0 = tok.Start + trimL
                            let e0 = tok.Start + tok.Length - trimR
                            if e0 > s0 then
                                appendPiece (emitLiteralSlice a.Source s0 e0)
                        else
                            let struct (pS, pK) = this.EmitExpr(baseId + chLoc, indent, depth + 1)
                            let strPiece =
                                if pK = MlirValKind.MemRefI8 then pS
                                elif isIntKind pK || pK = MlirValKind.Index then
                                    usesFormatInt <- true
                                    let v64 = this.Coerce(indent, pS, pK, MlirValKind.I64)
                                    let fs = this.FreshSsa()
                                    w.WriteIndent(indent); w.WriteSsa(fs); w.WriteAscii(" = func.call @__phg_format_int("); w.WriteSsa(v64); w.WriteAscii(") : (i64) -> memref<?xi8>\n")
                                    fs
                                elif isFloatKind pK then
                                    usesFormatInt <- true
                                    usesFormatFloat <- true
                                    let vf = this.Coerce(indent, pS, pK, MlirValKind.F64)
                                    let fs = this.FreshSsa()
                                    w.WriteIndent(indent); w.WriteSsa(fs); w.WriteAscii(" = func.call @__phg_format_float("); w.WriteSsa(vf); w.WriteAscii(") : (f64) -> memref<?xi8>\n")
                                    fs
                                else
                                    this.Coerce(indent, pS, pK, MlirValKind.MemRefI8)
                            appendPiece strPiece
                if accS < 0 then
                    let c0 = this.EmitZeroValue(indent, MlirValKind.Index)
                    let emp = this.FreshSsa()
                    w.WriteIndent(indent); w.WriteSsa(emp); w.WriteAscii(" = memref.alloc("); w.WriteSsa(c0); w.WriteAscii(") : memref<?xi8>\n")
                    accS <- emp
                struct (accS, MlirValKind.MemRefI8)

            | NodeKind.ExprDo | NodeKind.ExprDoBang ->
                if n.Left >= 0 && n.Left < a.NodeCount then
                    this.EmitExpr(baseId + n.Left, indent, depth + 1) |> ignore
                let s = this.EmitZeroValue(indent, MlirValKind.I32)
                struct (s, MlirValKind.I32)

            | NodeKind.ExprAssert ->
                if n.Left >= 0 && n.Left < a.NodeCount then
                    let struct (cS, cK) = this.EmitExpr(baseId + n.Left, indent, depth + 1)
                    let cond = this.Coerce(indent, cS, cK, MlirValKind.I1)
                    w.WriteIndent(indent); w.WriteAscii("cf.assert "); w.WriteSsa(cond); w.WriteAscii(", \"assertion failed\"\n")
                let s = this.EmitZeroValue(indent, MlirValKind.I32)
                struct (s, MlirValKind.I32)

            | _ ->
                if k <> NodeKind.ExprNull then
                    this.RecordUnsupported(g, $"unsupported expression kind {int k}")
                let s = this.EmitZeroValue(indent, nodeMlirK)
                struct (s, nodeMlirK)

    /// Helper for `Array.get` and `arr.[idx]` with Phase 3 static + Phase 5 `cvc5-1.3.0` SMT guard elision!
    member private this.EmitArrayRead(siteG: int, arrG: int, indent: int, arrS: int, arrK: byte, iIdx: int, nodeMlirK: byte) : struct (int * byte) =
        let copIdx = ws.CollOpByNode.[siteG]
        let staticSafe = copIdx >= 0 && copIdx < rev.Regions.OpCount && rev.Regions.Ops.[copIdx].BoundsProvenSafe
        let smtSafe = isSiteKindSmtDischarged &smtElision siteG PhgObligationKind.ArrayIndexBounds
        if copIdx >= 0 && copIdx < rev.Regions.OpCount && not staticSafe && not smtSafe then
            let zIdx = this.EmitZeroValue(indent, MlirValKind.Index)
            let ge0 = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(ge0); w.WriteAscii(" = arith.cmpi sge, "); w.WriteSsa(iIdx); w.WriteAscii(", "); w.WriteSsa(zIdx); w.WriteAscii(" : index\n")
            w.WriteIndent(indent); w.WriteAscii("cf.assert "); w.WriteSsa(ge0); w.WriteAscii(", \"array index negative\"\n")
        if arrK >= MlirValKind.MemRefI8 then
            let elemK = elemKindOfMemRef arrK
            let ld = this.FreshSsa()
            w.WriteIndent(indent); w.WriteSsa(ld); w.WriteAscii(" = memref.load "); w.WriteSsa(arrS)
            w.WriteByte('['B); w.WriteSsa(iIdx); w.WriteAscii("] : "); writeValKind w arrK; w.WriteByte('\n'B)
            if arrK = MlirValKind.MemRefI64 && nodeMlirK = MlirValKind.MemRefI8 then
                usesRefBoxing <- true
                let unboxed = this.FreshSsa()
                w.WriteIndent(indent); w.WriteSsa(unboxed); w.WriteAscii(" = func.call @__phg_unbox_ref("); w.WriteSsa(ld); w.WriteAscii(") : (i64) -> memref<?xi8>\n")
                struct (unboxed, MlirValKind.MemRefI8)
            elif isIntKind elemK && isIntKind nodeMlirK && elemK <> nodeMlirK then
                let arrIsStr = arrG >= 0 && arrG < sn && ts.KindOf(rev.NodeType.[arrG]) = PhgTypeKind.String
                let isUns = arrIsStr || isUnsignedArrayElem rev arrG || isUnsignedNode ts rev siteG
                let coerced = this.CoerceSigned(indent, ld, elemK, nodeMlirK, isUns)
                struct (coerced, nodeMlirK)
            else
                struct (ld, elemK)
        else
            let s = this.EmitZeroValue(indent, nodeMlirK)
            struct (s, nodeMlirK)

    /// Check whether all pattern variables inside `patLocal` have zero references (`NodeRefCount = 0`).
    member private this.ParamHasZeroRefs(f: int, patLocal: int) : bool =
        let a = arenas.[f]
        if patLocal < 0 || patLocal >= a.NodeCount then true
        else
            let g = rev.FileNodeBases.[f] + patLocal
            let p = a.Nodes.[patLocal]
            match byte (p.Header &&& 0xFF) with
            | NodeKind.PatWild | NodeKind.PatUnit -> true
            | NodeKind.PatNamed -> ws.NodeRefCount.[g] = 0
            | NodeKind.PatParen | NodeKind.PatTyped -> this.ParamHasZeroRefs(f, p.Left)
            | NodeKind.PatAttrib -> this.ParamHasZeroRefs(f, p.Right)
            | NodeKind.PatLongIdent -> ws.NodeRefCount.[g] = 0
            | _ -> false

    /// Emit lifted `@__seq_next_<seqG>(%desc: memref<?xi8>, %frame: memref<?xi8>) -> i1` general step-machine!
    /// Supports multi-`yield`, `yield!`, `if cond then yield`, `let`/`let mutable`, `while`, `for x in lo..hi`, and side-effect statements!
    /// Frame layout (256 bytes): `[0]=pc (i64)`, `[8]=currentBits (i64)`, `[16 + s*8]=local/loop/sub-iterator slots (up to 30 slots)`.
    member private this.EmitSeqStateMachine(seqG: int) =
        usesSeqRuntime <- true
        let f = int rev.NodeFile.[seqG]
        let a = arenas.[f]
        let baseId = rev.FileNodeBases.[f]
        let seqNode = a.Nodes.[rev.SyntaxOrigin.[seqG]]
        let bodyLocal = if seqNode.Right >= 0 && seqNode.Right < a.NodeCount then seqNode.Right else seqNode.Left

        // Step kinds:
        // 0 = Stmt(loc)
        // 1 = LetBind(bindLoc, slotIdx)
        // 2 = Yield(exprLoc)
        // 3 = IfYield(condLoc, exprLoc)
        // 4 = YieldBang(subExprLoc, descSlot, frameSlot, activeSlot)
        // 5 = WhileHead(condLoc, yieldCondLoc, yieldExprLoc, preStart, preCnt, postStart, postCnt, postPc, afterPc)
        // 6 = WhilePost(postStart, postCnt, headPc)
        // 7 = ForInit(loLoc, hiLoc, ivSlot, hiSlot, loopPc)
        // 8 = ForBody(patLoc, ivSlot, hiSlot, yieldCondLoc, yieldExprLoc, preStart, preCnt, postStart, postCnt)
        let sKind = ResizeArray<int>()
        let sA = ResizeArray<int>()
        let sB = ResizeArray<int>()
        let sC = ResizeArray<int>()
        let sD = ResizeArray<int>()
        let sE = ResizeArray<int>()
        let sF = ResizeArray<int>()
        let sG = ResizeArray<int>()
        let sH = ResizeArray<int>()
        let sI = ResizeArray<int>()
        let auxStmts = ResizeArray<int>()

        let localBindLocs = ResizeArray<int>()
        let localBindKinds = ResizeArray<byte>()
        let localBindSlots = ResizeArray<int>()
        let mutable nextSlot = 0
        let allocSlot () =
            let s = nextSlot
            nextSlot <- s + 1
            s

        let addStep (k: int) (a0: int) (b0: int) (c0: int) (d0: int) (e0: int) (f0: int) (g0: int) (h0: int) (i0: int) =
            let idx = sKind.Count
            sKind.Add(k); sA.Add(a0); sB.Add(b0); sC.Add(c0); sD.Add(d0); sE.Add(e0); sF.Add(f0); sG.Add(g0); sH.Add(h0); sI.Add(i0)
            idx

        let rec tryUnwrapCondYield (locId: int) : int =
            if locId < 0 || locId >= a.NodeCount then -1
            else
                let nd = a.Nodes.[locId]
                match byte (nd.Header &&& 0xFF) with
                | NodeKind.ExprYieldOrReturn -> nd.Left
                | NodeKind.ExprParen -> tryUnwrapCondYield nd.Left
                | NodeKind.ExprIf when nd.Right = 2 -> tryUnwrapCondYield (a.Extra.[nd.Left + 1])
                | _ -> -1

        let decomposeLoopBody (locId: int) =
            let pre = ResizeArray<int>()
            let post = ResizeArray<int>()
            let mutable yCond = -1
            let mutable yExpr = -1
            let mutable seen = false
            let rec walk (id: int) =
                if id >= 0 && id < a.NodeCount then
                    let nd = a.Nodes.[id]
                    match byte (nd.Header &&& 0xFF) with
                    | NodeKind.ExprSeq ->
                        walk nd.Left
                        walk nd.Right
                    | NodeKind.ExprYieldOrReturn ->
                        yExpr <- nd.Left
                        seen <- true
                    | NodeKind.ExprIf when nd.Right = 2 ->
                        let ye = tryUnwrapCondYield id
                        if ye >= 0 then
                            yCond <- id
                            yExpr <- ye
                            seen <- true
                        elif not seen then pre.Add(id)
                        else post.Add(id)
                    | _ ->
                        if not seen then pre.Add(id)
                        else post.Add(id)
            walk locId
            let preStart = auxStmts.Count
            for x in pre do auxStmts.Add(x)
            let postStart = auxStmts.Count
            for x in post do auxStmts.Add(x)
            struct (preStart, pre.Count, yCond, yExpr, postStart, post.Count)

        let rec flattenBody (locId: int) =
            if locId >= 0 && locId < a.NodeCount then
                let nd = a.Nodes.[locId]
                match byte (nd.Header &&& 0xFF) with
                | NodeKind.ExprParen -> flattenBody nd.Left
                | NodeKind.ExprSeq ->
                    flattenBody nd.Left
                    flattenBody nd.Right
                | NodeKind.ExprLetOrUse | NodeKind.ExprLetBang ->
                    for j = 0 to nd.Right - 2 do
                        let bLoc = a.Extra.[nd.Left + j]
                        if bLoc >= 0 && bLoc < a.NodeCount then
                            let bn = a.Nodes.[bLoc]
                            if byte (bn.Header &&& 0xFF) = NodeKind.Binding && bn.Right >= 2 then
                                let bG = baseId + bLoc
                                let isMut = (byte ((bn.Header >>> 8) &&& 0xFF) &&& 2uy) <> 0uy
                                if isMut && ws.NodeIsCapturedMut.[bG] <> 0uy then
                                    addStep 1 bLoc -1 0 0 0 0 0 0 0 |> ignore
                                else
                                    let rhsLoc = a.Extra.[bn.Left + 1]
                                    let rhsK =
                                        if rhsLoc >= 0 && rhsLoc < a.NodeCount && byte (a.Nodes.[rhsLoc].Header &&& 0xFF) = NodeKind.ExprCompExpr then MlirValKind.MemRefI8
                                        else classifyPhgType ts regBits rev.NodeType.[bG]
                                    let slot = allocSlot ()
                                    localBindLocs.Add(bLoc)
                                    localBindKinds.Add(rhsK)
                                    localBindSlots.Add(slot)
                                    addStep 1 bLoc slot 0 0 0 0 0 0 0 |> ignore
                    if nd.Right >= 1 then flattenBody (a.Extra.[nd.Left + nd.Right - 1])
                | NodeKind.ExprYieldOrReturn ->
                    addStep 2 nd.Left 0 0 0 0 0 0 0 0 |> ignore
                | NodeKind.ExprYieldOrReturnFrom ->
                    let dSlot = allocSlot ()
                    let fSlot = allocSlot ()
                    let aSlot = allocSlot ()
                    addStep 4 nd.Left dSlot fSlot aSlot 0 0 0 0 0 |> ignore
                | NodeKind.ExprIf when nd.Right >= 2 ->
                    let ye = if nd.Right = 2 then tryUnwrapCondYield locId else -1
                    if ye >= 0 then
                        addStep 3 locId ye 0 0 0 0 0 0 0 |> ignore
                    else
                        addStep 0 locId 0 0 0 0 0 0 0 0 |> ignore
                | NodeKind.ExprWhile | NodeKind.ExprWhileBang ->
                    let struct (preS, preC, yCond, yExpr, postS, postC) = decomposeLoopBody nd.Right
                    let headPc = sKind.Count
                    let postPc = headPc + 1
                    let afterPc = headPc + 2
                    addStep 5 nd.Left yCond yExpr preS preC postS postC postPc afterPc |> ignore
                    addStep 6 postS postC headPc 0 0 0 0 0 0 |> ignore
                | NodeKind.ExprForEach when nd.Right >= 3 ->
                    let patL = a.Extra.[nd.Left]
                    let mutable srcL = a.Extra.[nd.Left + 1]
                    while srcL >= 0 && srcL < a.NodeCount && byte (a.Nodes.[srcL].Header &&& 0xFF) = NodeKind.ExprParen do
                        srcL <- a.Nodes.[srcL].Left
                    if srcL >= 0 && srcL < a.NodeCount && byte (a.Nodes.[srcL].Header &&& 0xFF) = NodeKind.ExprIndexRange then
                        let rn = a.Nodes.[srcL]
                        let isThree = byte ((rn.Header >>> 8) &&& 0xFF) = 1uy
                        let loL, hiL = if isThree && rn.Right >= 3 then a.Extra.[rn.Left], a.Extra.[rn.Left + 2] else rn.Left, rn.Right
                        let ivSlot = allocSlot ()
                        let hiSlot = allocSlot ()
                        let struct (preS, preC, yCond, yExpr, postS, postC) = decomposeLoopBody (a.Extra.[nd.Left + 2])
                        let initPc = sKind.Count
                        let loopPc = initPc + 1
                        let postPc = initPc + 2
                        addStep 7 loL hiL ivSlot hiSlot loopPc 0 0 0 0 |> ignore
                        addStep 8 patL ivSlot hiSlot yCond yExpr preS preC postPc (postPc + 1) |> ignore
                        addStep 6 postS postC loopPc 0 0 0 0 0 0 |> ignore
                    else
                        addStep 0 locId 0 0 0 0 0 0 0 0 |> ignore
                | NodeKind.ExprFor when nd.Right >= 4 ->
                    let patL = a.Extra.[nd.Left]
                    let loL = a.Extra.[nd.Left + 1]
                    let hiL = a.Extra.[nd.Left + 2]
                    let ivSlot = allocSlot ()
                    let hiSlot = allocSlot ()
                    let struct (preS, preC, yCond, yExpr, postS, postC) = decomposeLoopBody (a.Extra.[nd.Left + 3])
                    let initPc = sKind.Count
                    let loopPc = initPc + 1
                    let postPc = initPc + 2
                    addStep 7 loL hiL ivSlot hiSlot loopPc 0 0 0 0 |> ignore
                    addStep 8 patL ivSlot hiSlot yCond yExpr preS preC postPc (postPc + 1) |> ignore
                    addStep 6 postS postC loopPc 0 0 0 0 0 0 |> ignore
                | _ ->
                    addStep 0 locId 0 0 0 0 0 0 0 0 |> ignore

        flattenBody bodyLocal
        let numSteps = sKind.Count

        nextSsa <- 0
        let descSsa = this.FreshSsa()
        let frameSsa = this.FreshSsa()
        w.WriteAscii("  func.func @__seq_next_"); w.WriteInt(seqG); w.WriteByte('('B)
        w.WriteSsa(descSsa); w.WriteAscii(": memref<?xi8>, "); w.WriteSsa(frameSsa); w.WriteAscii(": memref<?xi8>) -> i1 {\n")

        // Bind captured local mutable globals `@gmut_<mg>`
        for mi = 0 to mutGlobalCount - 1 do
            let mg = ws.MutGlobals.[mi]
            if ws.NodeIsCapturedMut.[mg] <> 0uy then
                let mf = int rev.NodeFile.[mg]
                let mbn = arenas.[mf].Nodes.[rev.SyntaxOrigin.[mg]]
                if mbn.Right >= 1 then
                    ws.DefSsa.[mg] <- mg; ws.DefKind.[mg] <- ws.FnRetKind.[mg]; ws.DefIsSlot.[mg] <- 2uy
                    this.BindPatternToGlobal(mf, arenas.[mf].Extra.[mbn.Left], mg, ws.FnRetKind.[mg])

        // Unpack captured outer values from `%desc[8 + ci*8]`
        let capStart = ws.LocalFnCapStart.[seqG]
        let capCnt = ws.LocalFnCapCount.[seqG]
        for ci = 0 to capCnt - 1 do
            let capDef = ws.LiftedCapDefs.[capStart + ci]
            let capK = ws.LiftedCapKinds.[capStart + ci]
            let v = this.LoadBytesPortable(2, descSsa, 8 + ci * 8, capK)
            ws.DefSsa.[capDef] <- v; ws.DefKind.[capDef] <- capK; ws.DefIsSlot.[capDef] <- 0uy

        // Allocate stack slots for every `StepLet` local (loaded from `%frame[16 + slot*8]` on entry!)
        let localStackSsa = Array.zeroCreate<int> localBindLocs.Count
        for j = 0 to localBindLocs.Count - 1 do
            let bLoc = localBindLocs.[j]
            let bG = baseId + bLoc
            let bn = a.Nodes.[bLoc]
            let lk = localBindKinds.[j]
            let frameOff = 16 + localBindSlots.[j] * 8
            let bits = this.LoadBytesPortable(2, frameSsa, frameOff, MlirValKind.I64)
            let lv = this.EmitFromBits64(2, bits, lk)
            if lk = MlirValKind.MemRefI8 then
                let slot = this.FreshSsa()
                w.WriteAscii("    "); w.WriteSsa(slot); w.WriteAscii(" = memref.alloca() : memref<1xmemref<?xi8>>\n")
                let c0i = this.EmitZeroValue(2, MlirValKind.Index)
                w.WriteAscii("    memref.store "); w.WriteSsa(lv); w.WriteAscii(", "); w.WriteSsa(slot); w.WriteByte('['B); w.WriteSsa(c0i); w.WriteAscii("] : memref<1xmemref<?xi8>>\n")
                localStackSsa.[j] <- slot
                ws.DefSsa.[bG] <- slot; ws.DefKind.[bG] <- lk; ws.DefIsSlot.[bG] <- 3uy
                this.BindPatternToSsa(f, a.Extra.[bn.Left], slot, lk, 3uy)
            else
                let slot = this.FreshSsa()
                w.WriteAscii("    "); w.WriteSsa(slot); w.WriteAscii(" = memref.alloca() : memref<"); writeValKind w lk; w.WriteAscii(">\n")
                w.WriteAscii("    memref.store "); w.WriteSsa(lv); w.WriteAscii(", "); w.WriteSsa(slot); w.WriteAscii("[] : memref<"); writeValKind w lk; w.WriteAscii(">\n")
                localStackSsa.[j] <- slot
                ws.DefSsa.[bG] <- slot; ws.DefKind.[bG] <- lk; ws.DefIsSlot.[bG] <- 1uy
                this.BindPatternToSsa(f, a.Extra.[bn.Left], slot, lk, 1uy)

        let saveLocals (ind: int) =
            for j = 0 to localBindLocs.Count - 1 do
                let lk = localBindKinds.[j]
                let frameOff = 16 + localBindSlots.[j] * 8
                let lv =
                    if lk = MlirValKind.MemRefI8 then
                        let c0i = this.EmitZeroValue(ind, MlirValKind.Index)
                        let s = this.FreshSsa()
                        w.WriteIndent(ind); w.WriteSsa(s); w.WriteAscii(" = memref.load "); w.WriteSsa(localStackSsa.[j]); w.WriteByte('['B); w.WriteSsa(c0i); w.WriteAscii("] : memref<1xmemref<?xi8>>\n")
                        s
                    else
                        let s = this.FreshSsa()
                        w.WriteIndent(ind); w.WriteSsa(s); w.WriteAscii(" = memref.load "); w.WriteSsa(localStackSsa.[j]); w.WriteAscii("[] : memref<"); writeValKind w lk; w.WriteAscii(">\n")
                        s
                let bits = this.EmitToBits64(ind, lv, lk)
                this.StoreBytesPortable(ind, frameSsa, frameOff, bits, MlirValKind.I64)

        let setPc (ind: int) (pcVal: int) =
            let pS = this.FreshSsa()
            w.WriteIndent(ind); w.WriteSsa(pS); w.WriteAscii(" = arith.constant "); w.WriteInt(pcVal); w.WriteAscii(" : i64\n")
            this.StoreBytesPortable(ind, frameSsa, 0, pS, MlirValKind.I64)

        let doneSlot = this.FreshSsa()
        let yieldSlot = this.FreshSsa()
        let fInit = this.EmitZeroValue(2, MlirValKind.I1)
        w.WriteAscii("    "); w.WriteSsa(doneSlot); w.WriteAscii(" = memref.alloca() : memref<i1>\n")
        w.WriteAscii("    memref.store "); w.WriteSsa(fInit); w.WriteAscii(", "); w.WriteSsa(doneSlot); w.WriteAscii("[] : memref<i1>\n")
        w.WriteAscii("    "); w.WriteSsa(yieldSlot); w.WriteAscii(" = memref.alloca() : memref<i1>\n")
        w.WriteAscii("    memref.store "); w.WriteSsa(fInit); w.WriteAscii(", "); w.WriteSsa(yieldSlot); w.WriteAscii("[] : memref<i1>\n")

        let markYielded (ind: int) =
            let t1 = this.FreshSsa()
            w.WriteIndent(ind); w.WriteSsa(t1); w.WriteAscii(" = arith.constant true\n")
            w.WriteIndent(ind); w.WriteAscii("memref.store "); w.WriteSsa(t1); w.WriteAscii(", "); w.WriteSsa(yieldSlot); w.WriteAscii("[] : memref<i1>\n")
            w.WriteIndent(ind); w.WriteAscii("memref.store "); w.WriteSsa(t1); w.WriteAscii(", "); w.WriteSsa(doneSlot); w.WriteAscii("[] : memref<i1>\n")

        let rec emitCondYieldChain (ind: int) (condOrIfLoc: int) : int =
            if condOrIfLoc < 0 || condOrIfLoc >= a.NodeCount then
                this.EmitZeroValue(ind, MlirValKind.I1)
            else
                let nd = a.Nodes.[condOrIfLoc]
                match byte (nd.Header &&& 0xFF) with
                | NodeKind.ExprParen -> emitCondYieldChain ind nd.Left
                | NodeKind.ExprIf when nd.Right = 2 && tryUnwrapCondYield condOrIfLoc >= 0 ->
                    let cL = a.Extra.[nd.Left]
                    let mutable tL = a.Extra.[nd.Left + 1]
                    while tL >= 0 && tL < a.NodeCount && byte (a.Nodes.[tL].Header &&& 0xFF) = NodeKind.ExprParen do
                        tL <- a.Nodes.[tL].Left
                    let struct (cS, cK) = this.EmitExpr(baseId + cL, ind, 0)
                    let c1 = this.Coerce(ind, cS, cK, MlirValKind.I1)
                    if tL >= 0 && tL < a.NodeCount && byte (a.Nodes.[tL].Header &&& 0xFF) = NodeKind.ExprYieldOrReturn then
                        c1
                    else
                        let res = this.FreshSsa()
                        w.WriteIndent(ind); w.WriteSsa(res); w.WriteAscii(" = scf.if "); w.WriteSsa(c1); w.WriteAscii(" -> (i1) {\n")
                        let innerC = emitCondYieldChain (ind + 1) tL
                        w.WriteIndent(ind + 1); w.WriteAscii("scf.yield "); w.WriteSsa(innerC); w.WriteAscii(" : i1\n")
                        w.WriteIndent(ind); w.WriteAscii("} else {\n")
                        let fC = this.EmitZeroValue(ind + 1, MlirValKind.I1)
                        w.WriteIndent(ind + 1); w.WriteAscii("scf.yield "); w.WriteSsa(fC); w.WriteAscii(" : i1\n")
                        w.WriteIndent(ind); w.WriteAscii("}\n")
                        res
                | _ ->
                    let struct (cS, cK) = this.EmitExpr(baseId + condOrIfLoc, ind, 0)
                    this.Coerce(ind, cS, cK, MlirValKind.I1)

        let markExhausted (ind: int) =
            let t1 = this.FreshSsa()
            w.WriteIndent(ind); w.WriteSsa(t1); w.WriteAscii(" = arith.constant true\n")
            w.WriteIndent(ind); w.WriteAscii("memref.store "); w.WriteSsa(t1); w.WriteAscii(", "); w.WriteSsa(doneSlot); w.WriteAscii("[] : memref<i1>\n")

        w.WriteAscii("    scf.while : () -> () {\n")
        let dLd = this.FreshSsa()
        w.WriteAscii("      "); w.WriteSsa(dLd); w.WriteAscii(" = memref.load "); w.WriteSsa(doneSlot); w.WriteAscii("[] : memref<i1>\n")
        let cT0 = this.FreshSsa()
        w.WriteAscii("      "); w.WriteSsa(cT0); w.WriteAscii(" = arith.constant true\n")
        let notDone = this.FreshSsa()
        w.WriteAscii("      "); w.WriteSsa(notDone); w.WriteAscii(" = arith.xori "); w.WriteSsa(dLd); w.WriteAscii(", "); w.WriteSsa(cT0); w.WriteAscii(" : i1\n")
        w.WriteAscii("      scf.condition("); w.WriteSsa(notDone); w.WriteAscii(")\n")
        w.WriteAscii("    } do {\n")
        let pcIdx = this.LoadBytesPortable(3, frameSsa, 0, MlirValKind.Index)
        w.WriteAscii("      scf.index_switch "); w.WriteSsa(pcIdx); w.WriteByte('\n'B)
        for stIdx = 0 to numSteps - 1 do
            w.WriteAscii("      case "); w.WriteInt(stIdx); w.WriteAscii(" {\n")
            match sKind.[stIdx] with
            | 0 -> // Stmt(loc)
                this.EmitExpr(baseId + sA.[stIdx], 4, 0) |> ignore
                setPc 4 (stIdx + 1)
            | 1 -> // LetBind(bindLoc, slotIdx)
                let bLoc = sA.[stIdx]
                let slotIdx = sB.[stIdx]
                let bG = baseId + bLoc
                let bn = a.Nodes.[bLoc]
                let struct (rhsS, rhsK) = this.EmitExpr(baseId + a.Extra.[bn.Left + 1], 4, 0)
                if slotIdx < 0 then
                    let gk = ws.FnRetKind.[bG]
                    let cv = this.Coerce(4, rhsS, rhsK, gk)
                    let gRef = this.FreshSsa()
                    w.WriteAscii("        "); w.WriteSsa(gRef); w.WriteAscii(" = memref.get_global @gmut_"); w.WriteInt(bG); w.WriteAscii(" : memref<1x"); writeValKind w gk; w.WriteAscii(">\n")
                    let c0i = this.EmitZeroValue(4, MlirValKind.Index)
                    w.WriteAscii("        memref.store "); w.WriteSsa(cv); w.WriteAscii(", "); w.WriteSsa(gRef); w.WriteByte('['B); w.WriteSsa(c0i); w.WriteAscii("] : memref<1x"); writeValKind w gk; w.WriteAscii(">\n")
                else
                    let mutable lj = -1
                    for j = 0 to localBindSlots.Count - 1 do
                        if localBindSlots.[j] = slotIdx then lj <- j
                    if lj >= 0 then
                        let lk = localBindKinds.[lj]
                        let cv = this.Coerce(4, rhsS, rhsK, lk)
                        if lk = MlirValKind.MemRefI8 then
                            let c0i = this.EmitZeroValue(4, MlirValKind.Index)
                            w.WriteAscii("        memref.store "); w.WriteSsa(cv); w.WriteAscii(", "); w.WriteSsa(localStackSsa.[lj]); w.WriteByte('['B); w.WriteSsa(c0i); w.WriteAscii("] : memref<1xmemref<?xi8>>\n")
                        else
                            w.WriteAscii("        memref.store "); w.WriteSsa(cv); w.WriteAscii(", "); w.WriteSsa(localStackSsa.[lj]); w.WriteAscii("[] : memref<"); writeValKind w lk; w.WriteAscii(">\n")
                setPc 4 (stIdx + 1)
            | 2 -> // Yield(exprLoc)
                let struct (yS, yK) = this.EmitExpr(baseId + sA.[stIdx], 4, 0)
                let bits = this.EmitToBits64(4, yS, yK)
                this.StoreBytesPortable(4, frameSsa, 8, bits, MlirValKind.I64)
                setPc 4 (stIdx + 1)
                markYielded 4
            | 3 -> // IfYield(condLoc, exprLoc)
                let c1 = emitCondYieldChain 4 sA.[stIdx]
                setPc 4 (stIdx + 1)
                w.WriteAscii("        scf.if "); w.WriteSsa(c1); w.WriteAscii(" {\n")
                let struct (yS, yK) = this.EmitExpr(baseId + sB.[stIdx], 5, 0)
                let bits = this.EmitToBits64(5, yS, yK)
                this.StoreBytesPortable(5, frameSsa, 8, bits, MlirValKind.I64)
                markYielded 5
                w.WriteAscii("        }\n")
            | 4 -> // YieldBang(subExprLoc, descSlot, frameSlot, activeSlot)
                let dOff = 16 + sB.[stIdx] * 8
                let fOff = 16 + sC.[stIdx] * 8
                let aOff = 16 + sD.[stIdx] * 8
                let act = this.LoadBytesPortable(4, frameSsa, aOff, MlirValKind.I64)
                let z64 = this.EmitZeroValue(4, MlirValKind.I64)
                let needInit = this.FreshSsa()
                w.WriteAscii("        "); w.WriteSsa(needInit); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(act); w.WriteAscii(", "); w.WriteSsa(z64); w.WriteAscii(" : i64\n")
                w.WriteAscii("        scf.if "); w.WriteSsa(needInit); w.WriteAscii(" {\n")
                let struct (subD, subDK) = this.EmitExpr(baseId + sA.[stIdx], 5, 0)
                let subBuf = this.Coerce(5, subD, subDK, MlirValKind.MemRefI8)
                this.StoreBytesPortable(5, frameSsa, dOff, subBuf, MlirValKind.MemRefI8)
                let subF = this.FreshSsa()
                w.WriteAscii("          "); w.WriteSsa(subF); w.WriteAscii(" = func.call @__seq_alloc_frame() : () -> memref<?xi8>\n")
                this.StoreBytesPortable(5, frameSsa, fOff, subF, MlirValKind.MemRefI8)
                let o64 = this.FreshSsa()
                w.WriteAscii("          "); w.WriteSsa(o64); w.WriteAscii(" = arith.constant 1 : i64\n")
                this.StoreBytesPortable(5, frameSsa, aOff, o64, MlirValKind.I64)
                w.WriteAscii("        }\n")
                let sDesc = this.LoadBytesPortable(4, frameSsa, dOff, MlirValKind.MemRefI8)
                let sFrame = this.LoadBytesPortable(4, frameSsa, fOff, MlirValKind.MemRefI8)
                let hasN = this.FreshSsa()
                w.WriteAscii("        "); w.WriteSsa(hasN); w.WriteAscii(" = func.call @__seq_move_next("); w.WriteSsa(sDesc); w.WriteAscii(", "); w.WriteSsa(sFrame); w.WriteAscii(") : (memref<?xi8>, memref<?xi8>) -> i1\n")
                w.WriteAscii("        scf.if "); w.WriteSsa(hasN); w.WriteAscii(" {\n")
                let curB = this.LoadBytesPortable(5, sFrame, 8, MlirValKind.I64)
                this.StoreBytesPortable(5, frameSsa, 8, curB, MlirValKind.I64)
                markYielded 5
                w.WriteAscii("        } else {\n")
                let z0b = this.EmitZeroValue(5, MlirValKind.I64)
                this.StoreBytesPortable(5, frameSsa, aOff, z0b, MlirValKind.I64)
                setPc 5 (stIdx + 1)
                w.WriteAscii("        }\n")
            | 5 -> // WhileHead(condLoc, yCond, yExpr, preS, preC, postS, postC, postPc, afterPc)
                let struct (cS, cK) = this.EmitExpr(baseId + sA.[stIdx], 4, 0)
                let c1 = this.Coerce(4, cS, cK, MlirValKind.I1)
                w.WriteAscii("        scf.if "); w.WriteSsa(c1); w.WriteAscii(" {\n")
                for j = 0 to sE.[stIdx] - 1 do
                    this.EmitExpr(baseId + auxStmts.[sD.[stIdx] + j], 5, 0) |> ignore
                if sB.[stIdx] >= 0 && sC.[stIdx] >= 0 then
                    let g1 = emitCondYieldChain 5 sB.[stIdx]
                    w.WriteAscii("          scf.if "); w.WriteSsa(g1); w.WriteAscii(" {\n")
                    let struct (yS, yK) = this.EmitExpr(baseId + sC.[stIdx], 6, 0)
                    let bits = this.EmitToBits64(6, yS, yK)
                    this.StoreBytesPortable(6, frameSsa, 8, bits, MlirValKind.I64)
                    setPc 6 sH.[stIdx]
                    markYielded 6
                    w.WriteAscii("          } else {\n")
                    for j = 0 to sG.[stIdx] - 1 do
                        this.EmitExpr(baseId + auxStmts.[sF.[stIdx] + j], 6, 0) |> ignore
                    w.WriteAscii("          }\n")
                elif sC.[stIdx] >= 0 then
                    let struct (yS, yK) = this.EmitExpr(baseId + sC.[stIdx], 5, 0)
                    let bits = this.EmitToBits64(5, yS, yK)
                    this.StoreBytesPortable(5, frameSsa, 8, bits, MlirValKind.I64)
                    setPc 5 sH.[stIdx]
                    markYielded 5
                else
                    for j = 0 to sG.[stIdx] - 1 do
                        this.EmitExpr(baseId + auxStmts.[sF.[stIdx] + j], 5, 0) |> ignore
                w.WriteAscii("        } else {\n")
                setPc 5 sI.[stIdx]
                w.WriteAscii("        }\n")
            | 6 -> // WhilePost(postS, postC, headPc)
                for j = 0 to sB.[stIdx] - 1 do
                    this.EmitExpr(baseId + auxStmts.[sA.[stIdx] + j], 4, 0) |> ignore
                setPc 4 sC.[stIdx]
            | 7 -> // ForInit(loLoc, hiLoc, ivSlot, hiSlot, loopPc)
                let struct (loS, loK) = this.EmitExpr(baseId + sA.[stIdx], 4, 0)
                let struct (hiS, hiK) = this.EmitExpr(baseId + sB.[stIdx], 4, 0)
                let loV = this.Coerce(4, loS, loK, MlirValKind.I64)
                let hiV = this.Coerce(4, hiS, hiK, MlirValKind.I64)
                this.StoreBytesPortable(4, frameSsa, 16 + sC.[stIdx] * 8, loV, MlirValKind.I64)
                this.StoreBytesPortable(4, frameSsa, 16 + sD.[stIdx] * 8, hiV, MlirValKind.I64)
                setPc 4 sE.[stIdx]
            | 8 -> // ForBody(patLoc, ivSlot, hiSlot, yCond, yExpr, preS, preC, postPc, afterPc)
                let ivOff = 16 + sB.[stIdx] * 8
                let hiOff = 16 + sC.[stIdx] * 8
                let curIv = this.LoadBytesPortable(4, frameSsa, ivOff, MlirValKind.I64)
                let hiVal = this.LoadBytesPortable(4, frameSsa, hiOff, MlirValKind.I64)
                let inRange = this.FreshSsa()
                w.WriteAscii("        "); w.WriteSsa(inRange); w.WriteAscii(" = arith.cmpi sle, "); w.WriteSsa(curIv); w.WriteAscii(", "); w.WriteSsa(hiVal); w.WriteAscii(" : i64\n")
                w.WriteAscii("        scf.if "); w.WriteSsa(inRange); w.WriteAscii(" {\n")
                let c1 = this.FreshSsa()
                w.WriteAscii("          "); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : i64\n")
                let nextIv = this.FreshSsa()
                w.WriteAscii("          "); w.WriteSsa(nextIv); w.WriteAscii(" = arith.addi "); w.WriteSsa(curIv); w.WriteAscii(", "); w.WriteSsa(c1); w.WriteAscii(" : i64\n")
                this.StoreBytesPortable(5, frameSsa, ivOff, nextIv, MlirValKind.I64)
                let ivBound = this.Coerce(5, curIv, MlirValKind.I64, regKind)
                this.BindPatternToSsa(f, sA.[stIdx], ivBound, regKind, 0uy)
                for j = 0 to sG.[stIdx] - 1 do
                    this.EmitExpr(baseId + auxStmts.[sF.[stIdx] + j], 5, 0) |> ignore
                if sD.[stIdx] >= 0 && sE.[stIdx] >= 0 then
                    let g1 = emitCondYieldChain 5 sD.[stIdx]
                    w.WriteAscii("          scf.if "); w.WriteSsa(g1); w.WriteAscii(" {\n")
                    let struct (yS, yK) = this.EmitExpr(baseId + sE.[stIdx], 6, 0)
                    let bits = this.EmitToBits64(6, yS, yK)
                    this.StoreBytesPortable(6, frameSsa, 8, bits, MlirValKind.I64)
                    setPc 6 sH.[stIdx]
                    markYielded 6
                    w.WriteAscii("          } else {\n")
                    setPc 6 sH.[stIdx]
                    w.WriteAscii("          }\n")
                elif sE.[stIdx] >= 0 then
                    let struct (yS, yK) = this.EmitExpr(baseId + sE.[stIdx], 5, 0)
                    let bits = this.EmitToBits64(5, yS, yK)
                    this.StoreBytesPortable(5, frameSsa, 8, bits, MlirValKind.I64)
                    setPc 5 sH.[stIdx]
                    markYielded 5
                else
                    setPc 5 sH.[stIdx]
                w.WriteAscii("        } else {\n")
                setPc 5 sI.[stIdx]
                w.WriteAscii("        }\n")
            | _ -> ()
            saveLocals 4
            w.WriteAscii("        scf.yield\n")
            w.WriteAscii("      }\n")
        w.WriteAscii("      default {\n")
        setPc 4 -1
        markExhausted 4
        w.WriteAscii("        scf.yield\n")
        w.WriteAscii("      }\n")
        w.WriteAscii("      scf.yield\n")
        w.WriteAscii("    }\n")
        let finalY = this.FreshSsa()
        w.WriteAscii("    "); w.WriteSsa(finalY); w.WriteAscii(" = memref.load "); w.WriteSsa(yieldSlot); w.WriteAscii("[] : memref<i1>\n")
        w.WriteAscii("    func.return "); w.WriteSsa(finalY); w.WriteAscii(" : i1\n")
        w.WriteAscii("  }\n")
        emittedFns <- emittedFns + 1

    /// Execute complete direct postorder MLIR emission into `ws.Writer`.
    member this.EmitModule() : MlirEmitStats =
        w.Reset()
        ws.UnsupportedDiagnostics.Clear()
        ws.ExternLibraries.Clear()
        if sn = 0 then
            w.WriteAscii("module {\n}\n")
            MlirEmitStats(w.Length, 0, 0, 0, false)
        else
            ws.EnsureNodes(sn)
            ws.FnParamKindsCount <- 0
            ws.LiftedCapCount <- 0
            ws.RecordFieldDefCount <- 0
            ws.UnionCaseDefCount <- 0
            Array.Fill(ws.DefSsa, -1, 0, sn)
            Array.Fill(ws.DefTypeOverride, -1, 0, sn)
            Array.Fill(ws.DefRetKindOverride, 255uy, 0, sn)
            Array.Clear(ws.DefIsSlot, 0, sn)
            Array.Clear(ws.FnIsTop, 0, sn)
            Array.Fill(ws.MatchPlanByNode, -1, 0, sn)
            Array.Fill(ws.CollOpByNode, -1, 0, sn)
            Array.Clear(ws.LocalFnCapCount, 0, sn)
            Array.Clear(ws.ClosureIdByNode, 0, sn)
            Array.Clear(ws.LazyIdByNode, 0, sn)
            Array.Clear(ws.SeqIdByNode, 0, sn)
            Array.Clear(ws.NodeRefCount, 0, sn)
            Array.Clear(ws.NodeIsCapturedMut, 0, sn)

            for pi = 0 to rev.Decisions.PlanCount - 1 do
                let mn = rev.Decisions.Plans.[pi].MatchNodeId
                if mn >= 0 && mn < sn then ws.MatchPlanByNode.[mn] <- pi
            for oi = 0 to rev.Regions.OpCount - 1 do
                let snId = rev.Regions.Ops.[oi].SiteNodeId
                if snId >= 0 && snId < sn then ws.CollOpByNode.[snId] <- oi

            // Pre-scan reference counts, stdout usage, record fields, union cases, and top-level bindings!
            for g = 0 to sn - 1 do
                let rt = rev.RefTarget.[g]
                if rt >= 0 && rt < sn then ws.NodeRefCount.[rt] <- ws.NodeRefCount.[rt] + 1
                let nk = rev.NodeKind.[g]
                if nk = NodeKind.RecordField then
                    ws.EnsureRecordFields(ws.RecordFieldDefCount + 1)
                    ws.RecordFieldDefNodes.[ws.RecordFieldDefCount] <- g
                    ws.RecordFieldDefCount <- ws.RecordFieldDefCount + 1
                elif nk = NodeKind.UnionCase then
                    ws.EnsureUnionCases(ws.UnionCaseDefCount + 1)
                    ws.UnionCaseDefNodes.[ws.UnionCaseDefCount] <- g
                    ws.UnionCaseDefCount <- ws.UnionCaseDefCount + 1
                elif (not usesStdout || not usesStderr) && (nk = NodeKind.ExprDotGet || nk = NodeKind.ExprLongIdent || nk = NodeKind.ExprIdent) then
                    let f = int rev.NodeFile.[g]
                    let sk = this.ClassifyStdoutCallee(&arenas.[f], rev.SyntaxOrigin.[g])
                    if sk = 1 || sk = 2 then usesStdout <- true
                    elif sk = 3 || sk = 4 then usesStderr <- true

            // Ensure any top-level function referenced by `FnPtr.ofFunction fn` AND any top-level 0-arg module startup initializer (including unreferenced ones like `16g_SequenceStartup`) are marked reachable!
            // Also index Farscape sibling `<binding>Descriptor : Expr<FunctionDescriptor>` quotations and `FnPtr.fromSymbol` / `FnPtr.ofFunction` bindings!
            for g = 0 to sn - 1 do
                if rev.NodeKind.[g] = NodeKind.ExprApp then
                    let f = int rev.NodeFile.[g]
                    let a = arenas.[f]
                    let nd = a.Nodes.[rev.SyntaxOrigin.[g]]
                    if this.ClassifyQualifiedCall(&arenas.[f], nd.Left) = 57 && nd.Right >= 0 && nd.Right < a.NodeCount then
                        let tgt = rev.RefTarget.[rev.FileNodeBases.[f] + nd.Right]
                        if tgt >= 0 && tgt < sn then
                            Bitset.set rev.Reachable tgt
                            fnPtrTargetSet.Add(tgt) |> ignore
                elif rev.NodeKind.[g] = NodeKind.Binding then
                    let p = rev.Parent.[g]
                    if p >= 0 && p < sn && rev.NodeKind.[p] = NodeKind.LetDecl then
                        let f = int rev.NodeFile.[g]
                        let a = arenas.[f]
                        let bn = a.Nodes.[rev.SyntaxOrigin.[g]]
                        if bn.Right >= 2 then
                            let headPat = a.Extra.[bn.Left]
                            let rhsLocal = a.Extra.[bn.Left + 1]
                            let isMut = (byte ((bn.Header >>> 8) &&& 0xFF) &&& 2uy) <> 0uy
                            let isFunc =
                                headPat >= 0 && headPat < a.NodeCount &&
                                (let pn = a.Nodes.[headPat]
                                 byte (pn.Header &&& 0xFF) = NodeKind.PatLongIdent &&
                                 (let fl = byte ((pn.Header >>> 8) &&& 0xFF) in fl = 1uy || fl = 2uy) &&
                                 pn.Right >= 2)
                            // Index sibling Farscape descriptor quotations (even if unreachable!)
                            let nameSp = this.ExtractBindingNameSpan(g)
                            if nameSp.Length > 0 then
                                let nm = System.Text.Encoding.UTF8.GetString(nameSp)
                                bindingByShortKey.[$"f:{f}:{nm}"] <- g
                                if not isFunc then
                                    if nm.EndsWith("Descriptor", StringComparison.Ordinal) && nm.Length > 10 then
                                        match tryParseFunctionDescriptor &arenas.[f] rhsLocal g with
                                        | Some descRes ->
                                            let baseNm = nm.Substring(0, nm.Length - 10)
                                            externDescByKey.[$"f:{f}:{baseNm}"] <- descRes
                                        | None -> ()
                                    match tryParseCallbackInvocationContract &arenas.[f] rhsLocal g with
                                    | Some (Ok cc) ->
                                        callbackContractByName.[nm] <- cc
                                        callbackContractBySlot.[$"f:{f}:{shortBindingName cc.Binding}:{cc.Parameter}"] <- cc
                                    | _ -> ()
                                    match tryParseReadOnlyBufferDescriptor &arenas.[f] rhsLocal g with
                                    | Some (Ok rb) ->
                                        readOnlyBufBySlot.[$"f:{f}:{shortBindingName rb.Binding}:{rb.Parameter}"] <- rb
                                    | _ -> ()
                                    match tryParseBorrowedResultViewDescriptor &arenas.[f] rhsLocal g with
                                    | Some (Ok br) ->
                                        borrowedResultByBinding.[$"f:{f}:{shortBindingName br.Binding}"] <- br
                                    | _ -> ()
                            // Index `let sym_ptr = FnPtr.fromSymbol<'F> "c_sym"` and `let cb = FnPtr.ofFunction topFn`
                            if not isFunc && rhsLocal >= 0 && rhsLocal < a.NodeCount then
                                let mutable rCur = rhsLocal
                                while rCur >= 0 && rCur < a.NodeCount && byte (a.Nodes.[rCur].Header &&& 0xFF) = NodeKind.ExprParen && a.Nodes.[rCur].Left >= 0 do
                                    rCur <- a.Nodes.[rCur].Left
                                if rCur >= 0 && rCur < a.NodeCount && byte (a.Nodes.[rCur].Header &&& 0xFF) = NodeKind.ExprApp then
                                    let rn = a.Nodes.[rCur]
                                    let rq = this.ClassifyQualifiedCall(&arenas.[f], rn.Left)
                                    if rq = 58 && rn.Right >= 0 && rn.Right < a.NodeCount then
                                        let snNode = a.Nodes.[rn.Right]
                                        if byte (snNode.Header &&& 0xFF) = NodeKind.ExprConst && snNode.Token >= 0 && snNode.Token < a.TokenCount then
                                            let s = System.Text.Encoding.UTF8.GetString(a.TokenSpan(snNode.Token))
                                            if s.Length >= 2 && s.[0] = '"' && s.[s.Length - 1] = '"' then
                                                fnPtrSymByBinding.[g] <- s.Substring(1, s.Length - 2)
                                    elif rq = 57 && rn.Right >= 0 && rn.Right < a.NodeCount then
                                        let tgt = rev.RefTarget.[rev.FileNodeBases.[f] + rn.Right]
                                        if tgt >= 0 && tgt < sn then
                                            fnPtrTargetByBinding.[g] <- tgt
                                            fnPtrTargetSet.Add(tgt) |> ignore
                                            Bitset.set rev.Reachable tgt
                            if not isFunc && not isMut && rhsLocal >= 0 && rhsLocal < a.NodeCount then
                                let rk = byte (a.Nodes.[rhsLocal].Header &&& 0xFF)
                                if rk = NodeKind.ExprSeq || rk = NodeKind.ExprCompExpr then
                                    Bitset.set rev.Reachable g
                                    // Also mark descendants of this startup binding reachable so any functions/lambdas/seqs inside it are emitted!
                                    let fStart = rev.FileNodeBases.[f]
                                    let mutable u = g - 1
                                    while u >= fStart && this.IsDescendantOf(u, g) do
                                        Bitset.set rev.Reachable u
                                        let rt = rev.RefTarget.[u]
                                        if rt >= 0 && rt < sn then Bitset.set rev.Reachable rt
                                        u <- u - 1

            // Project pure-Clef `PhgBoundaryStore` (`rev.Boundaries`) directly into the extern/callback/buffer/borrowed
            // lowering tables (authoritative primary source; legacy quotation entries only override until Milestone 7).
            let bnd = rev.Boundaries
            let carrierToAbiType (tag: byte) (aux: int) : AbiTypeKind =
                match tag with
                | BoundaryCarrierTag.Sint  -> AbiTypeKind.SignedInt (widthTagBits aux)
                | BoundaryCarrierTag.Uint  -> AbiTypeKind.UnsignedInt (widthTagBits aux)
                | BoundaryCarrierTag.Float -> AbiTypeKind.Float (widthTagBits aux)
                | BoundaryCarrierTag.Bool  -> AbiTypeKind.Bool
                | BoundaryCarrierTag.Void  -> AbiTypeKind.Void
                | BoundaryCarrierTag.FnEntry -> AbiTypeKind.Entry $"__phg_cb_{aux}"
                | BoundaryCarrierTag.Struct ->
                    let sz = if aux >= 0 && aux < bnd.StructCount then bnd.Structs.[aux].Size else 8
                    AbiTypeKind.StructByValue (aux, sz)
                | _ -> AbiTypeKind.Pointer 64
            for extId = 0 to bnd.ExternCount - 1 do
                let ex = bnd.Externs.[extId]
                let bG = ex.BindingNodeG
                if bG >= 0 && bG < sn then
                    let f = int rev.NodeFile.[bG]
                    let nameSp = this.ExtractBindingNameSpan(bG)
                    if nameSp.Length > 0 then
                        let bNm = System.Text.Encoding.UTF8.GetString(nameSp)
                        let key = $"f:{f}:{bNm}"
                        if not (externDescByKey.ContainsKey(key)) then
                            let pArr = Array.zeroCreate<AbiParam> ex.ParamCount
                            for j = 0 to ex.ParamCount - 1 do
                                let p = bnd.Params.[ex.ParamStart + j]
                                let aTy = carrierToAbiType p.CarrierTag p.WidthOrAux
                                let aPass =
                                    match p.RoleTag with
                                    | BoundaryRoleTag.FixedConst -> AbiPassBy.FixedEntrySentinel ($"fixed_{j}", p.FixedValue)
                                    | BoundaryRoleTag.ByRef ->
                                        if p.AccessTag = BoundaryAccessTag.ReadOnly then AbiPassBy.ReadOnlyReference
                                        elif p.AccessTag = BoundaryAccessTag.WriteOnly then AbiPassBy.WriteOnlyReference
                                        else AbiPassBy.Reference
                                    | _ -> AbiPassBy.Value
                                pArr.[j] <- AbiParam($"p{j}", aTy, aPass)
                                if p.CarrierTag = BoundaryCarrierTag.FnEntry && p.WidthOrAux >= 0 && p.WidthOrAux < bnd.CallbackCount then
                                    let cbSig = bnd.Callbacks.[p.WidthOrAux]
                                    let cbParams = Array.zeroCreate<AbiParam> cbSig.ParamCount
                                    for k = 0 to cbSig.ParamCount - 1 do
                                        let cTag = bnd.CbParamCarriers.[cbSig.ParamStart + k]
                                        let cAux = bnd.CbParamAux.[cbSig.ParamStart + k]
                                        cbParams.[k] <- AbiParam($"cb{k}", carrierToAbiType cTag cAux, AbiPassBy.Value)
                                    let cbRet = carrierToAbiType cbSig.RetCarrierTag cbSig.RetWidthOrAux
                                    let cc : FarscapeCallbackContract = {
                                        Binding = bNm
                                        Parameter = j
                                        Parameters = cbParams
                                        ReturnType = cbRet
                                        CallingConvention = "CDecl"
                                        DescriptorNodeG = bG
                                    }
                                    let slotKey = $"{key}:{j}"
                                    if not (callbackContractBySlot.ContainsKey(slotKey)) then
                                        callbackContractBySlot.[slotKey] <- cc
                                    callbackContractByName.[$"__phg_cb_{p.WidthOrAux}"] <- cc
                                if p.ExtentTag = BoundaryExtentTag.CountedByParam then
                                    let slotKey = $"{key}:{j}"
                                    if not (readOnlyBufBySlot.ContainsKey(slotKey)) then
                                        readOnlyBufBySlot.[slotKey] <- {
                                            Binding = bNm
                                            Parameter = j
                                            Extent = ReadOnlyBufferExtentKind.ExplicitCount p.ExtentAux
                                            IsUtf8Text = false
                                            DescriptorNodeG = bG
                                        }
                            let retAbi = carrierToAbiType ex.RetCarrierTag ex.RetWidthOrAux
                            let ownStr =
                                match ex.RetLifetimeTag with
                                | BoundaryLifetimeTag.OwnedReturn -> "CallerOwns"
                                | BoundaryLifetimeTag.BorrowedFrom -> "Borrowed"
                                | _ -> "Undeclared"
                            let desc : FarscapeFunctionDesc = {
                                CName = ex.CName
                                Parameters = pArr
                                ReturnType = retAbi
                                CallingConvention = "CDecl"
                                OwnershipTransfer = ownStr
                                DescriptorNodeG = bG
                            }
                            externDescByKey.[key] <- Ok desc
                            if ex.RetLifetimeTag = BoundaryLifetimeTag.BorrowedFrom && not (borrowedResultByBinding.ContainsKey(key)) then
                                let extKind =
                                    if ex.RetExtentTag = BoundaryExtentTag.CompanionFn && ex.RetExtentAux >= 0 && ex.RetExtentAux < bnd.ExternCount then
                                        let compExt = bnd.Externs.[ex.RetExtentAux]
                                        let compNm =
                                            if compExt.BindingNodeG >= 0 && compExt.BindingNodeG < sn then
                                                System.Text.Encoding.UTF8.GetString(this.ExtractBindingNameSpan(compExt.BindingNodeG))
                                            else compExt.CName
                                        let caOrds = Array.zeroCreate<int> ex.RetCompanionArgCount
                                        for k = 0 to ex.RetCompanionArgCount - 1 do
                                            caOrds.[k] <- bnd.CompanionArgs.[ex.RetCompanionArgStart + k]
                                        if compExt.BindingNodeG >= 0 && compExt.BindingNodeG < sn && Bitset.test rev.Reachable bG then
                                            Bitset.set rev.Reachable compExt.BindingNodeG
                                        BorrowedCompanionCall (compNm, caOrds)
                                    else BorrowedNulTerminated
                                borrowedResultByBinding.[key] <- {
                                    Binding = bNm
                                    IsUtf8Text = false
                                    Extent = extKind
                                    Owner = ex.RetOwnerOrReleaseExt
                                    DescriptorNodeG = bG
                                }

            // Mark any `BorrowedCompanionCall` companion bindings reachable if their owner binding is reachable!
            for kv in borrowedResultByBinding do
                match bindingByShortKey.TryGetValue(kv.Key) with
                | true, ownerG when Bitset.test rev.Reachable ownerG ->
                    match kv.Value.Extent with
                    | BorrowedCompanionCall (compBind, _) ->
                        let compShort = shortBindingName compBind
                        let f = int rev.NodeFile.[ownerG]
                        match bindingByShortKey.TryGetValue($"f:{f}:{compShort}") with
                        | true, compG -> Bitset.set rev.Reachable compG
                        | false, _ -> ()
                    | BorrowedNulTerminated -> ()
                | _ -> ()

            // Pass 1a: Collect reachable top-level `Binding` functions, values, and module-level mutable globals!
            // Guaranteed closed under calls by `PhgInvariants.reachable_closure_emission_closed`!
            for g = 0 to sn - 1 do
                if rev.NodeKind.[g] = NodeKind.Binding && Bitset.test rev.Reachable g then
                    let p = rev.Parent.[g]
                    if p >= 0 && p < sn && rev.NodeKind.[p] = NodeKind.LetDecl then
                        let f = int rev.NodeFile.[g]
                        let a = arenas.[f]
                        let bn = a.Nodes.[rev.SyntaxOrigin.[g]]
                        if bn.Right >= 2 && not (isDescriptorQuoteBinding &arenas.[f] ts &rev g) then
                            let headPat = a.Extra.[bn.Left]
                            let rhsLocal = a.Extra.[bn.Left + 1]
                            let isMut = (byte ((bn.Header >>> 8) &&& 0xFF) &&& 2uy) <> 0uy
                            let isFunc =
                                headPat >= 0 && headPat < a.NodeCount &&
                                (let pn = a.Nodes.[headPat]
                                 byte (pn.Header &&& 0xFF) = NodeKind.PatLongIdent &&
                                 (let fl = byte ((pn.Header >>> 8) &&& 0xFF) in fl = 1uy || fl = 2uy) &&
                                 pn.Right >= 2)
                            let pCount = if isFunc then a.Nodes.[headPat].Right - 1 else 0
                            let pStart = ws.FnParamKindsCount
                            ws.EnsureParamKinds(pStart + pCount)
                            if isFunc then
                                let pn = a.Nodes.[headPat]
                                let baseId = rev.FileNodeBases.[f]
                                for j = 0 to pCount - 1 do
                                    let pLocal = a.Extra.[pn.Left + 1 + j]
                                    ws.FnParamKinds.[pStart + j] <- classifyNodeMlirKind rev ts regBits (baseId + pLocal)
                                ws.FnParamKindsCount <- pStart + pCount
                            let mutable retTy = ts.Find(rev.NodeType.[g])
                            for _ = 1 to pCount do
                                if ts.Kinds.[retTy] = PhgTypeKind.Fun then retTy <- ts.Find(ts.Data1.[retTy])
                            let mutable retK =
                                let settledK = classifyNodeMlirKind rev ts regBits g
                                if (rev.SelectedFlags.[g] &&& (PhgNumericFlags.Settled ||| PhgNumericFlags.ElemSettled)) <> 0uy then settledK
                                else classifyPhgType ts regBits retTy
                            if rhsLocal >= 0 && rhsLocal < a.NodeCount then
                                let rk = byte (a.Nodes.[rhsLocal].Header &&& 0xFF)
                                if rk = NodeKind.ExprLazy || rk = NodeKind.ExprCompExpr || rk = NodeKind.ExprLambda || rk = NodeKind.ExprMatchLambda || rk = NodeKind.ExprInterpString || rk = NodeKind.ExprList || rk = NodeKind.ExprListComp then
                                    retK <- MlirValKind.MemRefI8
                                elif rk = NodeKind.ExprApp || rk = NodeKind.ExprInfix || rk = NodeKind.ExprLetOrUse || rk = NodeKind.ExprSeq then
                                    // Unwrap let/seq/pipeline/application head to detect `Seq.*`/`Option.*`/`Result.*` OR helper calls returning `MemRefI8`!
                                    let mutable hc = rhsLocal
                                    let mutable steps = 0
                                    while hc >= 0 && hc < a.NodeCount && steps < 16 do
                                        let hk = byte (a.Nodes.[hc].Header &&& 0xFF)
                                        if hk = NodeKind.ExprApp then hc <- a.Nodes.[hc].Left
                                        elif hk = NodeKind.ExprInfix && PhgIntrinsicTag.opOf rev.IntrinsicTag.[rev.FileNodeBases.[f] + hc] = PhgIntrinsicOp.Pipe then
                                            hc <- a.Nodes.[hc].Right
                                        elif hk = NodeKind.ExprParen then hc <- a.Nodes.[hc].Left
                                        elif hk = NodeKind.ExprLetOrUse && a.Nodes.[hc].Right >= 1 then hc <- a.Extra.[a.Nodes.[hc].Left + a.Nodes.[hc].Right - 1]
                                        elif hk = NodeKind.ExprSeq then hc <- a.Nodes.[hc].Right
                                        else steps <- 16
                                        steps <- steps + 1
                                    if hc >= 0 && hc < a.NodeCount then
                                        let hck = byte (a.Nodes.[hc].Header &&& 0xFF)
                                        let qh = this.ClassifyQualifiedCall(&arenas.[f], hc)
                                        let hrt = rev.RefTarget.[rev.FileNodeBases.[f] + hc]
                                        if hck = NodeKind.ExprInterpString || hck = NodeKind.ExprRecord || hck = NodeKind.ExprList || hck = NodeKind.ExprListComp ||
                                           (qh >= 60 && qh <= 64) || qh = 69 || qh = 70 || qh = 71 || qh = 72 || qh = 73 || qh = 77 || qh = 8 || qh = 9 || qh = 13 || qh = 14 || qh = 15 || qh = 34 || qh = 35 || qh = 36 ||
                                           qh = 102 || qh = 104 || qh = 105 || qh = 106 || qh = 113 || qh = 114 ||
                                           qh = 121 || qh = 122 || qh = 124 || qh = 125 || qh = 126 ||
                                           qh = 132 || qh = 134 || qh = 135 || qh = 136 || qh = 140 || qh = 145 ||
                                           (hrt >= 0 && hrt < sn && ws.FnIsTop.[hrt] = 1uy && ws.FnRetKind.[hrt] = MlirValKind.MemRefI8) then
                                            retK <- MlirValKind.MemRefI8
                            ws.FnParamStart.[g] <- pStart
                            ws.FnParamCount.[g] <- pCount
                            ws.FnRetKind.[g] <- retK
                            if isMut && pCount = 0 && isScalarKind retK then
                                ws.FnIsTop.[g] <- 2uy
                                ws.EnsureMutGlobals(mutGlobalCount + 1)
                                ws.MutGlobals.[mutGlobalCount] <- g
                                mutGlobalCount <- mutGlobalCount + 1
                            else
                                ws.FnIsTop.[g] <- 1uy
                                ws.EnsureTopFuncs(topFuncCount + 1)
                                ws.TopFuncs.[topFuncCount] <- g
                                topFuncCount <- topFuncCount + 1

                            let sp = this.ExtractBindingNameSpan(g)
                            let attrsId = if bn.Right >= 4 then a.Extra.[bn.Left + 3] else -1
                            let isEp = hasEntryPointAttr &arenas.[f] attrsId
                            if isEp || (entryBindingG < 0 && spanEq sp "main") then
                                entryBindingG <- g

            // Pass 1b: Collect lifted local functions, closures (`ExprLambda`), `ExprLazy` thunks, & `ExprCompExpr` sequences!
            for g = 0 to sn - 1 do
                if Bitset.test rev.Reachable g then
                    let nk = rev.NodeKind.[g]
                    if nk = NodeKind.Binding && ws.FnIsTop.[g] = 0uy then
                        let p = rev.Parent.[g]
                        if p >= 0 && p < sn && rev.NodeKind.[p] = NodeKind.ExprLetOrUse then
                            let f = int rev.NodeFile.[g]
                            let a = arenas.[f]
                            let bn = a.Nodes.[rev.SyntaxOrigin.[g]]
                            if bn.Right >= 2 then
                                let headPat = a.Extra.[bn.Left]
                                let rhsLocal = a.Extra.[bn.Left + 1]
                                if headPat >= 0 && headPat < a.NodeCount then
                                    let pn = a.Nodes.[headPat]
                                    if byte (pn.Header &&& 0xFF) = NodeKind.PatLongIdent &&
                                       (let fl = byte ((pn.Header >>> 8) &&& 0xFF) in fl = 1uy || fl = 2uy) &&
                                       pn.Right >= 2 then
                                        let pCount = pn.Right - 1
                                        let pStart = ws.FnParamKindsCount
                                        ws.EnsureParamKinds(pStart + pCount)
                                        let baseId = rev.FileNodeBases.[f]
                                        for j = 0 to pCount - 1 do
                                            let pLocal = a.Extra.[pn.Left + 1 + j]
                                            ws.FnParamKinds.[pStart + j] <- classifyNodeMlirKind rev ts regBits (baseId + pLocal)
                                        ws.FnParamKindsCount <- pStart + pCount
                                        let mutable retTy = ts.Find(rev.NodeType.[g])
                                        for _ = 1 to pCount do
                                            if ts.Kinds.[retTy] = PhgTypeKind.Fun then retTy <- ts.Find(ts.Data1.[retTy])
                                        let mutable retK =
                                            let settledK = classifyNodeMlirKind rev ts regBits g
                                            if (rev.SelectedFlags.[g] &&& (PhgNumericFlags.Settled ||| PhgNumericFlags.ElemSettled)) <> 0uy then settledK
                                            else classifyPhgType ts regBits retTy
                                        if rhsLocal >= 0 && rhsLocal < a.NodeCount then
                                            let rk = byte (a.Nodes.[rhsLocal].Header &&& 0xFF)
                                            if rk = NodeKind.ExprLambda || rk = NodeKind.ExprLazy || rk = NodeKind.ExprCompExpr then
                                                retK <- MlirValKind.MemRefI8
                                        ws.FnParamStart.[g] <- pStart
                                        ws.FnParamCount.[g] <- pCount
                                        ws.FnRetKind.[g] <- retK
                                        ws.FnIsTop.[g] <- 3uy
                                        ws.EnsureLocalFns(localFnCount + 1)
                                        ws.LocalFnIds.[localFnCount] <- g
                                        localFnCount <- localFnCount + 1
                    elif nk = NodeKind.ExprLambda then
                        let f = int rev.NodeFile.[g]
                        let a = arenas.[f]
                        let ln = a.Nodes.[rev.SyntaxOrigin.[g]]
                        if ln.Right >= 2 then
                            let pCount = ln.Right - 1
                            let pStart = ws.FnParamKindsCount
                            ws.EnsureParamKinds(pStart + pCount)
                            let baseId = rev.FileNodeBases.[f]
                            for j = 0 to pCount - 1 do
                                let pLocal = a.Extra.[ln.Left + j]
                                ws.FnParamKinds.[pStart + j] <- classifyPhgType ts regBits rev.NodeType.[baseId + pLocal]
                            ws.FnParamKindsCount <- pStart + pCount
                            let bodyG = baseId + a.Extra.[ln.Left + pCount]
                            ws.FnParamStart.[g] <- pStart
                            ws.FnParamCount.[g] <- pCount
                            ws.FnRetKind.[g] <- classifyPhgType ts regBits rev.NodeType.[bodyG]
                            ws.EnsureClosures(closureCount + 1)
                            ws.ClosureIds.[closureCount] <- g
                            closureCount <- closureCount + 1
                            ws.ClosureIdByNode.[g] <- closureCount
                    elif nk = NodeKind.ExprMatchLambda then
                        let pStart = ws.FnParamKindsCount
                        ws.EnsureParamKinds(pStart + 1)
                        let fTy = ts.Find(rev.NodeType.[g])
                        let argK, retK =
                            if ts.Kinds.[fTy] = PhgTypeKind.Fun then
                                classifyPhgType ts regBits ts.Data0.[fTy], classifyPhgType ts regBits ts.Data1.[fTy]
                            else MlirValKind.MemRefI8, regKind
                        ws.FnParamKinds.[pStart] <- argK
                        ws.FnParamKindsCount <- pStart + 1
                        ws.FnParamStart.[g] <- pStart
                        ws.FnParamCount.[g] <- 1
                        ws.FnRetKind.[g] <- retK
                        ws.EnsureClosures(closureCount + 1)
                        ws.ClosureIds.[closureCount] <- g
                        closureCount <- closureCount + 1
                        ws.ClosureIdByNode.[g] <- closureCount
                    elif nk = NodeKind.ExprLazy then
                        let f = int rev.NodeFile.[g]
                        let a = arenas.[f]
                        let ln = a.Nodes.[rev.SyntaxOrigin.[g]]
                        let bodyG = rev.FileNodeBases.[f] + ln.Left
                        ws.FnRetKind.[g] <- if bodyG >= 0 && bodyG < sn then classifyPhgType ts regBits rev.NodeType.[bodyG] else regKind
                        ws.EnsureLazys(lazyCount + 1)
                        ws.LazyIds.[lazyCount] <- g
                        lazyCount <- lazyCount + 1
                        ws.LazyIdByNode.[g] <- lazyCount
                    elif nk = NodeKind.ExprCompExpr then
                        let f = int rev.NodeFile.[g]
                        let a = arenas.[f]
                        let cn = a.Nodes.[rev.SyntaxOrigin.[g]]
                        let builderIs (name: string) =
                            cn.Left >= 0 && cn.Left < a.NodeCount &&
                            byte (a.Nodes.[cn.Left].Header &&& 0xFF) = NodeKind.ExprIdent &&
                            a.Nodes.[cn.Left].Token >= 0 && a.Nodes.[cn.Left].Token < a.TokenCount &&
                            spanEq (a.TokenSpan(a.Nodes.[cn.Left].Token)) name
                        if builderIs "incremental" then
                            usesSignals <- true; usesSignalClosures <- true; usesRefBoxing <- true
                            incrCompSet.Add(g) |> ignore
                            let pStart = ws.FnParamKindsCount
                            ws.EnsureParamKinds(pStart + 1)
                            ws.FnParamKinds.[pStart] <- MlirValKind.I32
                            ws.FnParamKindsCount <- pStart + 1
                            ws.FnParamStart.[g] <- pStart
                            ws.FnParamCount.[g] <- 1
                            ws.FnRetKind.[g] <- MlirValKind.I64
                            ws.EnsureClosures(closureCount + 1)
                            ws.ClosureIds.[closureCount] <- g
                            closureCount <- closureCount + 1
                            ws.ClosureIdByNode.[g] <- closureCount
                        elif builderIs "async" then
                            usesAsyncRuntime <- true
                            asyncIds.Add(g)
                            ws.SeqIdByNode.[g] <- -asyncIds.Count
                        else
                            ws.EnsureSeqs(seqCount + 1)
                            ws.SeqIds.[seqCount] <- g
                            seqCount <- seqCount + 1
                            ws.SeqIdByNode.[g] <- seqCount
                    elif nk = NodeKind.ExprDotGet || nk = NodeKind.ExprLongIdent || nk = NodeKind.ExprIdent then
                        let f = int rev.NodeFile.[g]
                        let q = this.ClassifyQualifiedCallDeep(f, rev.SyntaxOrigin.[g])
                        if (q >= 6 && q <= 21) || (q >= 30 && q <= 38) then
                            usedPartialIntrinsics <- usedPartialIntrinsics ||| (1UL <<< q)
                        elif q >= 60 && q <= 70 then
                            usedSeqPartials <- usedSeqPartials ||| (1u <<< (q - 60))
                            usesSeqRuntime <- true
                        let targetDef = rev.RefTarget.[g]
                        if targetDef >= 0 && targetDef < sn && ws.FnIsTop.[targetDef] = 1uy && ws.FnParamCount.[targetDef] > 0 then
                            let mutable curG = g
                            let mutable appliedArgs = 0
                            let mutable pG = rev.Parent.[curG]
                            while pG >= 0 && pG < sn && rev.NodeKind.[pG] = NodeKind.ExprApp do
                                let pf = int rev.NodeFile.[pG]
                                let pa = arenas.[pf]
                                let pn = pa.Nodes.[rev.SyntaxOrigin.[pG]]
                                if rev.FileNodeBases.[pf] + pn.Left = curG then
                                    appliedArgs <- appliedArgs + 1
                                    curG <- pG
                                    pG <- rev.Parent.[curG]
                                else
                                    pG <- -1
                            if appliedArgs < ws.FnParamCount.[targetDef] then
                                escapingTopFuncs.Add(targetDef) |> ignore

            // Pass 1c: Collect outer captures for all lifted entities (also discovers captured local mutables!)
            for i = 0 to localFnCount - 1 do
                let g = ws.LocalFnIds.[i]
                let struct (cs, cc) = this.CollectCaptures(g, false)
                ws.LocalFnCapStart.[g] <- cs; ws.LocalFnCapCount.[g] <- cc
            for i = 0 to closureCount - 1 do
                let g = ws.ClosureIds.[i]
                let struct (cs, cc) = this.CollectCaptures(g, true)
                ws.LocalFnCapStart.[g] <- cs; ws.LocalFnCapCount.[g] <- cc
            for i = 0 to lazyCount - 1 do
                let g = ws.LazyIds.[i]
                let struct (cs, cc) = this.CollectCaptures(g, true)
                ws.LocalFnCapStart.[g] <- cs; ws.LocalFnCapCount.[g] <- cc
            for i = 0 to seqCount - 1 do
                let g = ws.SeqIds.[i]
                let struct (cs, cc) = this.CollectCaptures(g, true)
                ws.LocalFnCapStart.[g] <- cs; ws.LocalFnCapCount.[g] <- cc
            for i = 0 to asyncIds.Count - 1 do
                let g = asyncIds.[i]
                let struct (cs, cc) = this.CollectCaptures(g, true)
                ws.LocalFnCapStart.[g] <- cs; ws.LocalFnCapCount.[g] <- cc

            // Register any captured local mutable bindings into `mutGlobals`!
            for g = 0 to sn - 1 do
                if ws.NodeIsCapturedMut.[g] <> 0uy && rev.NodeKind.[g] = NodeKind.Binding && ws.FnIsTop.[g] = 0uy then
                    let k = classifyPhgType ts regBits rev.NodeType.[g]
                    if isScalarKind k then
                        ws.FnRetKind.[g] <- k
                        ws.EnsureMutGlobals(mutGlobalCount + 1)
                        ws.MutGlobals.[mutGlobalCount] <- g
                        mutGlobalCount <- mutGlobalCount + 1

            // Reify reachable PHG obligation anchors on the module header for two-sided post-flattening verification!
            let obCount = rev.Obligations.Count
            let mutable reachableObCount = 0
            for oi = 0 to obCount - 1 do
                let ob = rev.Obligations.Items.[oi]
                if ob.Kind = PhgObligationKind.DivisorNonZero &&
                   not ob.IsDischarged &&
                   not (isSiteKindSmtDischarged &smtElision ob.SiteNodeId PhgObligationKind.DivisorNonZero) then
                    needsDivGuardSites.Add(ob.SiteNodeId) |> ignore
                if ob.SiteNodeId < 0 || (ob.SiteNodeId < rev.TotalNodeCount && Bitset.test rev.Reachable ob.SiteNodeId) then
                    reachableObCount <- reachableObCount + 1
            if reachableObCount > 0 then
                w.WriteAscii("module attributes {clef.obligations = [")
                let mutable emittedOb = 0
                for oi = 0 to obCount - 1 do
                    let ob = rev.Obligations.Items.[oi]
                    if ob.SiteNodeId < 0 || (ob.SiteNodeId < rev.TotalNodeCount && Bitset.test rev.Reachable ob.SiteNodeId) then
                        if emittedOb > 0 then w.WriteAscii(", ")
                        w.WriteAscii("\"ob_"); w.WriteInt(ob.Id); w.WriteByte('"'B)
                        emittedOb <- emittedOb + 1
                w.WriteAscii("]} {\n")
            else
                w.WriteAscii("module {\n")

            // Optional zero-CRT portable stdout/stderr declarations + newline constant!
            if usesStdout || usesStderr then
                w.WriteAscii("  memref.global \"private\" constant @__phg_nl : memref<1xi8> = dense<[10]>\n")
            if usesStdout then
                w.WriteAscii("  func.func private @__phg_write_stdout(memref<?xi8>, i64) -> i32\n")
            if usesStderr then
                w.WriteAscii("  func.func private @__phg_write_stderr(memref<?xi8>, i64) -> i32\n")

            // Emit module-level & captured local mutable globals (`memref.global "private" @gmut_<g> : memref<1xT> = dense<0>`)
            for mi = 0 to mutGlobalCount - 1 do
                let g = ws.MutGlobals.[mi]
                let gk = ws.FnRetKind.[g]
                w.WriteAscii("  memref.global \"private\" @gmut_"); w.WriteInt(g)
                w.WriteAscii(" : memref<1x"); writeValKind w gk
                if isFloatKind gk then w.WriteAscii("> = dense<0.000000e+00>\n")
                elif gk = MlirValKind.I1 then w.WriteAscii("> = dense<false>\n")
                else w.WriteAscii("> = dense<0>\n")

            let isStartupMemoVal (bG: int) : bool =
                if ws.FnParamCount.[bG] <> 0 || bG = entryBindingG then false
                else
                    let bf = int rev.NodeFile.[bG]
                    let ba = arenas.[bf]
                    let bnd = ba.Nodes.[rev.SyntaxOrigin.[bG]]
                    if bnd.Right < 2 then false
                    else
                        let rL = ba.Extra.[bnd.Left + 1]
                        let attrsId = if bnd.Right >= 4 then ba.Extra.[bnd.Left + 3] else -1
                        if (tryExtractFidelityExternSymbol &arenas.[bf] attrsId).IsSome then false
                        elif this.ClassifyQualifiedCall(&arenas.[bf], rL) > 0 then false
                        elif rL >= 0 && rL < ba.NodeCount then
                            let rk = byte (ba.Nodes.[rL].Header &&& 0xFF)
                            rk <> NodeKind.ExprConst && rk <> NodeKind.ExprBool && rk <> NodeKind.ExprUnit
                        else false

            // Emit once-only startup memoization globals (`@ginit_<bG>` + `@gval64_<bG>`) for 0-arg top-level value initializers!
            for fi = 0 to topFuncCount - 1 do
                let bG = ws.TopFuncs.[fi]
                if isStartupMemoVal bG then
                    w.WriteAscii("  memref.global \"private\" @ginit_"); w.WriteInt(bG); w.WriteAscii(" : memref<1xi8> = dense<0>\n")
                    w.WriteAscii("  memref.global \"private\" @gval64_"); w.WriteInt(bG); w.WriteAscii(" : memref<1xi64> = dense<0>\n")

            // Emit deduplicated static UTF-8 strings from Phase 2 `PhgStringPool` as NUL-terminated `memref.global` (`len + 1`)!
            let strCount = rev.Strings.EntryCount
            for si = 0 to strCount - 1 do
                let sp = rev.Strings.GetSpan(si)
                let gLen = sp.Length + 1
                w.WriteAscii("  memref.global \"private\" constant @str_")
                w.WriteInt(si)
                w.WriteAscii(" : memref<"); w.WriteInt(gLen); w.WriteAscii("xi8> = dense<[")
                for bi = 0 to sp.Length - 1 do
                    w.WriteInt(int sp.[bi])
                    w.WriteAscii(", ")
                w.WriteByte('0'B)
                w.WriteAscii("]>\n")

            // Emit lifted `ExprLambda` closure functions (`@__clos_<lamG>(%env: memref<?xi8>, params...)`)
            for ci = 0 to closureCount - 1 do
                let lamG = ws.ClosureIds.[ci]
                let f = int rev.NodeFile.[lamG]
                let a = arenas.[f]
                let baseId = rev.FileNodeBases.[f]
                let ln = a.Nodes.[rev.SyntaxOrigin.[lamG]]
                let pStart = ws.FnParamStart.[lamG]
                let pCount = ws.FnParamCount.[lamG]
                let retK = ws.FnRetKind.[lamG]
                let capStart = ws.LocalFnCapStart.[lamG]
                let capCnt = ws.LocalFnCapCount.[lamG]
                nextSsa <- 0
                let envSsa = this.FreshSsa()
                w.WriteAscii("  func.func @__clos_"); w.WriteInt(lamG); w.WriteByte('('B)
                w.WriteSsa(envSsa); w.WriteAscii(": memref<?xi8>")
                let isMatchLam = rev.NodeKind.[lamG] = NodeKind.ExprMatchLambda
                let isIncrComp = incrCompSet.Contains(lamG)
                let mutable matchParamSsa = -1
                let mutable matchParamK = MlirValKind.MemRefI8
                for j = 0 to pCount - 1 do
                    let pSsa = this.FreshSsa()
                    let pK = ws.FnParamKinds.[pStart + j]
                    w.WriteAscii(", "); w.WriteSsa(pSsa); w.WriteAscii(": "); writeValKind w pK
                    if isMatchLam then
                        matchParamSsa <- pSsa
                        matchParamK <- pK
                    elif not isIncrComp then
                        this.BindPatternToSsa(f, a.Extra.[ln.Left + j], pSsa, pK, 0uy)
                w.WriteAscii(") -> "); writeValKind w retK; w.WriteAscii(" {\n")
                for mi = 0 to mutGlobalCount - 1 do
                    let mg = ws.MutGlobals.[mi]
                    if ws.NodeIsCapturedMut.[mg] <> 0uy then
                        let mf = int rev.NodeFile.[mg]
                        let mbn = arenas.[mf].Nodes.[rev.SyntaxOrigin.[mg]]
                        if mbn.Right >= 1 then
                            ws.DefSsa.[mg] <- mg; ws.DefKind.[mg] <- ws.FnRetKind.[mg]; ws.DefIsSlot.[mg] <- 2uy
                            this.BindPatternToGlobal(mf, arenas.[mf].Extra.[mbn.Left], mg, ws.FnRetKind.[mg])
                for k2 = 0 to capCnt - 1 do
                    let capDef = ws.LiftedCapDefs.[capStart + k2]
                    let capK = ws.LiftedCapKinds.[capStart + k2]
                    let v = this.LoadBytesPortable(2, envSsa, 8 + k2 * 8, capK)
                    ws.DefSsa.[capDef] <- v; ws.DefKind.[capDef] <- capK; ws.DefIsSlot.[capDef] <- 0uy
                let struct (rhsS, rhsK) =
                    if isMatchLam then
                        this.EmitMatchDecision(f, lamG, ln.Left, -1, matchParamSsa, matchParamK, retK, 2, 0)
                    elif isIncrComp then
                        let prevIncr = inIncrComp
                        inIncrComp <- true
                        let struct (bS, bK) =
                            if ln.Right >= 0 && ln.Right < a.NodeCount then this.EmitExpr(baseId + ln.Right, 2, 0)
                            else struct (this.EmitZeroValue(2, MlirValKind.I64), MlirValKind.I64)
                        inIncrComp <- prevIncr
                        let b64 = this.EmitToBits64(2, bS, bK)
                        struct (b64, MlirValKind.I64)
                    else
                        let bodyG = baseId + a.Extra.[ln.Left + pCount]
                        this.EmitExpr(bodyG, 2, 0)
                let retS = this.Coerce(2, rhsS, rhsK, retK)
                w.WriteAscii("    func.return "); w.WriteSsa(retS); w.WriteAscii(" : "); writeValKind w retK; w.WriteByte('\n'B)
                w.WriteAscii("  }\n")
                emittedFns <- emittedFns + 1

            // Emit lifted local functions (`@__local_<fnG>(caps..., params...)`)
            for li = 0 to localFnCount - 1 do
                let fnG = ws.LocalFnIds.[li]
                let f = int rev.NodeFile.[fnG]
                let a = arenas.[f]
                let baseId = rev.FileNodeBases.[f]
                let bn = a.Nodes.[rev.SyntaxOrigin.[fnG]]
                let headPat = a.Extra.[bn.Left]
                let rhsLocal = a.Extra.[bn.Left + 1]
                let pStart = ws.FnParamStart.[fnG]
                let pCount = ws.FnParamCount.[fnG]
                let retK = ws.FnRetKind.[fnG]
                let capStart = ws.LocalFnCapStart.[fnG]
                let capCnt = ws.LocalFnCapCount.[fnG]
                nextSsa <- 0
                w.WriteAscii("  func.func @__local_"); w.WriteInt(fnG); w.WriteByte('('B)
                for k2 = 0 to capCnt - 1 do
                    if k2 > 0 then w.WriteAscii(", ")
                    let cSsa = this.FreshSsa()
                    let capDef = ws.LiftedCapDefs.[capStart + k2]
                    let capK = ws.LiftedCapKinds.[capStart + k2]
                    w.WriteSsa(cSsa); w.WriteAscii(": "); writeValKind w capK
                    ws.DefSsa.[capDef] <- cSsa; ws.DefKind.[capDef] <- capK; ws.DefIsSlot.[capDef] <- 0uy
                let pn = a.Nodes.[headPat]
                for j = 0 to pCount - 1 do
                    if capCnt + j > 0 then w.WriteAscii(", ")
                    let pSsa = this.FreshSsa()
                    let pK = ws.FnParamKinds.[pStart + j]
                    w.WriteSsa(pSsa); w.WriteAscii(": "); writeValKind w pK
                    this.BindPatternToSsa(f, a.Extra.[pn.Left + 1 + j], pSsa, pK, 0uy)
                w.WriteAscii(") -> "); writeValKind w retK; w.WriteAscii(" {\n")
                for mi = 0 to mutGlobalCount - 1 do
                    let mg = ws.MutGlobals.[mi]
                    if ws.NodeIsCapturedMut.[mg] <> 0uy then
                        let mf = int rev.NodeFile.[mg]
                        let mbn = arenas.[mf].Nodes.[rev.SyntaxOrigin.[mg]]
                        if mbn.Right >= 1 then
                            ws.DefSsa.[mg] <- mg; ws.DefKind.[mg] <- ws.FnRetKind.[mg]; ws.DefIsSlot.[mg] <- 2uy
                            this.BindPatternToGlobal(mf, arenas.[mf].Extra.[mbn.Left], mg, ws.FnRetKind.[mg])
                let struct (rhsS, rhsK) = this.EmitExpr(baseId + rhsLocal, 2, 0)
                let retS = this.CoerceSigned(2, rhsS, rhsK, retK, isUnsignedNode ts rev (baseId + rhsLocal))
                w.WriteAscii("    func.return "); w.WriteSsa(retS); w.WriteAscii(" : "); writeValKind w retK; w.WriteByte('\n'B)
                w.WriteAscii("  }\n")
                emittedFns <- emittedFns + 1

            // Emit lifted `ExprLazy` memoizing force functions (`@__lazy_force_<lazyG>(%frame: memref<?xi8>) -> T`)
            // Grounded by `PhgInvariants.lazy_memo_idempotent`!
            for li = 0 to lazyCount - 1 do
                let lazyG = ws.LazyIds.[li]
                let f = int rev.NodeFile.[lazyG]
                let a = arenas.[f]
                let baseId = rev.FileNodeBases.[f]
                let ln = a.Nodes.[rev.SyntaxOrigin.[lazyG]]
                let retK = ws.FnRetKind.[lazyG]
                let capStart = ws.LocalFnCapStart.[lazyG]
                let capCnt = ws.LocalFnCapCount.[lazyG]
                nextSsa <- 0
                let frameSsa = this.FreshSsa()
                w.WriteAscii("  func.func @__lazy_force_"); w.WriteInt(lazyG); w.WriteByte('('B)
                w.WriteSsa(frameSsa); w.WriteAscii(": memref<?xi8>) -> "); writeValKind w retK; w.WriteAscii(" {\n")
                // Bind any captured local mutable globals so mutations inside `lazy (...)` hit `@gmut_<g>`!
                for mi = 0 to mutGlobalCount - 1 do
                    let mg = ws.MutGlobals.[mi]
                    if ws.NodeIsCapturedMut.[mg] <> 0uy then
                        let mf = int rev.NodeFile.[mg]
                        let mbn = arenas.[mf].Nodes.[rev.SyntaxOrigin.[mg]]
                        if mbn.Right >= 1 then
                            ws.DefSsa.[mg] <- mg; ws.DefKind.[mg] <- ws.FnRetKind.[mg]; ws.DefIsSlot.[mg] <- 2uy
                            this.BindPatternToGlobal(mf, arenas.[mf].Extra.[mbn.Left], mg, ws.FnRetKind.[mg])
                let tag32 = this.LoadBytesPortable(2, frameSsa, 0, MlirValKind.I32)
                let c0 = this.EmitZeroValue(2, MlirValKind.I32)
                let isUnforced = this.FreshSsa()
                w.WriteAscii("    "); w.WriteSsa(isUnforced); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag32); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : i32\n")
                let resS = this.FreshSsa()
                w.WriteAscii("    "); w.WriteSsa(resS); w.WriteAscii(" = scf.if "); w.WriteSsa(isUnforced); w.WriteAscii(" -> ("); writeValKind w retK; w.WriteAscii(") {\n")
                for k2 = 0 to capCnt - 1 do
                    let capDef = ws.LiftedCapDefs.[capStart + k2]
                    let capK = ws.LiftedCapKinds.[capStart + k2]
                    let v = this.LoadBytesPortable(3, frameSsa, 16 + k2 * 8, capK)
                    ws.DefSsa.[capDef] <- v; ws.DefKind.[capDef] <- capK; ws.DefIsSlot.[capDef] <- 0uy
                let struct (bS, bK) = this.EmitExpr(baseId + ln.Left, 3, 0)
                let cv = this.Coerce(3, bS, bK, retK)
                this.StoreBytesPortable(3, frameSsa, 8, cv, retK)
                let c1 = this.FreshSsa()
                w.WriteAscii("      "); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : i32\n")
                this.StoreBytesPortable(3, frameSsa, 0, c1, MlirValKind.I32)
                w.WriteAscii("      scf.yield "); w.WriteSsa(cv); w.WriteAscii(" : "); writeValKind w retK; w.WriteByte('\n'B)
                w.WriteAscii("    } else {\n")
                let cached = this.LoadBytesPortable(3, frameSsa, 8, retK)
                w.WriteAscii("      scf.yield "); w.WriteSsa(cached); w.WriteAscii(" : "); writeValKind w retK; w.WriteByte('\n'B)
                w.WriteAscii("    }\n")
                w.WriteAscii("    func.return "); w.WriteSsa(resS); w.WriteAscii(" : "); writeValKind w retK; w.WriteByte('\n'B)
                w.WriteAscii("  }\n")
                emittedFns <- emittedFns + 1

            // Emit lifted `seq { ... }` state machines (`@__seq_next_<seqG>`)
            for si = 0 to seqCount - 1 do
                this.EmitSeqStateMachine(ws.SeqIds.[si])

            // Emit lifted `async { ... }` delimited-continuation bodies (`@__async_body_<asyncG>(%frame: memref<?xi8>) -> i64`)
            // Multi-cut async chains (`let! x1 = ...; let! x2 = ...; return ...`) lower to a portable `scf.index_switch`
            // over a fixed byte frame (`memref<Exi8>` + `memref.view` at literal offsets) per `spec/dcont-representation.md §5`.
            for ai = 0 to asyncIds.Count - 1 do
                let asyncG = asyncIds.[ai]
                let f = int rev.NodeFile.[asyncG]
                let a = arenas.[f]
                let baseId = rev.FileNodeBases.[f]
                let cn = a.Nodes.[rev.SyntaxOrigin.[asyncG]]
                let capStart = ws.LocalFnCapStart.[asyncG]
                let capCnt = ws.LocalFnCapCount.[asyncG]
                nextSsa <- 0
                let frameSsa = this.FreshSsa()
                w.WriteAscii("  func.func private @__async_body_"); w.WriteInt(asyncG); w.WriteByte('('B)
                w.WriteSsa(frameSsa); w.WriteAscii(": memref<?xi8>) -> i64 {\n")
                for mi = 0 to mutGlobalCount - 1 do
                    let mg = ws.MutGlobals.[mi]
                    if ws.NodeIsCapturedMut.[mg] <> 0uy then
                        let mf = int rev.NodeFile.[mg]
                        let mbn = arenas.[mf].Nodes.[rev.SyntaxOrigin.[mg]]
                        if mbn.Right >= 1 then
                            ws.DefSsa.[mg] <- mg; ws.DefKind.[mg] <- ws.FnRetKind.[mg]; ws.DefIsSlot.[mg] <- 2uy
                            this.BindPatternToGlobal(mf, arenas.[mf].Extra.[mbn.Left], mg, ws.FnRetKind.[mg])
                for k2 = 0 to capCnt - 1 do
                    let capDef = ws.LiftedCapDefs.[capStart + k2]
                    let capK = ws.LiftedCapKinds.[capStart + k2]
                    let v = this.LoadBytesPortable(2, frameSsa, 8 + k2 * 8, capK)
                    ws.DefSsa.[capDef] <- v; ws.DefKind.[capDef] <- capK; ws.DefIsSlot.[capDef] <- 0uy
                // Check if body is a linear multi-cut `let!` chain (`spec/dcont-representation.md §3, §5`)
                let cutBinds = ResizeArray<struct (int * int * int)>(8) // (bG, headPatLoc, rhsLoc)
                let mutable tailLoc = cn.Right
                let mutable walkCuts = true
                while walkCuts && tailLoc >= 0 && tailLoc < a.NodeCount do
                    let tn = a.Nodes.[tailLoc]
                    let tk = byte (tn.Header &&& 0xFF)
                    if tk = NodeKind.ExprLetBang && tn.Right >= 2 then
                        let bCnt = tn.Right - 1
                        let mutable okAll = true
                        for bi = 0 to bCnt - 1 do
                            let bLoc = a.Extra.[tn.Left + bi]
                            if bLoc >= 0 && bLoc < a.NodeCount && byte (a.Nodes.[bLoc].Header &&& 0xFF) = NodeKind.Binding && a.Nodes.[bLoc].Right >= 2 then
                                let bn = a.Nodes.[bLoc]
                                cutBinds.Add(struct (baseId + bLoc, a.Extra.[bn.Left], a.Extra.[bn.Left + 1]))
                            else okAll <- false
                        if okAll then tailLoc <- a.Extra.[tn.Left + tn.Right - 1]
                        else walkCuts <- false
                    else walkCuts <- false
                let retBits =
                    if cutBinds.Count >= 1 && tailLoc >= 0 && tailLoc < a.NodeCount then
                        // Witness multi-cut delimited continuation via `memref<Exi8>` + `memref.view` + `scf.index_switch`!
                        usesAsyncRuntime <- true
                        let nCuts = cutBinds.Count
                        let frameExtent = 8 + nCuts * 8
                        let dframe = this.FreshSsa()
                        w.WriteAscii("    "); w.WriteSsa(dframe); w.WriteAscii(" = memref.alloca() : memref<"); w.WriteInt(frameExtent); w.WriteAscii("xi8>\n")
                        let c0 = this.EmitZeroValue(2, MlirValKind.Index)
                        let z32 = this.EmitZeroValue(2, MlirValKind.I32)
                        let stView0 = this.FreshSsa()
                        w.WriteAscii("    "); w.WriteSsa(stView0); w.WriteAscii(" = memref.view "); w.WriteSsa(dframe); w.WriteByte('['B); w.WriteSsa(c0); w.WriteAscii("][] : memref<"); w.WriteInt(frameExtent); w.WriteAscii("xi8> to memref<i32>\n")
                        w.WriteAscii("    memref.store "); w.WriteSsa(z32); w.WriteAscii(", "); w.WriteSsa(stView0); w.WriteAscii("[] : memref<i32>\n")
                        let resSlot = this.FreshSsa()
                        w.WriteAscii("    "); w.WriteSsa(resSlot); w.WriteAscii(" = memref.alloca() : memref<1xi64>\n")
                        let cNCuts32 = this.FreshSsa()
                        w.WriteAscii("    "); w.WriteSsa(cNCuts32); w.WriteAscii(" = arith.constant "); w.WriteInt(nCuts); w.WriteAscii(" : i32\n")
                        w.WriteAscii("    scf.while : () -> () {\n")
                        let curSt = this.FreshSsa()
                        w.WriteAscii("      "); w.WriteSsa(curSt); w.WriteAscii(" = memref.load "); w.WriteSsa(stView0); w.WriteAscii("[] : memref<i32>\n")
                        let keepGo = this.FreshSsa()
                        w.WriteAscii("      "); w.WriteSsa(keepGo); w.WriteAscii(" = arith.cmpi sle, "); w.WriteSsa(curSt); w.WriteAscii(", "); w.WriteSsa(cNCuts32); w.WriteAscii(" : i32\n")
                        w.WriteAscii("      scf.condition("); w.WriteSsa(keepGo); w.WriteAscii(")\n")
                        w.WriteAscii("    } do {\n")
                        let stNow = this.FreshSsa()
                        w.WriteAscii("      "); w.WriteSsa(stNow); w.WriteAscii(" = memref.load "); w.WriteSsa(stView0); w.WriteAscii("[] : memref<i32>\n")
                        let stIdx = this.Coerce(3, stNow, MlirValKind.I32, MlirValKind.Index)
                        let reloadLiveSlots (ind: int) (upToExclusive: int) =
                            for si = 0 to upToExclusive - 1 do
                                let struct (bG, hpLoc, _) = cutBinds.[si]
                                let offC = this.FreshSsa()
                                w.WriteIndent(ind); w.WriteSsa(offC); w.WriteAscii(" = arith.constant "); w.WriteInt(8 + si * 8); w.WriteAscii(" : index\n")
                                let v64 = this.FreshSsa()
                                w.WriteIndent(ind); w.WriteSsa(v64); w.WriteAscii(" = memref.view "); w.WriteSsa(dframe); w.WriteByte('['B); w.WriteSsa(offC); w.WriteAscii("][] : memref<"); w.WriteInt(frameExtent); w.WriteAscii("xi8> to memref<i64>\n")
                                let rawB = this.FreshSsa()
                                w.WriteIndent(ind); w.WriteSsa(rawB); w.WriteAscii(" = memref.load "); w.WriteSsa(v64); w.WriteAscii("[] : memref<i64>\n")
                                let expK = classifyPhgType ts regBits (ts.Find(rev.NodeType.[bG]))
                                let valS = this.EmitFromBits64(ind, rawB, expK)
                                ws.DefSsa.[bG] <- valS; ws.DefKind.[bG] <- expK; ws.DefIsSlot.[bG] <- 0uy
                                this.BindPatternToSsa(f, hpLoc, valS, expK, 0uy)
                        w.WriteAscii("      scf.index_switch "); w.WriteSsa(stIdx); w.WriteByte('\n'B)
                        for ki = 0 to nCuts - 1 do
                            let struct (_, _, rhsLoc) = cutBinds.[ki]
                            w.WriteAscii("      case "); w.WriteInt(ki); w.WriteAscii(" {\n")
                            reloadLiveSlots 4 ki
                            let struct (rawRhsS, rawRhsK) = this.EmitExpr(baseId + rhsLoc, 4, 0)
                            let compB = this.Coerce(4, rawRhsS, rawRhsK, MlirValKind.MemRefI8)
                            let awBits = this.FreshSsa()
                            w.WriteIndent(4); w.WriteSsa(awBits); w.WriteAscii(" = func.call @__async_run("); w.WriteSsa(compB); w.WriteAscii(") : (memref<?xi8>) -> i64\n")
                            let offK = this.FreshSsa()
                            w.WriteIndent(4); w.WriteSsa(offK); w.WriteAscii(" = arith.constant "); w.WriteInt(8 + ki * 8); w.WriteAscii(" : index\n")
                            let svK = this.FreshSsa()
                            w.WriteIndent(4); w.WriteSsa(svK); w.WriteAscii(" = memref.view "); w.WriteSsa(dframe); w.WriteByte('['B); w.WriteSsa(offK); w.WriteAscii("][] : memref<"); w.WriteInt(frameExtent); w.WriteAscii("xi8> to memref<i64>\n")
                            w.WriteIndent(4); w.WriteAscii("memref.store "); w.WriteSsa(awBits); w.WriteAscii(", "); w.WriteSsa(svK); w.WriteAscii("[] : memref<i64>\n")
                            let nextSt = this.FreshSsa()
                            w.WriteIndent(4); w.WriteSsa(nextSt); w.WriteAscii(" = arith.constant "); w.WriteInt(ki + 1); w.WriteAscii(" : i32\n")
                            w.WriteIndent(4); w.WriteAscii("memref.store "); w.WriteSsa(nextSt); w.WriteAscii(", "); w.WriteSsa(stView0); w.WriteAscii("[] : memref<i32>\n")
                            w.WriteAscii("        scf.yield\n")
                            w.WriteAscii("      }\n")
                        w.WriteAscii("      case "); w.WriteInt(nCuts); w.WriteAscii(" {\n")
                        reloadLiveSlots 4 nCuts
                        let struct (tS, tK) = this.EmitExpr(baseId + tailLoc, 4, 0)
                        let t64 = this.EmitToBits64(4, tS, tK)
                        w.WriteIndent(4); w.WriteAscii("memref.store "); w.WriteSsa(t64); w.WriteAscii(", "); w.WriteSsa(resSlot); w.WriteByte('['B); w.WriteSsa(c0); w.WriteAscii("] : memref<1xi64>\n")
                        let doneSt = this.FreshSsa()
                        w.WriteIndent(4); w.WriteSsa(doneSt); w.WriteAscii(" = arith.constant "); w.WriteInt(nCuts + 1); w.WriteAscii(" : i32\n")
                        w.WriteIndent(4); w.WriteAscii("memref.store "); w.WriteSsa(doneSt); w.WriteAscii(", "); w.WriteSsa(stView0); w.WriteAscii("[] : memref<i32>\n")
                        w.WriteAscii("        scf.yield\n")
                        w.WriteAscii("      }\n")
                        w.WriteAscii("      default {\n")
                        w.WriteAscii("        scf.yield\n")
                        w.WriteAscii("      }\n")
                        w.WriteAscii("      scf.yield\n")
                        w.WriteAscii("    }\n")
                        let outB = this.FreshSsa()
                        w.WriteAscii("    "); w.WriteSsa(outB); w.WriteAscii(" = memref.load "); w.WriteSsa(resSlot); w.WriteByte('['B); w.WriteSsa(c0); w.WriteAscii("] : memref<1xi64>\n")
                        outB
                    elif cn.Right >= 0 && cn.Right < a.NodeCount then
                        let struct (bS, bK) = this.EmitExpr(baseId + cn.Right, 2, 0)
                        this.EmitToBits64(2, bS, bK)
                    else this.EmitZeroValue(2, MlirValKind.I64)
                w.WriteAscii("    func.return "); w.WriteSsa(retBits); w.WriteAscii(" : i64\n")
                w.WriteAscii("  }\n")
                emittedFns <- emittedFns + 1

            // Emit `[<FidelityExtern>]` & `FnPtr.fromSymbol` private extern C declarations before function bodies!
            let externDeclSeen = System.Collections.Generic.HashSet<string>(StringComparer.Ordinal)
            let tryLookupExternDesc (f: int) (bG: int) : Result<FarscapeFunctionDesc, string> option =
                let sp = this.ExtractBindingNameSpan(bG)
                if sp.Length = 0 then None
                else
                    let key = $"f:{f}:{System.Text.Encoding.UTF8.GetString(sp)}"
                    match externDescByKey.TryGetValue(key) with
                    | true, v -> Some v
                    | false, _ -> None

            let getClefParamTypes (bG: int) (pCount: int) : int[] * int =
                let pTys = Array.zeroCreate<int> pCount
                let mutable curTy = ts.Find(rev.NodeType.[bG])
                for j = 0 to pCount - 1 do
                    if ts.Kinds.[curTy] = PhgTypeKind.Fun then
                        pTys.[j] <- ts.Find(ts.Data0.[curTy])
                        curTy <- ts.Find(ts.Data1.[curTy])
                    else
                        pTys.[j] <- PrimType.Unknown
                pTys, curTy

            let tryResolveCallbackContract (f: int) (bG: int) (paramOrd: int) (contractRef: string) : FarscapeCallbackContract option =
                let shortRef = shortBindingName contractRef
                match callbackContractByName.TryGetValue(shortRef) with
                | true, cc -> Some cc
                | false, _ ->
                    let sp = this.ExtractBindingNameSpan(bG)
                    if sp.Length = 0 then None
                    else
                        let key = $"f:{f}:{System.Text.Encoding.UTF8.GetString(sp)}:{paramOrd}"
                        match callbackContractBySlot.TryGetValue(key) with
                        | true, cc -> Some cc
                        | false, _ -> None

            let nullFnIdBySig = System.Collections.Generic.Dictionary<string, int>(StringComparer.Ordinal)
            let nullFnDecls = ResizeArray<struct (int * AbiParam[] * AbiTypeKind)>()
            let cbTrampolines = ResizeArray<struct (string * int * FarscapeCallbackContract)>()
            let cbTrampolineSeen = System.Collections.Generic.HashSet<string>(StringComparer.Ordinal)
            let mutable needsStrlenHelper = false
            let mutable needsViewFromRawHelper = false

            let getOrAddNullFn (cc: FarscapeCallbackContract) : int =
                let k = abiFnSigKey cc.Parameters cc.ReturnType
                match nullFnIdBySig.TryGetValue(k) with
                | true, id -> id
                | false, _ ->
                    let id = nullFnDecls.Count
                    nullFnIdBySig.[k] <- id
                    nullFnDecls.Add(struct (id, cc.Parameters, cc.ReturnType))
                    id

            let candMatchesCallbackArity (candG: int) (ccParamLen: int) : bool =
                let n = ws.FnParamCount.[candG]
                if n = ccParamLen then true
                elif ccParamLen = 0 && n = 1 then
                    let ptys, _ = getClefParamTypes candG 1
                    ts.Kinds.[ptys.[0]] = PhgTypeKind.Unit
                else false

            for fi = 0 to topFuncCount - 1 do
                let bG = ws.TopFuncs.[fi]
                let f = int rev.NodeFile.[bG]
                let a = arenas.[f]
                let bn = a.Nodes.[rev.SyntaxOrigin.[bG]]
                let attrsId = if bn.Right >= 4 then a.Extra.[bn.Left + 3] else -1
                match tryExtractFidelityExtern &arenas.[f] attrsId with
                | Some (struct (extLib, extSym)) ->
                    if extSym <> "malloc" && extSym <> "calloc" && extSym <> "free" then
                        this.RecordExternLibrary(extLib)
                    let pStart = ws.FnParamStart.[bG]
                    let pCount = ws.FnParamCount.[bG]
                    let clefParamTys, retTy = getClefParamTypes bG pCount
                    let descOpt =
                        match tryLookupExternDesc f bG with
                        | Some (Error errMsg) ->
                            this.RecordUnsupported(bG, errMsg)
                            None
                        | Some (Ok desc) ->
                            match validateExternAgainstDescriptor extSym pCount desc with
                            | Error errMsg ->
                                this.RecordUnsupported(bG, errMsg)
                                None
                            | Ok () -> Some desc
                        | None -> None
                    // Register C callback trampolines & null-fn helpers for any `Entry` parameter!
                    match descOpt with
                    | Some desc ->
                        for j = 0 to desc.Parameters.Length - 1 do
                            match desc.Parameters.[j].Type with
                            | AbiTypeKind.Entry cRef ->
                                match tryResolveCallbackContract f bG j cRef with
                                | Some cc ->
                                    getOrAddNullFn cc |> ignore
                                    for cfi = 0 to topFuncCount - 1 do
                                        let candG = ws.TopFuncs.[cfi]
                                        if fnPtrTargetSet.Contains(candG) && candMatchesCallbackArity candG cc.Parameters.Length then
                                            let trampName = $"__farscape_cb_{bG}_{j}_{cfi}"
                                            if cbTrampolineSeen.Add(trampName) then
                                                cbTrampolines.Add(struct (trampName, candG, cc))
                                | None -> ()
                            | _ -> ()
                    | None -> ()
                    // Detect borrowed result views (`option<ReadOnlyView<byte>>` or `option<string>`) -> zero-copy `@__phg_view_from_raw`!
                    let retIsBorrowedView =
                        ts.Kinds.[retTy] = PhgTypeKind.Option &&
                        (let ik = ts.KindOf(ts.Data0.[retTy]) in ik = PhgTypeKind.ReadOnlyView || ik = PhgTypeKind.String)
                    if retIsBorrowedView then
                        needsViewFromRawHelper <- true
                        let bName = System.Text.Encoding.UTF8.GetString(this.ExtractBindingNameSpan(bG))
                        match borrowedResultByBinding.TryGetValue($"f:{f}:{bName}") with
                        | true, { Extent = BorrowedCompanionCall _ } -> ()
                        | _ -> needsStrlenHelper <- true
                    if extSym <> "malloc" && extSym <> "calloc" && extSym <> "free" && externDeclSeen.Add(extSym) then
                        match descOpt with
                        | Some desc ->
                            let extRetIsVoid = desc.ReturnType = AbiTypeKind.Void || ts.Kinds.[retTy] = PhgTypeKind.Unit || ts.Kinds.[retTy] = PhgTypeKind.Void
                            let extRetK = abiTypeToMlirKind desc.ReturnType
                            w.WriteAscii("  func.func private @"); w.WriteAscii(extSym); w.WriteByte('('B)
                            for j = 0 to desc.Parameters.Length - 1 do
                                if j > 0 then w.WriteAscii(", ")
                                let dp = desc.Parameters.[j]
                                match dp.Type with
                                | AbiTypeKind.Entry cRef ->
                                    match tryResolveCallbackContract f bG j cRef with
                                    | Some cc -> writeAbiFnTypeSig w cc.Parameters cc.ReturnType
                                    | None -> writeValKind w MlirValKind.Index
                                | AbiTypeKind.StructByValue (_, sz) when dp.PassBy = AbiPassBy.Value ->
                                    if sz > 8 && sz <= 16 then w.WriteAscii("i64, i64")
                                    else w.WriteAscii("i64")
                                | other ->
                                    match dp.PassBy with
                                    | AbiPassBy.Reference | AbiPassBy.ReadOnlyReference | AbiPassBy.WriteOnlyReference ->
                                        writeValKind w MlirValKind.Index
                                    | _ -> writeValKind w (abiTypeToMlirKind other)
                            if extRetIsVoid then w.WriteAscii(")\n")
                            else
                                match desc.ReturnType with
                                | AbiTypeKind.StructByValue (_, sz) when sz > 8 && sz <= 16 ->
                                    w.WriteAscii(") -> (i64, i64)\n")
                                | _ ->
                                    w.WriteAscii(") -> "); writeValKind w extRetK; w.WriteByte('\n'B)
                        | None ->
                            let extRetIsOption = ts.Kinds.[retTy] = PhgTypeKind.Option
                            let extRetIsUnit = ts.Kinds.[retTy] = PhgTypeKind.Unit || ts.Kinds.[retTy] = PhgTypeKind.Void
                            let extRetK = if extRetIsOption then MlirValKind.Index else ws.FnRetKind.[bG]
                            let isZeroUnit = pCount = 1 && ts.Kinds.[clefParamTys.[0]] = PhgTypeKind.Unit
                            let effCnt = if isZeroUnit then 0 else pCount
                            w.WriteAscii("  func.func private @"); w.WriteAscii(extSym); w.WriteByte('('B)
                            for j = 0 to effCnt - 1 do
                                if j > 0 then w.WriteAscii(", ")
                                let pk = ws.FnParamKinds.[pStart + j]
                                let ptk = ts.Kinds.[clefParamTys.[j]]
                                let abiK =
                                    if ptk = PhgTypeKind.Option || ptk = PhgTypeKind.String || ptk = PhgTypeKind.CHandle || ptk = PhgTypeKind.FnPtr || pk >= MlirValKind.MemRefI8 then
                                        MlirValKind.Index
                                    else pk
                                writeValKind w abiK
                            if extRetIsUnit then w.WriteAscii(")\n")
                            else w.WriteAscii(") -> "); writeValKind w extRetK; w.WriteByte('\n'B)
                | None -> ()

            if needsStrlenHelper && externDeclSeen.Add("strlen") then
                w.WriteAscii("  func.func private @strlen(index) -> i64\n")
            if needsViewFromRawHelper && externDeclSeen.Add("__phg_view_from_raw") then
                w.WriteAscii("  func.func private @__phg_view_from_raw(index, i64) -> memref<?xi8>\n")

            // Emit portable `@__phg_null_fn_<id>() -> (<fnSig>)` helpers for nullable C callback slots (lowered to `ret ptr null` below portable boundary!)
            for ni = 0 to nullFnDecls.Count - 1 do
                let struct (id, cParams, cRet) = nullFnDecls.[ni]
                w.WriteAscii("  func.func private @__phg_null_fn_"); w.WriteInt(id); w.WriteAscii("() -> (")
                writeAbiFnTypeSig w cParams cRet
                w.WriteAscii(")\n")

            // Emit portable C-ABI callback trampolines (`@__farscape_cb_<bG>_<j>_<fi>`)!
            for ti = 0 to cbTrampolines.Count - 1 do
                let struct (trampName, candG, cc) = cbTrampolines.[ti]
                let candPStart = ws.FnParamStart.[candG]
                let candPCount = ws.FnParamCount.[candG]
                let candRetK = ws.FnRetKind.[candG]
                let candParamTys, _ = getClefParamTypes candG candPCount
                let cRetIsVoid = cc.ReturnType = AbiTypeKind.Void
                let cRetK = abiTypeToMlirKind cc.ReturnType
                nextSsa <- 0
                w.WriteAscii("  func.func private @"); w.WriteAscii(trampName); w.WriteByte('('B)
                let cParamSsas = Array.zeroCreate<int> cc.Parameters.Length
                for k = 0 to cc.Parameters.Length - 1 do
                    if k > 0 then w.WriteAscii(", ")
                    let ps = this.FreshSsa()
                    cParamSsas.[k] <- ps
                    w.WriteSsa(ps); w.WriteAscii(": "); writeValKind w (abiTypeToMlirKind cc.Parameters.[k].Type)
                if cRetIsVoid then w.WriteAscii(") {\n")
                else w.WriteAscii(") -> "); writeValKind w cRetK; w.WriteAscii(" {\n")
                let callArgs = Array.zeroCreate<int> candPCount
                for k = 0 to candPCount - 1 do
                    let dstK = ws.FnParamKinds.[candPStart + k]
                    if cc.Parameters.Length = 0 && candPCount = 1 && ts.Kinds.[candParamTys.[0]] = PhgTypeKind.Unit then
                        callArgs.[k] <- this.EmitZeroValue(2, dstK)
                    else
                        let cK = abiTypeToMlirKind cc.Parameters.[k].Type
                        let cTk = ts.Kinds.[candParamTys.[k]]
                        if cTk = PhgTypeKind.Option && dstK = MlirValKind.MemRefI8 && cK = MlirValKind.Index then
                            callArgs.[k] <- this.EmitIndexToOptionHandle(2, cParamSsas.[k])
                        elif (match cc.Parameters.[k].Type with AbiTypeKind.UnsignedInt _ -> true | _ -> false) && isIntKind cK && isIntKind dstK && intBitsOf cK < intBitsOf dstK then
                            let extS = this.FreshSsa()
                            w.WriteAscii("    "); w.WriteSsa(extS); w.WriteAscii(" = arith.extui "); w.WriteSsa(cParamSsas.[k]); w.WriteAscii(" : ")
                            writeValKind w cK; w.WriteAscii(" to "); writeValKind w dstK; w.WriteByte('\n'B)
                            callArgs.[k] <- extS
                        else
                            callArgs.[k] <- this.Coerce(2, cParamSsas.[k], cK, dstK)
                let resS = this.FreshSsa()
                w.WriteAscii("    "); w.WriteSsa(resS); w.WriteAscii(" = func.call ")
                this.WriteBindingSymbol(candG); w.WriteByte('('B)
                for k = 0 to candPCount - 1 do
                    if k > 0 then w.WriteAscii(", ")
                    w.WriteSsa(callArgs.[k])
                w.WriteAscii(") : (")
                for k = 0 to candPCount - 1 do
                    if k > 0 then w.WriteAscii(", ")
                    writeValKind w ws.FnParamKinds.[candPStart + k]
                w.WriteAscii(") -> "); writeValKind w candRetK; w.WriteByte('\n'B)
                if cRetIsVoid then
                    w.WriteAscii("    func.return\n")
                else
                    let finalR = this.Coerce(2, resS, candRetK, cRetK)
                    w.WriteAscii("    func.return "); w.WriteSsa(finalR); w.WriteAscii(" : "); writeValKind w cRetK; w.WriteByte('\n'B)
                w.WriteAscii("  }\n")
                emittedFns <- emittedFns + 1

            // Also emit `func.func private @c_sym(...)` for every reachable `FnPtr.fromSymbol<'F> "c_sym"` binding!
            for kv in fnPtrSymByBinding do
                let bG = kv.Key
                let extSym = kv.Value
                if Bitset.test rev.Reachable bG && extSym <> "malloc" && extSym <> "calloc" && extSym <> "free" && externDeclSeen.Add(extSym) then
                    let fpTy = ts.Find(rev.NodeType.[bG])
                    if ts.Kinds.[fpTy] = PhgTypeKind.FnPtr then
                        let mutable curTy = ts.Find(ts.Data0.[fpTy])
                        let pKinds = ResizeArray<byte>()
                        while ts.Kinds.[curTy] = PhgTypeKind.Fun do
                            let pt = ts.Find(ts.Data0.[curTy])
                            let ptk = ts.Kinds.[pt]
                            let pk = classifyPhgType ts regBits pt
                            if not (pKinds.Count = 0 && ptk = PhgTypeKind.Unit && ts.Kinds.[ts.Find(ts.Data1.[curTy])] <> PhgTypeKind.Fun) then
                                let abiK =
                                    if ptk = PhgTypeKind.Option || ptk = PhgTypeKind.String || ptk = PhgTypeKind.CHandle || ptk = PhgTypeKind.FnPtr || pk >= MlirValKind.MemRefI8 then
                                        MlirValKind.Index
                                    else pk
                                pKinds.Add(abiK)
                            curTy <- ts.Find(ts.Data1.[curTy])
                        let retTk = ts.Kinds.[curTy]
                        let isVoid = retTk = PhgTypeKind.Unit || retTk = PhgTypeKind.Void
                        let retK = if retTk = PhgTypeKind.Option then MlirValKind.Index else classifyPhgType ts regBits curTy
                        w.WriteAscii("  func.func private @"); w.WriteAscii(extSym); w.WriteByte('('B)
                        for j = 0 to pKinds.Count - 1 do
                            if j > 0 then w.WriteAscii(", ")
                            writeValKind w pKinds.[j]
                        if isVoid then w.WriteAscii(")\n")
                        else w.WriteAscii(") -> "); writeValKind w retK; w.WriteByte('\n'B)

            // Emit every reachable top-level function / value binding in strict ascending postorder!
            for fi = 0 to topFuncCount - 1 do
                let bG = ws.TopFuncs.[fi]
                curFnRootG <- bG
                let f = int rev.NodeFile.[bG]
                let a = arenas.[f]
                let baseId = rev.FileNodeBases.[f]
                let bn = a.Nodes.[rev.SyntaxOrigin.[bG]]
                let headPat = a.Extra.[bn.Left]
                let rhsLocal = a.Extra.[bn.Left + 1]
                let attrsId = if bn.Right >= 4 then a.Extra.[bn.Left + 3] else -1
                let extSymOpt = tryExtractFidelityExternSymbol &arenas.[f] attrsId
                let pStart = ws.FnParamStart.[bG]
                let pCount = ws.FnParamCount.[bG]
                let retK = ws.FnRetKind.[bG]

                nextSsa <- 0
                w.WriteAscii("  func.func ")
                this.WriteBindingSymbol(bG)
                w.WriteByte('('B)
                let paramSsas = Array.zeroCreate<int> pCount
                if pCount > 0 then
                    let pn = a.Nodes.[headPat]
                    for j = 0 to pCount - 1 do
                        if j > 0 then w.WriteAscii(", ")
                        let pSsa = this.FreshSsa()
                        paramSsas.[j] <- pSsa
                        let pK = ws.FnParamKinds.[pStart + j]
                        w.WriteSsa(pSsa); w.WriteAscii(": "); writeValKind w pK
                        this.BindPatternToSsa(f, a.Extra.[pn.Left + 1 + j], pSsa, pK, 0uy)
                w.WriteAscii(") -> "); writeValKind w retK; w.WriteAscii(" {\n")

                match extSymOpt with
                | Some extSym when extSym = "malloc" && pCount = 1 ->
                    // Avoid colliding with `finalize-memref-to-llvm`'s `llvm.func @malloc(i64) -> !llvm.ptr`:
                    // lower through portable `memref.alloc(%sz) : memref<?xi8>` (which lowers to libc `@malloc`) + handle boxing!
                    usesRefBoxing <- true
                    let szIdx = this.Coerce(2, paramSsas.[0], ws.FnParamKinds.[pStart], MlirValKind.Index)
                    let rawBuf = this.FreshSsa()
                    w.WriteAscii("    "); w.WriteSsa(rawBuf); w.WriteAscii(" = memref.alloc("); w.WriteSsa(szIdx); w.WriteAscii(") : memref<?xi8>\n")
                    let hid = this.FreshSsa()
                    w.WriteAscii("    "); w.WriteSsa(hid); w.WriteAscii(" = func.call @__phg_box_ref("); w.WriteSsa(rawBuf); w.WriteAscii(") : (memref<?xi8>) -> i64\n")
                    let someB = this.EmitOptionAlloc(2, true, hid, MlirValKind.I64)
                    w.WriteAscii("    func.return "); w.WriteSsa(someB); w.WriteAscii(" : memref<?xi8>\n")
                | Some extSym when extSym = "calloc" && pCount = 2 ->
                    // Portable zero-initialized allocation (`count * size`), avoiding symbol collision with `finalize-memref-to-llvm`!
                    usesRefBoxing <- true
                    let cntIdx = this.Coerce(2, paramSsas.[0], ws.FnParamKinds.[pStart], MlirValKind.Index)
                    let szIdx = this.Coerce(2, paramSsas.[1], ws.FnParamKinds.[pStart + 1], MlirValKind.Index)
                    let totalIdx = this.FreshSsa()
                    w.WriteAscii("    "); w.WriteSsa(totalIdx); w.WriteAscii(" = arith.muli "); w.WriteSsa(cntIdx); w.WriteAscii(", "); w.WriteSsa(szIdx); w.WriteAscii(" : index\n")
                    let rawBuf = this.FreshSsa()
                    w.WriteAscii("    "); w.WriteSsa(rawBuf); w.WriteAscii(" = memref.alloc("); w.WriteSsa(totalIdx); w.WriteAscii(") : memref<?xi8>\n")
                    let c0 = this.FreshSsa()
                    w.WriteAscii("    "); w.WriteSsa(c0); w.WriteAscii(" = arith.constant 0 : index\n")
                    let c1 = this.FreshSsa()
                    w.WriteAscii("    "); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : index\n")
                    let z8 = this.FreshSsa()
                    w.WriteAscii("    "); w.WriteSsa(z8); w.WriteAscii(" = arith.constant 0 : i8\n")
                    let iv = this.FreshSsa()
                    w.WriteAscii("    scf.for "); w.WriteSsa(iv); w.WriteAscii(" = "); w.WriteSsa(c0); w.WriteAscii(" to "); w.WriteSsa(totalIdx); w.WriteAscii(" step "); w.WriteSsa(c1); w.WriteAscii(" {\n")
                    w.WriteAscii("      memref.store "); w.WriteSsa(z8); w.WriteAscii(", "); w.WriteSsa(rawBuf); w.WriteByte('['B); w.WriteSsa(iv); w.WriteAscii("] : memref<?xi8>\n")
                    w.WriteAscii("    }\n")
                    let hid = this.FreshSsa()
                    w.WriteAscii("    "); w.WriteSsa(hid); w.WriteAscii(" = func.call @__phg_box_ref("); w.WriteSsa(rawBuf); w.WriteAscii(") : (memref<?xi8>) -> i64\n")
                    let someB = this.EmitOptionAlloc(2, true, hid, MlirValKind.I64)
                    w.WriteAscii("    func.return "); w.WriteSsa(someB); w.WriteAscii(" : memref<?xi8>\n")
                | Some extSym when extSym = "free" && pCount = 1 ->
                    // Dispatch handle free: boxed handle IDs (1..262143) -> unbox + memref.dealloc;
                    // real native C heap pointers (>= 262144, e.g. from libc strdup) -> `@__phg_free_raw`!
                    usesRefBoxing <- true
                    usesFreeRaw <- true
                    let clefParamTys, _ = getClefParamTypes bG pCount
                    let p0Ty = clefParamTys.[0]
                    let emitSmartFree (ind: int) (hIdx: int) =
                        let h64 = this.Coerce(ind, hIdx, MlirValKind.Index, MlirValKind.I64)
                        let c0_64 = this.EmitZeroValue(ind, MlirValKind.I64)
                        let cMax = this.FreshSsa()
                        w.WriteIndent(ind); w.WriteSsa(cMax); w.WriteAscii(" = arith.constant 262144 : i64\n")
                        let isPos = this.FreshSsa()
                        w.WriteIndent(ind); w.WriteSsa(isPos); w.WriteAscii(" = arith.cmpi sgt, "); w.WriteSsa(h64); w.WriteAscii(", "); w.WriteSsa(c0_64); w.WriteAscii(" : i64\n")
                        let isSmall = this.FreshSsa()
                        w.WriteIndent(ind); w.WriteSsa(isSmall); w.WriteAscii(" = arith.cmpi slt, "); w.WriteSsa(h64); w.WriteAscii(", "); w.WriteSsa(cMax); w.WriteAscii(" : i64\n")
                        let isBoxed = this.FreshSsa()
                        w.WriteIndent(ind); w.WriteSsa(isBoxed); w.WriteAscii(" = arith.andi "); w.WriteSsa(isPos); w.WriteAscii(", "); w.WriteSsa(isSmall); w.WriteAscii(" : i1\n")
                        w.WriteIndent(ind); w.WriteAscii("scf.if "); w.WriteSsa(isBoxed); w.WriteAscii(" {\n")
                        let rawBuf = this.FreshSsa()
                        w.WriteIndent(ind + 1); w.WriteSsa(rawBuf); w.WriteAscii(" = func.call @__phg_unbox_ref("); w.WriteSsa(h64); w.WriteAscii(") : (i64) -> memref<?xi8>\n")
                        w.WriteIndent(ind + 1); w.WriteAscii("memref.dealloc "); w.WriteSsa(rawBuf); w.WriteAscii(" : memref<?xi8>\n")
                        w.WriteIndent(ind); w.WriteAscii("} else {\n")
                        w.WriteIndent(ind + 1); w.WriteAscii("func.call @__phg_free_raw("); w.WriteSsa(hIdx); w.WriteAscii(") : (index) -> ()\n")
                        w.WriteIndent(ind); w.WriteAscii("}\n")
                    if ts.Kinds.[p0Ty] = PhgTypeKind.Option && ws.FnParamKinds.[pStart] = MlirValKind.MemRefI8 then
                        let hIdx = this.EmitOptionToIndex(2, paramSsas.[0], ts.Data0.[p0Ty])
                        let zIdx = this.EmitZeroValue(2, MlirValKind.Index)
                        let isNonNull = this.FreshSsa()
                        w.WriteAscii("    "); w.WriteSsa(isNonNull); w.WriteAscii(" = arith.cmpi ne, "); w.WriteSsa(hIdx); w.WriteAscii(", "); w.WriteSsa(zIdx); w.WriteAscii(" : index\n")
                        w.WriteAscii("    scf.if "); w.WriteSsa(isNonNull); w.WriteAscii(" {\n")
                        emitSmartFree 3 hIdx
                        w.WriteAscii("    }\n")
                    else
                        let hIdx = this.Coerce(2, paramSsas.[0], ws.FnParamKinds.[pStart], MlirValKind.Index)
                        let zIdx = this.EmitZeroValue(2, MlirValKind.Index)
                        let isNonNull = this.FreshSsa()
                        w.WriteAscii("    "); w.WriteSsa(isNonNull); w.WriteAscii(" = arith.cmpi ne, "); w.WriteSsa(hIdx); w.WriteAscii(", "); w.WriteSsa(zIdx); w.WriteAscii(" : index\n")
                        w.WriteAscii("    scf.if "); w.WriteSsa(isNonNull); w.WriteAscii(" {\n")
                        emitSmartFree 3 hIdx
                        w.WriteAscii("    }\n")
                    let u = this.EmitZeroValue(2, retK)
                    w.WriteAscii("    func.return "); w.WriteSsa(u); w.WriteAscii(" : "); writeValKind w retK; w.WriteByte('\n'B)
                | Some extSym ->
                    // Per `ffi-boundary.md §4` & `ntu-dimensional-architecture.md §5.4`:
                    // Marshal Clef arguments to exact C ABI descriptor widths / Option↔NULL / ExplicitCount zero-copy / Reference out-params / C callbacks / BorrowedResultView!
                    let clefParamTys, retTy = getClefParamTypes bG pCount
                    let bName = System.Text.Encoding.UTF8.GetString(this.ExtractBindingNameSpan(bG))
                    let descOpt =
                        match tryLookupExternDesc f bG with
                        | Some (Ok desc) ->
                            match validateExternAgainstDescriptor extSym pCount desc with
                            | Ok () -> Some desc
                            | Error _ -> None
                        | _ -> None
                    let callArgSsas = ResizeArray<int>()
                    let callArgKinds = ResizeArray<byte>()
                    let callArgCbContracts = ResizeArray<FarscapeCallbackContract option>()
                    let outOptHandleSlots = ResizeArray<struct (int * int)>() // (slotMemrefSsa, clefArrSsa)
                    // Temporary narrowed C ABI buffer marshalling for pure-NTU `[<ByRef(...); Abi(Uint8|Sint8|Uint32|Sint32|Float32)>] int/float array`:
                    // (tmpSsa, tmpMemRefK, clefArrSsa, clefArrK, isUnsignedElem, needsWriteback)
                    let byRefTempBufs = ResizeArray<struct (int * byte * int * byte * bool * bool)>()
                    match descOpt with
                    | Some desc ->
                        let mutable ci = 0
                        for j = 0 to desc.Parameters.Length - 1 do
                            let dp = desc.Parameters.[j]
                            let isByRef =
                                match dp.PassBy with
                                | AbiPassBy.Reference | AbiPassBy.ReadOnlyReference | AbiPassBy.WriteOnlyReference -> true
                                | _ -> false
                            let targetK = if isByRef then MlirValKind.Index else abiTypeToMlirKind dp.Type
                            match dp.PassBy with
                            | AbiPassBy.FixedEntrySentinel (_, sentinelVal) ->
                                let sSsa = this.FreshSsa()
                                w.WriteAscii("    "); w.WriteSsa(sSsa); w.WriteAscii(" = arith.constant "); w.WriteInt64(sentinelVal); w.WriteAscii(" : "); writeValKind w targetK; w.WriteByte('\n'B)
                                callArgSsas.Add(sSsa)
                                callArgKinds.Add(targetK)
                                callArgCbContracts.Add(None)
                            | _ ->
                                let curCi = ci
                                ci <- ci + 1
                                match dp.Type with
                                | AbiTypeKind.Entry cRef ->
                                    match tryResolveCallbackContract f bG j cRef with
                                    | Some cc ->
                                        // Extract callback function ID (`0` if `None`, else `10000 + fi : i64`) and yield portable `func.constant` or `@__phg_null_fn_<id>`!
                                        let fid64 =
                                            if curCi < pCount then
                                                let pk = ws.FnParamKinds.[pStart + curCi]
                                                let pTy = clefParamTys.[curCi]
                                                if ts.Kinds.[pTy] = PhgTypeKind.Option && pk = MlirValKind.MemRefI8 then
                                                    let tag8 = this.LoadBytesPortable(2, paramSsas.[curCi], 0, MlirValKind.I8)
                                                    let c1 = this.FreshSsa()
                                                    w.WriteAscii("    "); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : i8\n")
                                                    let isSome = this.FreshSsa()
                                                    w.WriteAscii("    "); w.WriteSsa(isSome); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(tag8); w.WriteAscii(", "); w.WriteSsa(c1); w.WriteAscii(" : i8\n")
                                                    let rId = this.FreshSsa()
                                                    w.WriteAscii("    "); w.WriteSsa(rId); w.WriteAscii(" = scf.if "); w.WriteSsa(isSome); w.WriteAscii(" -> (i64) {\n")
                                                    let pay64 = this.LoadBytesPortable(3, paramSsas.[curCi], 8, MlirValKind.I64)
                                                    w.WriteAscii("      scf.yield "); w.WriteSsa(pay64); w.WriteAscii(" : i64\n")
                                                    w.WriteAscii("    } else {\n")
                                                    let z64 = this.EmitZeroValue(3, MlirValKind.I64)
                                                    w.WriteAscii("      scf.yield "); w.WriteSsa(z64); w.WriteAscii(" : i64\n")
                                                    w.WriteAscii("    }\n")
                                                    rId
                                                else
                                                    this.Coerce(2, paramSsas.[curCi], pk, MlirValKind.I64)
                                            else this.EmitZeroValue(2, MlirValKind.I64)
                                        let nullId = getOrAddNullFn cc
                                        let mutable curFnVal = this.FreshSsa()
                                        w.WriteAscii("    "); w.WriteSsa(curFnVal); w.WriteAscii(" = func.call @__phg_null_fn_"); w.WriteInt(nullId); w.WriteAscii("() : () -> (")
                                        writeAbiFnTypeSig w cc.Parameters cc.ReturnType; w.WriteAscii(")\n")
                                        for cfi = 0 to topFuncCount - 1 do
                                            let candG = ws.TopFuncs.[cfi]
                                            if fnPtrTargetSet.Contains(candG) && candMatchesCallbackArity candG cc.Parameters.Length then
                                                let trampName = $"__farscape_cb_{bG}_{j}_{cfi}"
                                                let cFid = this.FreshSsa()
                                                w.WriteAscii("    "); w.WriteSsa(cFid); w.WriteAscii(" = arith.constant "); w.WriteInt(10000 + cfi); w.WriteAscii(" : i64\n")
                                                let isMatch = this.FreshSsa()
                                                w.WriteAscii("    "); w.WriteSsa(isMatch); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(fid64); w.WriteAscii(", "); w.WriteSsa(cFid); w.WriteAscii(" : i64\n")
                                                let nextFn = this.FreshSsa()
                                                w.WriteAscii("    "); w.WriteSsa(nextFn); w.WriteAscii(" = scf.if "); w.WriteSsa(isMatch); w.WriteAscii(" -> (")
                                                writeAbiFnTypeSig w cc.Parameters cc.ReturnType; w.WriteAscii(") {\n")
                                                let fc = this.FreshSsa()
                                                w.WriteAscii("      "); w.WriteSsa(fc); w.WriteAscii(" = func.constant @"); w.WriteAscii(trampName); w.WriteAscii(" : ")
                                                writeAbiFnTypeSig w cc.Parameters cc.ReturnType; w.WriteByte('\n'B)
                                                w.WriteAscii("      scf.yield "); w.WriteSsa(fc); w.WriteAscii(" : ")
                                                writeAbiFnTypeSig w cc.Parameters cc.ReturnType; w.WriteByte('\n'B)
                                                w.WriteAscii("    } else {\n")
                                                w.WriteAscii("      scf.yield "); w.WriteSsa(curFnVal); w.WriteAscii(" : ")
                                                writeAbiFnTypeSig w cc.Parameters cc.ReturnType; w.WriteByte('\n'B)
                                                w.WriteAscii("    }\n")
                                                curFnVal <- nextFn
                                        callArgSsas.Add(curFnVal)
                                        callArgKinds.Add(MlirValKind.Index)
                                        callArgCbContracts.Add(Some cc)
                                    | None ->
                                        let mSsa =
                                            if curCi < pCount then
                                                this.EmitExternArgMarshal(2, paramSsas.[curCi], ws.FnParamKinds.[pStart + curCi], clefParamTys.[curCi], targetK)
                                            else this.EmitZeroValue(2, targetK)
                                        callArgSsas.Add(mSsa)
                                        callArgKinds.Add(targetK)
                                        callArgCbContracts.Add(None)
                                | AbiTypeKind.StructByValue (sid, sz) when dp.PassBy = AbiPassBy.Value ->
                                    // Pack Clef record fields into 1 (<=8B) or 2 (9..16B) SysV AMD64 i64 GPRs!
                                    let recSsa = if curCi < pCount then paramSsas.[curCi] else this.EmitZeroValue(2, MlirValKind.MemRefI8)
                                    let pTy = if curCi < pCount then ts.Find(clefParamTys.[curCi]) else -1
                                    let cFStart = if pTy >= 0 && pTy < layouts.TypeCount then layouts.FieldStart.[pTy] else 0
                                    let cFCnt = if pTy >= 0 && pTy < layouts.TypeCount then layouts.FieldCount.[pTy] else 0
                                    let mutable loAcc = this.EmitZeroValue(2, MlirValKind.I64)
                                    let mutable hiAcc = if sz > 8 && sz <= 16 then this.EmitZeroValue(2, MlirValKind.I64) else -1
                                    if sid >= 0 && sid < bnd.StructCount then
                                        let st = bnd.Structs.[sid]
                                        for fi2 = 0 to st.FieldCount - 1 do
                                            let bf = bnd.Fields.[st.FieldStart + fi2]
                                            let clefOff = if fi2 < cFCnt then layouts.FieldOffsets.[cFStart + fi2] else bf.Offset
                                            let clefFTy = if fi2 < cFCnt then layouts.FieldTypes.[cFStart + fi2] else PrimType.Int
                                            let clefFK = classifyPhgType ts regBits clefFTy
                                            let fVal = this.LoadBytesPortable(2, recSsa, clefOff, clefFK)
                                            let fBits = if bf.CarrierTag = BoundaryCarrierTag.Float then 64 else widthTagBits bf.WidthOrAux
                                            let f64 =
                                                if clefFK = MlirValKind.F64 then
                                                    let bc = this.FreshSsa()
                                                    w.WriteAscii("    "); w.WriteSsa(bc); w.WriteAscii(" = arith.bitcast "); w.WriteSsa(fVal); w.WriteAscii(" : f64 to i64\n")
                                                    bc
                                                else this.Coerce(2, fVal, clefFK, MlirValKind.I64)
                                            let masked =
                                                if fBits < 64 then
                                                    let mVal = (1L <<< fBits) - 1L
                                                    let mS = this.FreshSsa()
                                                    w.WriteAscii("    "); w.WriteSsa(mS); w.WriteAscii(" = arith.constant "); w.WriteInt64(mVal); w.WriteAscii(" : i64\n")
                                                    let aS = this.FreshSsa()
                                                    w.WriteAscii("    "); w.WriteSsa(aS); w.WriteAscii(" = arith.andi "); w.WriteSsa(f64); w.WriteAscii(", "); w.WriteSsa(mS); w.WriteAscii(" : i64\n")
                                                    aS
                                                else f64
                                            let bitShift = (bf.Offset % 8) * 8
                                            let shifted =
                                                if bitShift > 0 then
                                                    let shC = this.FreshSsa()
                                                    w.WriteAscii("    "); w.WriteSsa(shC); w.WriteAscii(" = arith.constant "); w.WriteInt(bitShift); w.WriteAscii(" : i64\n")
                                                    let sS = this.FreshSsa()
                                                    w.WriteAscii("    "); w.WriteSsa(sS); w.WriteAscii(" = arith.shli "); w.WriteSsa(masked); w.WriteAscii(", "); w.WriteSsa(shC); w.WriteAscii(" : i64\n")
                                                    sS
                                                else masked
                                            if bf.Offset < 8 then
                                                let nxt = this.FreshSsa()
                                                w.WriteAscii("    "); w.WriteSsa(nxt); w.WriteAscii(" = arith.ori "); w.WriteSsa(loAcc); w.WriteAscii(", "); w.WriteSsa(shifted); w.WriteAscii(" : i64\n")
                                                loAcc <- nxt
                                            elif hiAcc >= 0 then
                                                let nxt = this.FreshSsa()
                                                w.WriteAscii("    "); w.WriteSsa(nxt); w.WriteAscii(" = arith.ori "); w.WriteSsa(hiAcc); w.WriteAscii(", "); w.WriteSsa(shifted); w.WriteAscii(" : i64\n")
                                                hiAcc <- nxt
                                    callArgSsas.Add(loAcc); callArgKinds.Add(MlirValKind.I64); callArgCbContracts.Add(None)
                                    if hiAcc >= 0 then
                                        callArgSsas.Add(hiAcc); callArgKinds.Add(MlirValKind.I64); callArgCbContracts.Add(None)
                                | _ ->
                                    // Check `PassBy.Reference/WriteOnlyReference` on `option<CHandle<'T>> array` (e.g. `sqlite3_open`, `sqlite3_prepare_v2`)!
                                    let isOutOptHandleArr =
                                        (dp.PassBy = AbiPassBy.Reference || dp.PassBy = AbiPassBy.WriteOnlyReference) && curCi < pCount &&
                                        ws.FnParamKinds.[pStart + curCi] = MlirValKind.MemRefI64 &&
                                        ts.Kinds.[clefParamTys.[curCi]] = PhgTypeKind.Array &&
                                        ts.KindOf(ts.Data0.[clefParamTys.[curCi]]) = PhgTypeKind.Option
                                    // Check `CountedByParam` / `ReadOnlyBufferDescriptor` or `ByRef` zero-copy matching MemRef width!
                                    let isExplicitCountBuf =
                                        curCi < pCount &&
                                        (let pk = ws.FnParamKinds.[pStart + curCi]
                                         let ptk = ts.Kinds.[clefParamTys.[curCi]]
                                         let exactByRefMemRef =
                                             isByRef && ptk = PhgTypeKind.Array &&
                                             match pk, dp.Type with
                                             | MlirValKind.MemRefI8, (AbiTypeKind.UnsignedInt 8 | AbiTypeKind.SignedInt 8 | AbiTypeKind.Pointer _ | AbiTypeKind.Void) -> true
                                             | MlirValKind.MemRefI16, (AbiTypeKind.UnsignedInt 16 | AbiTypeKind.SignedInt 16 | AbiTypeKind.Pointer _ | AbiTypeKind.Void) -> true
                                             | MlirValKind.MemRefI32, (AbiTypeKind.UnsignedInt 32 | AbiTypeKind.SignedInt 32 | AbiTypeKind.Pointer _ | AbiTypeKind.Void) -> true
                                             | MlirValKind.MemRefI64, (AbiTypeKind.UnsignedInt 64 | AbiTypeKind.SignedInt 64 | AbiTypeKind.Pointer _ | AbiTypeKind.Void) -> true
                                             | MlirValKind.MemRefF32, (AbiTypeKind.Float 32 | AbiTypeKind.Pointer _ | AbiTypeKind.Void) -> true
                                             | MlirValKind.MemRefF64, (AbiTypeKind.Float 64 | AbiTypeKind.Pointer _ | AbiTypeKind.Void) -> true
                                             | _ -> false
                                         exactByRefMemRef ||
                                         (pk = MlirValKind.MemRefI8 &&
                                          ((isByRef && (ptk = PhgTypeKind.ByteArray || ptk = PhgTypeKind.ReadOnlyView || ptk = PhgTypeKind.String)) ||
                                           ((ptk = PhgTypeKind.String || ptk = PhgTypeKind.ReadOnlyView || ptk = PhgTypeKind.ByteArray) &&
                                            (match readOnlyBufBySlot.TryGetValue($"f:{f}:{bName}:{j}") with
                                             | true, { Extent = ReadOnlyBufferExtentKind.ExplicitCount _ } -> true
                                             | _ -> false)))))
                                    // Pure NTU: `[<ByRef(...); Abi(Uint8|Sint8|Uint16|Sint16|Uint32|Sint32|Float32)>] int/float array` narrowed buffer marshalling when wider than ABI!
                                    let narrowedByRefSpec =
                                        if isByRef && not isOutOptHandleArr && not isExplicitCountBuf && curCi < pCount then
                                            let pk = ws.FnParamKinds.[pStart + curCi]
                                            match pk, dp.Type with
                                            | (MlirValKind.MemRefI64 | MlirValKind.MemRefI32 | MlirValKind.MemRefI16), AbiTypeKind.UnsignedInt 8 -> ValueSome (struct (MlirValKind.MemRefI8, MlirValKind.I8, true))
                                            | (MlirValKind.MemRefI64 | MlirValKind.MemRefI32 | MlirValKind.MemRefI16), AbiTypeKind.SignedInt 8 -> ValueSome (struct (MlirValKind.MemRefI8, MlirValKind.I8, false))
                                            | (MlirValKind.MemRefI64 | MlirValKind.MemRefI32), AbiTypeKind.UnsignedInt 16 -> ValueSome (struct (MlirValKind.MemRefI16, MlirValKind.I16, true))
                                            | (MlirValKind.MemRefI64 | MlirValKind.MemRefI32), AbiTypeKind.SignedInt 16 -> ValueSome (struct (MlirValKind.MemRefI16, MlirValKind.I16, false))
                                            | MlirValKind.MemRefI64, AbiTypeKind.UnsignedInt 32 -> ValueSome (struct (MlirValKind.MemRefI32, MlirValKind.I32, true))
                                            | MlirValKind.MemRefI64, AbiTypeKind.SignedInt 32 -> ValueSome (struct (MlirValKind.MemRefI32, MlirValKind.I32, false))
                                            | MlirValKind.MemRefF64, AbiTypeKind.Float 32 -> ValueSome (struct (MlirValKind.MemRefF32, MlirValKind.F32, false))
                                            | _ -> ValueNone
                                        else ValueNone
                                    let mSsa =
                                        if isOutOptHandleArr then
                                            let slot = this.FreshSsa()
                                            w.WriteAscii("    "); w.WriteSsa(slot); w.WriteAscii(" = memref.alloca() : memref<1xindex>\n")
                                            let c0 = this.EmitZeroValue(2, MlirValKind.Index)
                                            w.WriteAscii("    memref.store "); w.WriteSsa(c0); w.WriteAscii(", "); w.WriteSsa(slot); w.WriteByte('['B); w.WriteSsa(c0); w.WriteAscii("] : memref<1xindex>\n")
                                            let addr = this.FreshSsa()
                                            w.WriteAscii("    "); w.WriteSsa(addr); w.WriteAscii(" = memref.extract_aligned_pointer_as_index "); w.WriteSsa(slot); w.WriteAscii(" : memref<1xindex> -> index\n")
                                            outOptHandleSlots.Add(struct (slot, paramSsas.[curCi]))
                                            addr
                                        elif isExplicitCountBuf then
                                            let pk = ws.FnParamKinds.[pStart + curCi]
                                            let addr = this.FreshSsa()
                                            w.WriteAscii("    "); w.WriteSsa(addr); w.WriteAscii(" = memref.extract_aligned_pointer_as_index "); w.WriteSsa(paramSsas.[curCi]); w.WriteAscii(" : "); writeValKind w pk; w.WriteAscii(" -> index\n")
                                            addr
                                        elif narrowedByRefSpec.IsSome then
                                            let struct (tmpMemK, tmpElemK, isUnsElem) = narrowedByRefSpec.Value
                                            let clefArrS = paramSsas.[curCi]
                                            let clefArrK = ws.FnParamKinds.[pStart + curCi]
                                            let clefElemK = elemKindOfMemRef clefArrK
                                            let c0 = this.EmitZeroValue(2, MlirValKind.Index)
                                            let c1 = this.FreshSsa()
                                            w.WriteAscii("    "); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : index\n")
                                            let lenIdx = this.FreshSsa()
                                            w.WriteAscii("    "); w.WriteSsa(lenIdx); w.WriteAscii(" = memref.dim "); w.WriteSsa(clefArrS); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : "); writeValKind w clefArrK; w.WriteByte('\n'B)
                                            let tmp = this.FreshSsa()
                                            w.WriteAscii("    "); w.WriteSsa(tmp); w.WriteAscii(" = memref.alloc("); w.WriteSsa(lenIdx); w.WriteAscii(") : "); writeValKind w tmpMemK; w.WriteByte('\n'B)
                                            let iv = this.FreshSsa()
                                            w.WriteAscii("    scf.for "); w.WriteSsa(iv); w.WriteAscii(" = "); w.WriteSsa(c0); w.WriteAscii(" to "); w.WriteSsa(lenIdx); w.WriteAscii(" step "); w.WriteSsa(c1); w.WriteAscii(" {\n")
                                            let ev = this.FreshSsa()
                                            w.WriteAscii("      "); w.WriteSsa(ev); w.WriteAscii(" = memref.load "); w.WriteSsa(clefArrS); w.WriteByte('['B); w.WriteSsa(iv); w.WriteAscii("] : "); writeValKind w clefArrK; w.WriteByte('\n'B)
                                            let nv = this.Coerce(3, ev, clefElemK, tmpElemK)
                                            w.WriteAscii("      memref.store "); w.WriteSsa(nv); w.WriteAscii(", "); w.WriteSsa(tmp); w.WriteByte('['B); w.WriteSsa(iv); w.WriteAscii("] : "); writeValKind w tmpMemK; w.WriteByte('\n'B)
                                            w.WriteAscii("    }\n")
                                            let addr = this.FreshSsa()
                                            w.WriteAscii("    "); w.WriteSsa(addr); w.WriteAscii(" = memref.extract_aligned_pointer_as_index "); w.WriteSsa(tmp); w.WriteAscii(" : "); writeValKind w tmpMemK; w.WriteAscii(" -> index\n")
                                            byRefTempBufs.Add(struct (tmp, tmpMemK, clefArrS, clefArrK, isUnsElem, dp.PassBy <> AbiPassBy.ReadOnlyReference))
                                            addr
                                        elif curCi < pCount then
                                            this.EmitExternArgMarshal(2, paramSsas.[curCi], ws.FnParamKinds.[pStart + curCi], clefParamTys.[curCi], targetK)
                                        else this.EmitZeroValue(2, targetK)
                                    callArgSsas.Add(mSsa)
                                    callArgKinds.Add(targetK)
                                    callArgCbContracts.Add(None)
                    | None ->
                        let isZeroUnit = pCount = 1 && ts.Kinds.[clefParamTys.[0]] = PhgTypeKind.Unit
                        let effCnt = if isZeroUnit then 0 else pCount
                        for j = 0 to effCnt - 1 do
                            let pk = ws.FnParamKinds.[pStart + j]
                            let ptk = ts.Kinds.[clefParamTys.[j]]
                            let targetK =
                                if ptk = PhgTypeKind.Option || ptk = PhgTypeKind.String || ptk = PhgTypeKind.CHandle || ptk = PhgTypeKind.FnPtr || pk >= MlirValKind.MemRefI8 then
                                    MlirValKind.Index
                                else pk
                            let mSsa = this.EmitExternArgMarshal(2, paramSsas.[j], pk, clefParamTys.[j], targetK)
                            callArgSsas.Add(mSsa)
                            callArgKinds.Add(targetK)
                            callArgCbContracts.Add(None)

                    let writeCallArgTypes () =
                        for j = 0 to callArgKinds.Count - 1 do
                            if j > 0 then w.WriteAscii(", ")
                            match callArgCbContracts.[j] with
                            | Some cc -> writeAbiFnTypeSig w cc.Parameters cc.ReturnType
                            | None -> writeValKind w callArgKinds.[j]

                    let emitOutHandleWritebacks () =
                        for oi = 0 to outOptHandleSlots.Count - 1 do
                            let struct (slotSsa, clefArrSsa) = outOptHandleSlots.[oi]
                            usesRefBoxing <- true
                            let c0 = this.EmitZeroValue(2, MlirValKind.Index)
                            let rawOut = this.FreshSsa()
                            w.WriteAscii("    "); w.WriteSsa(rawOut); w.WriteAscii(" = memref.load "); w.WriteSsa(slotSsa); w.WriteByte('['B); w.WriteSsa(c0); w.WriteAscii("] : memref<1xindex>\n")
                            let optBuf = this.EmitIndexToOptionHandle(2, rawOut)
                            let optHid = this.FreshSsa()
                            w.WriteAscii("    "); w.WriteSsa(optHid); w.WriteAscii(" = func.call @__phg_box_ref("); w.WriteSsa(optBuf); w.WriteAscii(") : (memref<?xi8>) -> i64\n")
                            w.WriteAscii("    memref.store "); w.WriteSsa(optHid); w.WriteAscii(", "); w.WriteSsa(clefArrSsa); w.WriteByte('['B); w.WriteSsa(c0); w.WriteAscii("] : memref<?xi64>\n")
                        for bi = 0 to byRefTempBufs.Count - 1 do
                            let struct (tmpS, tmpMemK, clefArrS, clefArrK, isUnsElem, needsWb) = byRefTempBufs.[bi]
                            if needsWb then
                                let tmpElemK = elemKindOfMemRef tmpMemK
                                let clefElemK = elemKindOfMemRef clefArrK
                                let c0 = this.EmitZeroValue(2, MlirValKind.Index)
                                let c1 = this.FreshSsa()
                                w.WriteAscii("    "); w.WriteSsa(c1); w.WriteAscii(" = arith.constant 1 : index\n")
                                let lenIdx = this.FreshSsa()
                                w.WriteAscii("    "); w.WriteSsa(lenIdx); w.WriteAscii(" = memref.dim "); w.WriteSsa(clefArrS); w.WriteAscii(", "); w.WriteSsa(c0); w.WriteAscii(" : "); writeValKind w clefArrK; w.WriteByte('\n'B)
                                let iv = this.FreshSsa()
                                w.WriteAscii("    scf.for "); w.WriteSsa(iv); w.WriteAscii(" = "); w.WriteSsa(c0); w.WriteAscii(" to "); w.WriteSsa(lenIdx); w.WriteAscii(" step "); w.WriteSsa(c1); w.WriteAscii(" {\n")
                                let tv = this.FreshSsa()
                                w.WriteAscii("      "); w.WriteSsa(tv); w.WriteAscii(" = memref.load "); w.WriteSsa(tmpS); w.WriteByte('['B); w.WriteSsa(iv); w.WriteAscii("] : "); writeValKind w tmpMemK; w.WriteByte('\n'B)
                                let wv = this.CoerceSigned(3, tv, tmpElemK, clefElemK, isUnsElem)
                                w.WriteAscii("      memref.store "); w.WriteSsa(wv); w.WriteAscii(", "); w.WriteSsa(clefArrS); w.WriteByte('['B); w.WriteSsa(iv); w.WriteAscii("] : "); writeValKind w clefArrK; w.WriteByte('\n'B)
                                w.WriteAscii("    }\n")
                            w.WriteAscii("    memref.dealloc "); w.WriteSsa(tmpS); w.WriteAscii(" : "); writeValKind w tmpMemK; w.WriteByte('\n'B)

                    let extRetIsOption = ts.Kinds.[retTy] = PhgTypeKind.Option
                    let extRetIsBorrowedView =
                        extRetIsOption &&
                        (let ik = ts.KindOf(ts.Data0.[retTy]) in ik = PhgTypeKind.ReadOnlyView || ik = PhgTypeKind.String)
                    let extRetIsUnit =
                        ts.Kinds.[retTy] = PhgTypeKind.Unit || ts.Kinds.[retTy] = PhgTypeKind.Void ||
                        (match descOpt with Some d -> d.ReturnType = AbiTypeKind.Void | None -> false)
                    let abiRetK =
                        match descOpt with
                        | Some d -> abiTypeToMlirKind d.ReturnType
                        | None -> if extRetIsOption then MlirValKind.Index else retK
                    let abiRetUnsigned =
                        match descOpt with
                        | Some { ReturnType = AbiTypeKind.UnsignedInt _ } -> true
                        | _ -> false

                    let extRetStructOpt =
                        match descOpt with
                        | Some { ReturnType = AbiTypeKind.StructByValue (sid, sz) } -> Some (struct (sid, sz))
                        | _ -> None
                    if extRetStructOpt.IsSome then
                        // SysV AMD64 C struct-by-value return (`<=8B -> i64`, `9..16B -> (i64, i64)`) unpacked into Clef record!
                        let struct (sid, sz) = extRetStructOpt.Value
                        let twoRegs = sz > 8 && sz <= 16
                        let r0 = this.FreshSsa()
                        let r1 = if twoRegs then this.FreshSsa() else -1
                        if twoRegs then
                            w.WriteAscii("    "); w.WriteSsa(r0); w.WriteAscii(", "); w.WriteSsa(r1); w.WriteAscii(" = func.call @"); w.WriteAscii(extSym); w.WriteByte('('B)
                        else
                            w.WriteAscii("    "); w.WriteSsa(r0); w.WriteAscii(" = func.call @"); w.WriteAscii(extSym); w.WriteByte('('B)
                        for j = 0 to callArgSsas.Count - 1 do
                            if j > 0 then w.WriteAscii(", ")
                            w.WriteSsa(callArgSsas.[j])
                        w.WriteAscii(") : (")
                        writeCallArgTypes ()
                        if twoRegs then w.WriteAscii(") -> (i64, i64)\n")
                        else w.WriteAscii(") -> i64\n")
                        emitOutHandleWritebacks ()
                        let recSz = if retTy >= 0 && retTy < layouts.TypeCount && layouts.SizeBytes.[retTy] > 0 then layouts.SizeBytes.[retTy] else max 16 sz
                        let recBuf = this.AllocHeapBytes(2, recSz)
                        let cFStart = if retTy >= 0 && retTy < layouts.TypeCount then layouts.FieldStart.[retTy] else 0
                        let cFCnt = if retTy >= 0 && retTy < layouts.TypeCount then layouts.FieldCount.[retTy] else 0
                        if sid >= 0 && sid < bnd.StructCount then
                            let st = bnd.Structs.[sid]
                            for fi2 = 0 to st.FieldCount - 1 do
                                let bf = bnd.Fields.[st.FieldStart + fi2]
                                let clefOff = if fi2 < cFCnt then layouts.FieldOffsets.[cFStart + fi2] else bf.Offset
                                let clefFTy = if fi2 < cFCnt then layouts.FieldTypes.[cFStart + fi2] else PrimType.Int
                                let clefFK = classifyPhgType ts regBits clefFTy
                                let srcReg = if bf.Offset >= 8 && twoRegs then r1 else r0
                                let bitShift = (bf.Offset % 8) * 8
                                let shifted =
                                    if bitShift > 0 then
                                        let shC = this.FreshSsa()
                                        w.WriteAscii("    "); w.WriteSsa(shC); w.WriteAscii(" = arith.constant "); w.WriteInt(bitShift); w.WriteAscii(" : i64\n")
                                        let sS = this.FreshSsa()
                                        w.WriteAscii("    "); w.WriteSsa(sS); w.WriteAscii(" = arith.shrui "); w.WriteSsa(srcReg); w.WriteAscii(", "); w.WriteSsa(shC); w.WriteAscii(" : i64\n")
                                        sS
                                    else srcReg
                                let fBits = widthTagBits bf.WidthOrAux
                                let fRawK =
                                    if bf.CarrierTag = BoundaryCarrierTag.Float then
                                        if fBits = 32 then MlirValKind.F32 else MlirValKind.F64
                                    elif fBits <= 8 then MlirValKind.I8
                                    elif fBits <= 16 then MlirValKind.I16
                                    elif fBits <= 32 then MlirValKind.I32
                                    else MlirValKind.I64
                                let unpacked =
                                    if bf.CarrierTag = BoundaryCarrierTag.Float && fBits = 64 then
                                        let bc = this.FreshSsa()
                                        w.WriteAscii("    "); w.WriteSsa(bc); w.WriteAscii(" = arith.bitcast "); w.WriteSsa(shifted); w.WriteAscii(" : i64 to f64\n")
                                        this.Coerce(2, bc, MlirValKind.F64, clefFK)
                                    else
                                        let tr = if fRawK <> MlirValKind.I64 then this.Coerce(2, shifted, MlirValKind.I64, fRawK) else shifted
                                        this.CoerceSigned(2, tr, fRawK, clefFK, bf.CarrierTag = BoundaryCarrierTag.Uint)
                                this.StoreBytesPortable(2, recBuf, clefOff, unpacked, clefFK)
                        w.WriteAscii("    func.return "); w.WriteSsa(recBuf); w.WriteAscii(" : memref<?xi8>\n")
                    elif extRetIsUnit then
                        w.WriteAscii("    func.call @"); w.WriteAscii(extSym); w.WriteByte('('B)
                        for j = 0 to callArgSsas.Count - 1 do
                            if j > 0 then w.WriteAscii(", ")
                            w.WriteSsa(callArgSsas.[j])
                        w.WriteAscii(") : (")
                        writeCallArgTypes ()
                        w.WriteAscii(") -> ()\n")
                        emitOutHandleWritebacks ()
                        let u = this.EmitZeroValue(2, retK)
                        w.WriteAscii("    func.return "); w.WriteSsa(u); w.WriteAscii(" : "); writeValKind w retK; w.WriteByte('\n'B)
                    elif extRetIsBorrowedView then
                        let isNullNiche = this.IsNullNicheViewOptionTy(retTy)
                        if not isNullNiche then usesRefBoxing <- true
                        else usesViewFromRaw <- true
                        let rawPtr = this.FreshSsa()
                        w.WriteAscii("    "); w.WriteSsa(rawPtr); w.WriteAscii(" = func.call @"); w.WriteAscii(extSym); w.WriteByte('('B)
                        for j = 0 to callArgSsas.Count - 1 do
                            if j > 0 then w.WriteAscii(", ")
                            w.WriteSsa(callArgSsas.[j])
                        w.WriteAscii(") : (")
                        writeCallArgTypes ()
                        w.WriteAscii(") -> "); writeValKind w abiRetK; w.WriteByte('\n'B)
                        emitOutHandleWritebacks ()
                        let rawIdx = this.Coerce(2, rawPtr, abiRetK, MlirValKind.Index)
                        let zIdx = this.EmitZeroValue(2, MlirValKind.Index)
                        let isNull = this.FreshSsa()
                        w.WriteAscii("    "); w.WriteSsa(isNull); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(rawIdx); w.WriteAscii(", "); w.WriteSsa(zIdx); w.WriteAscii(" : index\n")
                        let optRes = this.FreshSsa()
                        w.WriteAscii("    "); w.WriteSsa(optRes); w.WriteAscii(" = scf.if "); w.WriteSsa(isNull); w.WriteAscii(" -> (memref<?xi8>) {\n")
                        let noneB =
                            if isNullNiche then this.EmitNullViewNone(3)
                            else this.EmitOptionAlloc(3, false, 0, MlirValKind.I8)
                        w.WriteAscii("      scf.yield "); w.WriteSsa(noneB); w.WriteAscii(" : memref<?xi8>\n")
                        w.WriteAscii("    } else {\n")
                        let len64 =
                            match borrowedResultByBinding.TryGetValue($"f:{f}:{bName}") with
                            | true, { Extent = BorrowedCompanionCall (compBind, argOrds) } ->
                                let compShort = shortBindingName compBind
                                match bindingByShortKey.TryGetValue($"f:{f}:{compShort}") with
                                | true, compG when ws.FnIsTop.[compG] = 1uy ->
                                    let cpStart = ws.FnParamStart.[compG]
                                    let cpCount = ws.FnParamCount.[compG]
                                    let cpArgs = Array.zeroCreate<int> cpCount
                                    for k = 0 to cpCount - 1 do
                                        let srcOrd = if k < argOrds.Length then argOrds.[k] else k
                                        cpArgs.[k] <-
                                            if srcOrd >= 0 && srcOrd < pCount then
                                                this.Coerce(3, paramSsas.[srcOrd], ws.FnParamKinds.[pStart + srcOrd], ws.FnParamKinds.[cpStart + k])
                                            else this.EmitZeroValue(3, ws.FnParamKinds.[cpStart + k])
                                    let cRes = this.FreshSsa()
                                    w.WriteAscii("      "); w.WriteSsa(cRes); w.WriteAscii(" = func.call ")
                                    this.WriteBindingSymbol(compG); w.WriteByte('('B)
                                    for k = 0 to cpCount - 1 do
                                        if k > 0 then w.WriteAscii(", ")
                                        w.WriteSsa(cpArgs.[k])
                                    w.WriteAscii(") : (")
                                    for k = 0 to cpCount - 1 do
                                        if k > 0 then w.WriteAscii(", ")
                                        writeValKind w ws.FnParamKinds.[cpStart + k]
                                    w.WriteAscii(") -> "); writeValKind w ws.FnRetKind.[compG]; w.WriteByte('\n'B)
                                    this.Coerce(3, cRes, ws.FnRetKind.[compG], MlirValKind.I64)
                                | _ ->
                                    let lS = this.FreshSsa()
                                    w.WriteAscii("      "); w.WriteSsa(lS); w.WriteAscii(" = func.call @strlen("); w.WriteSsa(rawIdx); w.WriteAscii(") : (index) -> i64\n")
                                    lS
                            | _ ->
                                let lS = this.FreshSsa()
                                w.WriteAscii("      "); w.WriteSsa(lS); w.WriteAscii(" = func.call @strlen("); w.WriteSsa(rawIdx); w.WriteAscii(") : (index) -> i64\n")
                                lS
                        let viewBuf = this.FreshSsa()
                        w.WriteAscii("      "); w.WriteSsa(viewBuf); w.WriteAscii(" = func.call @__phg_view_from_raw("); w.WriteSsa(rawIdx); w.WriteAscii(", "); w.WriteSsa(len64); w.WriteAscii(") : (index, i64) -> memref<?xi8>\n")
                        if isNullNiche then
                            w.WriteAscii("      scf.yield "); w.WriteSsa(viewBuf); w.WriteAscii(" : memref<?xi8>\n")
                        else
                            let hid = this.FreshSsa()
                            w.WriteAscii("      "); w.WriteSsa(hid); w.WriteAscii(" = func.call @__phg_box_ref("); w.WriteSsa(viewBuf); w.WriteAscii(") : (memref<?xi8>) -> i64\n")
                            let someB = this.EmitOptionAlloc(3, true, hid, MlirValKind.I64)
                            w.WriteAscii("      scf.yield "); w.WriteSsa(someB); w.WriteAscii(" : memref<?xi8>\n")
                        w.WriteAscii("    }\n")
                        w.WriteAscii("    func.return "); w.WriteSsa(optRes); w.WriteAscii(" : memref<?xi8>\n")
                    elif extRetIsOption then
                        let rawPtr = this.FreshSsa()
                        w.WriteAscii("    "); w.WriteSsa(rawPtr); w.WriteAscii(" = func.call @"); w.WriteAscii(extSym); w.WriteByte('('B)
                        for j = 0 to callArgSsas.Count - 1 do
                            if j > 0 then w.WriteAscii(", ")
                            w.WriteSsa(callArgSsas.[j])
                        w.WriteAscii(") : (")
                        writeCallArgTypes ()
                        w.WriteAscii(") -> "); writeValKind w abiRetK; w.WriteByte('\n'B)
                        emitOutHandleWritebacks ()
                        let rawIdx = this.Coerce(2, rawPtr, abiRetK, MlirValKind.Index)
                        let optRes = this.EmitIndexToOptionHandle(2, rawIdx)
                        w.WriteAscii("    func.return "); w.WriteSsa(optRes); w.WriteAscii(" : memref<?xi8>\n")
                    else
                        let callS = this.FreshSsa()
                        w.WriteAscii("    "); w.WriteSsa(callS); w.WriteAscii(" = func.call @"); w.WriteAscii(extSym); w.WriteByte('('B)
                        for j = 0 to callArgSsas.Count - 1 do
                            if j > 0 then w.WriteAscii(", ")
                            w.WriteSsa(callArgSsas.[j])
                        w.WriteAscii(") : (")
                        writeCallArgTypes ()
                        w.WriteAscii(") -> "); writeValKind w abiRetK; w.WriteByte('\n'B)
                        emitOutHandleWritebacks ()
                        let finalS =
                            if abiRetUnsigned && isIntKind abiRetK && isIntKind retK && intBitsOf abiRetK < intBitsOf retK then
                                let extS = this.FreshSsa()
                                w.WriteAscii("    "); w.WriteSsa(extS); w.WriteAscii(" = arith.extui "); w.WriteSsa(callS); w.WriteAscii(" : ")
                                writeValKind w abiRetK; w.WriteAscii(" to "); writeValKind w retK; w.WriteByte('\n'B)
                                extS
                            else
                                this.Coerce(2, callS, abiRetK, retK)
                        w.WriteAscii("    func.return "); w.WriteSsa(finalS); w.WriteAscii(" : "); writeValKind w retK; w.WriteByte('\n'B)
                | None ->
                    if isStartupMemoVal bG then
                        // Once-only startup-memoized top-level 0-arg value (`@ginit_<bG>` + `@gval64_<bG>` universal 64-bit bits)!
                        let giRef = this.FreshSsa()
                        w.WriteAscii("    "); w.WriteSsa(giRef); w.WriteAscii(" = memref.get_global @ginit_"); w.WriteInt(bG); w.WriteAscii(" : memref<1xi8>\n")
                        let gvRef = this.FreshSsa()
                        w.WriteAscii("    "); w.WriteSsa(gvRef); w.WriteAscii(" = memref.get_global @gval64_"); w.WriteInt(bG); w.WriteAscii(" : memref<1xi64>\n")
                        let c0 = this.FreshSsa()
                        w.WriteAscii("    "); w.WriteSsa(c0); w.WriteAscii(" = arith.constant 0 : index\n")
                        let fl = this.FreshSsa()
                        w.WriteAscii("    "); w.WriteSsa(fl); w.WriteAscii(" = memref.load "); w.WriteSsa(giRef); w.WriteByte('['B); w.WriteSsa(c0); w.WriteAscii("] : memref<1xi8>\n")
                        let z8 = this.EmitZeroValue(2, MlirValKind.I8)
                        let uninit = this.FreshSsa()
                        w.WriteAscii("    "); w.WriteSsa(uninit); w.WriteAscii(" = arith.cmpi eq, "); w.WriteSsa(fl); w.WriteAscii(", "); w.WriteSsa(z8); w.WriteAscii(" : i8\n")
                        w.WriteAscii("    scf.if "); w.WriteSsa(uninit); w.WriteAscii(" {\n")
                        let struct (rhsS, rhsK) = this.EmitExpr(baseId + rhsLocal, 3, 0)
                        let coerced = this.CoerceSigned(3, rhsS, rhsK, retK, isUnsignedNode ts rev (baseId + rhsLocal))
                        let bits = this.EmitToBits64(3, coerced, retK)
                        w.WriteAscii("      memref.store "); w.WriteSsa(bits); w.WriteAscii(", "); w.WriteSsa(gvRef); w.WriteByte('['B); w.WriteSsa(c0); w.WriteAscii("] : memref<1xi64>\n")
                        let one8 = this.FreshSsa()
                        w.WriteAscii("      "); w.WriteSsa(one8); w.WriteAscii(" = arith.constant 1 : i8\n")
                        w.WriteAscii("      memref.store "); w.WriteSsa(one8); w.WriteAscii(", "); w.WriteSsa(giRef); w.WriteByte('['B); w.WriteSsa(c0); w.WriteAscii("] : memref<1xi8>\n")
                        w.WriteAscii("    }\n")
                        let ldBits = this.FreshSsa()
                        w.WriteAscii("    "); w.WriteSsa(ldBits); w.WriteAscii(" = memref.load "); w.WriteSsa(gvRef); w.WriteByte('['B); w.WriteSsa(c0); w.WriteAscii("] : memref<1xi64>\n")
                        let resV = this.EmitFromBits64(2, ldBits, retK)
                        w.WriteAscii("    func.return "); w.WriteSsa(resV); w.WriteAscii(" : "); writeValKind w retK; w.WriteByte('\n'B)
                    else
                        let struct (rhsS, rhsK) = this.EmitExpr(baseId + rhsLocal, 2, 0)
                        let retS = this.CoerceSigned(2, rhsS, rhsK, retK, isUnsignedNode ts rev (baseId + rhsLocal))
                        w.WriteAscii("    func.return "); w.WriteSsa(retS); w.WriteAscii(" : "); writeValKind w retK; w.WriteByte('\n'B)
                w.WriteAscii("  }\n")
                emittedFns <- emittedFns + 1

            // Emit standard C-ABI `func.func @main(...) -> i32` wrapper when an EntryPoint / `main` exists!
            if entryBindingG >= 0 then
                nextSsa <- 0
                let pCount = ws.FnParamCount.[entryBindingG]
                let pStart = ws.FnParamStart.[entryBindingG]
                let retK = ws.FnRetKind.[entryBindingG]
                // Detect `[<EntryPoint>] let main (argv: string[])` (non-wildcard string[] parameter -> wire real argc/argv!)
                let entryTakesArgv =
                    if pCount = 1 && ws.FnParamKinds.[pStart] = MlirValKind.MemRefI64 then
                        let ef = int rev.NodeFile.[entryBindingG]
                        let ea = arenas.[ef]
                        let ebn = ea.Nodes.[rev.SyntaxOrigin.[entryBindingG]]
                        let headPat = if ebn.Right >= 1 then ea.Extra.[ebn.Left] else -1
                        if headPat >= 0 && headPat < ea.NodeCount && byte (ea.Nodes.[headPat].Header &&& 0xFF) = NodeKind.PatLongIdent && ea.Nodes.[headPat].Right >= 2 then
                            let mutable p0 = ea.Extra.[ea.Nodes.[headPat].Left + 1]
                            while p0 >= 0 && p0 < ea.NodeCount && (byte (ea.Nodes.[p0].Header &&& 0xFF) = NodeKind.PatParen || byte (ea.Nodes.[p0].Header &&& 0xFF) = NodeKind.PatTyped) do
                                p0 <- ea.Nodes.[p0].Left
                            let isWild = p0 < 0 || p0 >= ea.NodeCount || byte (ea.Nodes.[p0].Header &&& 0xFF) = NodeKind.PatWild
                            if not isWild then
                                let p0Ty = ts.Find(rev.NodeType.[rev.FileNodeBases.[ef] + p0])
                                ts.Kinds.[p0Ty] = PhgTypeKind.Array && ts.KindOf(ts.Data0.[p0Ty]) = PhgTypeKind.String
                            else false
                        else false
                    else false
                if entryTakesArgv then
                    usesArgv <- true
                    usesRefBoxing <- true
                    w.WriteAscii("  func.func @main(%argc: i32, %argv: index) -> i32 {\n")
                else
                    w.WriteAscii("  func.func @main() -> i32 {\n")
                // Initialize top-level `let mutable` globals that have non-trivial / non-zero initializers (e.g. `Signal.create 0`)!
                for mi = 0 to mutGlobalCount - 1 do
                    let mg = ws.MutGlobals.[mi]
                    if ws.FnIsTop.[mg] = 2uy then
                        let mf = int rev.NodeFile.[mg]
                        let ma = arenas.[mf]
                        let mBase = rev.FileNodeBases.[mf]
                        let mbn = ma.Nodes.[rev.SyntaxOrigin.[mg]]
                        if mbn.Right >= 2 then
                            let mRhs = ma.Extra.[mbn.Left + 1]
                            let isTrivialZero =
                                if mRhs >= 0 && mRhs < ma.NodeCount then
                                    let rn = ma.Nodes.[mRhs]
                                    byte (rn.Header &&& 0xFF) = NodeKind.ExprConst && rn.Token >= 0 && rn.Token < ma.TokenCount &&
                                    (let sp = ma.TokenSpan(rn.Token) in spanEq sp "0" || spanEq sp "0.0" || spanEq sp "0L" || spanEq sp "false")
                                else true
                            if not isTrivialZero then
                                let gk = ws.FnRetKind.[mg]
                                let struct (initS, initK) = this.EmitExpr(mBase + mRhs, 2, 0)
                                let cv = this.Coerce(2, initS, initK, gk)
                                let gRef = this.FreshSsa()
                                w.WriteAscii("    "); w.WriteSsa(gRef); w.WriteAscii(" = memref.get_global @gmut_"); w.WriteInt(mg)
                                w.WriteAscii(" : memref<1x"); writeValKind w gk; w.WriteAscii(">\n")
                                let c0 = this.EmitZeroValue(2, MlirValKind.Index)
                                w.WriteAscii("    memref.store "); w.WriteSsa(cv); w.WriteAscii(", "); w.WriteSsa(gRef); w.WriteByte('['B); w.WriteSsa(c0); w.WriteAscii("] : memref<1x"); writeValKind w gk; w.WriteAscii(">\n")
                // Execute top-level 0-arg module startup statement initializers in exact file + declaration order (once-only cached)!
                // Note: Closure-forming `ExprApp` bindings (like `04a_ProgramClosures` `let first = make 3<m> ...`) remain demand-driven on first access while still memoizing once-only!
                for fi = 0 to topFuncCount - 1 do
                    let bG = ws.TopFuncs.[fi]
                    if isStartupMemoVal bG then
                        let bf = int rev.NodeFile.[bG]
                        let ba = arenas.[bf]
                        let bnd = ba.Nodes.[rev.SyntaxOrigin.[bG]]
                        let rL = if bnd.Right >= 2 then ba.Extra.[bnd.Left + 1] else -1
                        let rK = if rL >= 0 && rL < ba.NodeCount then byte (ba.Nodes.[rL].Header &&& 0xFF) else 0uy
                        if rK = NodeKind.ExprSeq || rK = NodeKind.ExprCompExpr || rK = NodeKind.ExprLetOrUse then
                            let rk = ws.FnRetKind.[bG]
                            let ig = this.FreshSsa()
                            w.WriteAscii("    "); w.WriteSsa(ig); w.WriteAscii(" = func.call ")
                            this.WriteBindingSymbol(bG)
                            w.WriteAscii("() : () -> "); writeValKind w rk; w.WriteByte('\n'B)
                ws.EnsureArgScratch(pCount)
                if entryTakesArgv then
                    let c1_32 = this.FreshSsa()
                    w.WriteAscii("    "); w.WriteSsa(c1_32); w.WriteAscii(" = arith.constant 1 : i32\n")
                    let c0_32 = this.EmitZeroValue(2, MlirValKind.I32)
                    let sub1 = this.FreshSsa()
                    w.WriteAscii("    "); w.WriteSsa(sub1); w.WriteAscii(" = arith.subi %argc, "); w.WriteSsa(c1_32); w.WriteAscii(" : i32\n")
                    let hasArgs = this.FreshSsa()
                    w.WriteAscii("    "); w.WriteSsa(hasArgs); w.WriteAscii(" = arith.cmpi sgt, "); w.WriteSsa(sub1); w.WriteAscii(", "); w.WriteSsa(c0_32); w.WriteAscii(" : i32\n")
                    let n32 = this.FreshSsa()
                    w.WriteAscii("    "); w.WriteSsa(n32); w.WriteAscii(" = arith.select "); w.WriteSsa(hasArgs); w.WriteAscii(", "); w.WriteSsa(sub1); w.WriteAscii(", "); w.WriteSsa(c0_32); w.WriteAscii(" : i32\n")
                    let nIdx = this.Coerce(2, n32, MlirValKind.I32, MlirValKind.Index)
                    let arrS = this.FreshSsa()
                    w.WriteAscii("    "); w.WriteSsa(arrS); w.WriteAscii(" = memref.alloc("); w.WriteSsa(nIdx); w.WriteAscii(") : memref<?xi64>\n")
                    let c0Idx = this.EmitZeroValue(2, MlirValKind.Index)
                    let c1Idx = this.FreshSsa()
                    w.WriteAscii("    "); w.WriteSsa(c1Idx); w.WriteAscii(" = arith.constant 1 : index\n")
                    let c1_64 = this.FreshSsa()
                    w.WriteAscii("    "); w.WriteSsa(c1_64); w.WriteAscii(" = arith.constant 1 : i64\n")
                    let iv = this.FreshSsa()
                    w.WriteAscii("    scf.for "); w.WriteSsa(iv); w.WriteAscii(" = "); w.WriteSsa(c0Idx); w.WriteAscii(" to "); w.WriteSsa(nIdx); w.WriteAscii(" step "); w.WriteSsa(c1Idx); w.WriteAscii(" {\n")
                    let i64 = this.Coerce(3, iv, MlirValKind.Index, MlirValKind.I64)
                    let cIdx = this.FreshSsa()
                    w.WriteAscii("      "); w.WriteSsa(cIdx); w.WriteAscii(" = arith.addi "); w.WriteSsa(i64); w.WriteAscii(", "); w.WriteSsa(c1_64); w.WriteAscii(" : i64\n")
                    let strV = this.FreshSsa()
                    w.WriteAscii("      "); w.WriteSsa(strV); w.WriteAscii(" = func.call @__phg_c_argv_at(%argv, "); w.WriteSsa(cIdx); w.WriteAscii(") : (index, i64) -> memref<?xi8>\n")
                    let boxed = this.FreshSsa()
                    w.WriteAscii("      "); w.WriteSsa(boxed); w.WriteAscii(" = func.call @__phg_box_ref("); w.WriteSsa(strV); w.WriteAscii(") : (memref<?xi8>) -> i64\n")
                    w.WriteAscii("      memref.store "); w.WriteSsa(boxed); w.WriteAscii(", "); w.WriteSsa(arrS); w.WriteByte('['B); w.WriteSsa(iv); w.WriteAscii("] : memref<?xi64>\n")
                    w.WriteAscii("    }\n")
                    ws.ArgSsaScratch.[0] <- arrS
                    ws.ArgKindScratch.[0] <- MlirValKind.MemRefI64
                else
                    for j = 0 to pCount - 1 do
                        let pk = ws.FnParamKinds.[pStart + j]
                        ws.ArgSsaScratch.[j] <- this.EmitZeroValue(2, pk)
                        ws.ArgKindScratch.[j] <- pk
                let callS = this.FreshSsa()
                w.WriteAscii("    "); w.WriteSsa(callS); w.WriteAscii(" = func.call ")
                this.WriteBindingSymbol(entryBindingG)
                w.WriteByte('('B)
                for j = 0 to pCount - 1 do
                    if j > 0 then w.WriteAscii(", ")
                    w.WriteSsa(ws.ArgSsaScratch.[j])
                w.WriteAscii(") : (")
                for j = 0 to pCount - 1 do
                    if j > 0 then w.WriteAscii(", ")
                    writeValKind w ws.ArgKindScratch.[j]
                w.WriteAscii(") -> "); writeValKind w retK; w.WriteByte('\n'B)
                let exit32 = this.CoerceSigned(2, callS, retK, MlirValKind.I32, isUnsignedNode ts rev entryBindingG)
                w.WriteAscii("    func.return "); w.WriteSsa(exit32); w.WriteAscii(" : i32\n")
                w.WriteAscii("  }\n")
                emittedFns <- emittedFns + 1

            // Emit unified pull-based Sequence Runtime (`@__seq_invoke1`, `@__seq_invoke2`, `@__seq_make2`, `@__seq_move_next`, `@__seq_fold`, `@__seq_iter`, `@__seq_exists`, `@__seq_forall`, `@__seq_try_head`, `@__seq_try_pick`)!
            if seqCount > 0 || usesSeqRuntime then
                usesRefBoxing <- true
                // 1. `@__seq_invoke1(%env: memref<?xi8>, %a0Bits: i64) -> i64`
                nextSsa <- 0
                let env1 = this.FreshSsa()
                let a0b1 = this.FreshSsa()
                w.WriteAscii("  func.func private @__seq_invoke1("); w.WriteSsa(env1); w.WriteAscii(": memref<?xi8>, "); w.WriteSsa(a0b1); w.WriteAscii(": i64) -> i64 {\n")
                let tag1 = this.LoadBytesPortable(2, env1, 0, MlirValKind.Index)
                let res1 = this.FreshSsa()
                w.WriteAscii("    "); w.WriteSsa(res1); w.WriteAscii(" = scf.index_switch "); w.WriteSsa(tag1); w.WriteAscii(" -> i64\n")
                for ci = 0 to closureCount - 1 do
                    let lamG = ws.ClosureIds.[ci]
                    if ws.FnParamCount.[lamG] = 1 then
                        let pk0 = ws.FnParamKinds.[ws.FnParamStart.[lamG]]
                        let rk = ws.FnRetKind.[lamG]
                        w.WriteAscii("    case "); w.WriteInt(ci + 1); w.WriteAscii(" {\n")
                        let arg0 = this.EmitFromBits64(3, a0b1, pk0)
                        let cS = this.FreshSsa()
                        w.WriteAscii("      "); w.WriteSsa(cS); w.WriteAscii(" = func.call @__clos_"); w.WriteInt(lamG)
                        w.WriteByte('('B); w.WriteSsa(env1); w.WriteAscii(", "); w.WriteSsa(arg0)
                        w.WriteAscii(") : (memref<?xi8>, "); writeValKind w pk0; w.WriteAscii(") -> "); writeValKind w rk; w.WriteByte('\n'B)
                        let rBits = this.EmitToBits64(3, cS, rk)
                        w.WriteAscii("      scf.yield "); w.WriteSsa(rBits); w.WriteAscii(" : i64\n")
                        w.WriteAscii("    }\n")
                for fi = 0 to topFuncCount - 1 do
                    let fnG = ws.TopFuncs.[fi]
                    if fnG <> entryBindingG && ws.FnParamCount.[fnG] = 1 then
                        let pk0 = ws.FnParamKinds.[ws.FnParamStart.[fnG]]
                        let rk = ws.FnRetKind.[fnG]
                        w.WriteAscii("    case "); w.WriteInt(10000 + fi); w.WriteAscii(" {\n")
                        let arg0 = this.EmitFromBits64(3, a0b1, pk0)
                        let cS = this.FreshSsa()
                        w.WriteAscii("      "); w.WriteSsa(cS); w.WriteAscii(" = func.call "); this.WriteBindingSymbol(fnG)
                        w.WriteByte('('B); w.WriteSsa(arg0); w.WriteAscii(") : ("); writeValKind w pk0; w.WriteAscii(") -> "); writeValKind w rk; w.WriteByte('\n'B)
                        let rBits = this.EmitToBits64(3, cS, rk)
                        w.WriteAscii("      scf.yield "); w.WriteSsa(rBits); w.WriteAscii(" : i64\n")
                        w.WriteAscii("    }\n")
                for li = 0 to localFnCount - 1 do
                    let fnG = ws.LocalFnIds.[li]
                    if ws.FnParamCount.[fnG] = 1 then
                        let capStart = ws.LocalFnCapStart.[fnG]
                        let capCnt = ws.LocalFnCapCount.[fnG]
                        let pk0 = ws.FnParamKinds.[ws.FnParamStart.[fnG]]
                        let rk = ws.FnRetKind.[fnG]
                        w.WriteAscii("    case "); w.WriteInt(20000 + li); w.WriteAscii(" {\n")
                        let capSsas = Array.zeroCreate<int> (max 1 capCnt)
                        for k2 = 0 to capCnt - 1 do capSsas.[k2] <- this.LoadBytesPortable(3, env1, 8 + k2 * 8, ws.LiftedCapKinds.[capStart + k2])
                        let arg0 = this.EmitFromBits64(3, a0b1, pk0)
                        let cS = this.FreshSsa()
                        w.WriteAscii("      "); w.WriteSsa(cS); w.WriteAscii(" = func.call @__local_"); w.WriteInt(fnG); w.WriteByte('('B)
                        for k2 = 0 to capCnt - 1 do w.WriteSsa(capSsas.[k2]); w.WriteAscii(", ")
                        w.WriteSsa(arg0); w.WriteAscii(") : (")
                        for k2 = 0 to capCnt - 1 do writeValKind w ws.LiftedCapKinds.[capStart + k2]; w.WriteAscii(", ")
                        writeValKind w pk0; w.WriteAscii(") -> "); writeValKind w rk; w.WriteByte('\n'B)
                        let rBits = this.EmitToBits64(3, cS, rk)
                        w.WriteAscii("      scf.yield "); w.WriteSsa(rBits); w.WriteAscii(" : i64\n")
                        w.WriteAscii("    }\n")
                // Built-in first-class 1-arg helpers: `30201 = fst`, `30202 = snd`
                w.WriteAscii("    case 30201 {\n")
                let t1a = this.EmitFromBits64(3, a0b1, MlirValKind.MemRefI8)
                let v1a = this.LoadBytesPortable(3, t1a, 0, MlirValKind.I64)
                w.WriteAscii("      scf.yield "); w.WriteSsa(v1a); w.WriteAscii(" : i64\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    case 30202 {\n")
                let t1b = this.EmitFromBits64(3, a0b1, MlirValKind.MemRefI8)
                let v1b = this.LoadBytesPortable(3, t1b, 8, MlirValKind.I64)
                w.WriteAscii("      scf.yield "); w.WriteSsa(v1b); w.WriteAscii(" : i64\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    default {\n")
                let z1 = this.EmitZeroValue(3, MlirValKind.I64)
                w.WriteAscii("      scf.yield "); w.WriteSsa(z1); w.WriteAscii(" : i64\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    func.return "); w.WriteSsa(res1); w.WriteAscii(" : i64\n")
                w.WriteAscii("  }\n")

                // 2. `@__seq_invoke2(%env: memref<?xi8>, %a0Bits: i64, %a1Bits: i64) -> i64`
                nextSsa <- 0
                let env2 = this.FreshSsa()
                let a0b2 = this.FreshSsa()
                let a1b2 = this.FreshSsa()
                w.WriteAscii("  func.func private @__seq_invoke2("); w.WriteSsa(env2); w.WriteAscii(": memref<?xi8>, "); w.WriteSsa(a0b2); w.WriteAscii(": i64, "); w.WriteSsa(a1b2); w.WriteAscii(": i64) -> i64 {\n")
                let tag2 = this.LoadBytesPortable(2, env2, 0, MlirValKind.Index)
                let res2 = this.FreshSsa()
                w.WriteAscii("    "); w.WriteSsa(res2); w.WriteAscii(" = scf.index_switch "); w.WriteSsa(tag2); w.WriteAscii(" -> i64\n")
                for ci = 0 to closureCount - 1 do
                    let lamG = ws.ClosureIds.[ci]
                    if ws.FnParamCount.[lamG] = 2 then
                        let pStart = ws.FnParamStart.[lamG]
                        let pk0 = ws.FnParamKinds.[pStart]
                        let pk1 = ws.FnParamKinds.[pStart + 1]
                        let rk = ws.FnRetKind.[lamG]
                        w.WriteAscii("    case "); w.WriteInt(ci + 1); w.WriteAscii(" {\n")
                        let arg0 = this.EmitFromBits64(3, a0b2, pk0)
                        let arg1 = this.EmitFromBits64(3, a1b2, pk1)
                        let cS = this.FreshSsa()
                        w.WriteAscii("      "); w.WriteSsa(cS); w.WriteAscii(" = func.call @__clos_"); w.WriteInt(lamG)
                        w.WriteByte('('B); w.WriteSsa(env2); w.WriteAscii(", "); w.WriteSsa(arg0); w.WriteAscii(", "); w.WriteSsa(arg1)
                        w.WriteAscii(") : (memref<?xi8>, "); writeValKind w pk0; w.WriteAscii(", "); writeValKind w pk1; w.WriteAscii(") -> "); writeValKind w rk; w.WriteByte('\n'B)
                        let rBits = this.EmitToBits64(3, cS, rk)
                        w.WriteAscii("      scf.yield "); w.WriteSsa(rBits); w.WriteAscii(" : i64\n")
                        w.WriteAscii("    }\n")
                for fi = 0 to topFuncCount - 1 do
                    let fnG = ws.TopFuncs.[fi]
                    if fnG <> entryBindingG && ws.FnParamCount.[fnG] = 2 then
                        let pStart = ws.FnParamStart.[fnG]
                        let pk0 = ws.FnParamKinds.[pStart]
                        let pk1 = ws.FnParamKinds.[pStart + 1]
                        let rk = ws.FnRetKind.[fnG]
                        w.WriteAscii("    case "); w.WriteInt(10000 + fi); w.WriteAscii(" {\n")
                        let arg0 = this.EmitFromBits64(3, a0b2, pk0)
                        let arg1 = this.EmitFromBits64(3, a1b2, pk1)
                        let cS = this.FreshSsa()
                        w.WriteAscii("      "); w.WriteSsa(cS); w.WriteAscii(" = func.call "); this.WriteBindingSymbol(fnG)
                        w.WriteByte('('B); w.WriteSsa(arg0); w.WriteAscii(", "); w.WriteSsa(arg1); w.WriteAscii(") : (")
                        writeValKind w pk0; w.WriteAscii(", "); writeValKind w pk1; w.WriteAscii(") -> "); writeValKind w rk; w.WriteByte('\n'B)
                        let rBits = this.EmitToBits64(3, cS, rk)
                        w.WriteAscii("      scf.yield "); w.WriteSsa(rBits); w.WriteAscii(" : i64\n")
                        w.WriteAscii("    }\n")
                // Built-in first-class 2-arg helpers: `30203 = max`, `30204 = min`
                w.WriteAscii("    case 30203 {\n")
                let mx2 = this.FreshSsa()
                w.WriteAscii("      "); w.WriteSsa(mx2); w.WriteAscii(" = arith.maxsi "); w.WriteSsa(a0b2); w.WriteAscii(", "); w.WriteSsa(a1b2); w.WriteAscii(" : i64\n")
                w.WriteAscii("      scf.yield "); w.WriteSsa(mx2); w.WriteAscii(" : i64\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    case 30204 {\n")
                let mn2 = this.FreshSsa()
                w.WriteAscii("      "); w.WriteSsa(mn2); w.WriteAscii(" = arith.minsi "); w.WriteSsa(a0b2); w.WriteAscii(", "); w.WriteSsa(a1b2); w.WriteAscii(" : i64\n")
                w.WriteAscii("      scf.yield "); w.WriteSsa(mn2); w.WriteAscii(" : i64\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    default {\n")
                let z2 = this.EmitZeroValue(3, MlirValKind.I64)
                w.WriteAscii("      scf.yield "); w.WriteSsa(z2); w.WriteAscii(" : i64\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    func.return "); w.WriteSsa(res2); w.WriteAscii(" : i64\n")
                w.WriteAscii("  }\n")

                // 3. `@__seq_make2(%tag: i64, %a0: i64, %a1: i64) -> memref<?xi8>`
                w.WriteAscii("  func.func private @__seq_make2(%tag: i64, %a0: i64, %a1: i64) -> memref<?xi8> {\n")
                w.WriteAscii("    %raw = memref.alloc() : memref<32xi8>\n")
                w.WriteAscii("    %buf = memref.cast %raw : memref<32xi8> to memref<?xi8>\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                w.WriteAscii("    %c16 = arith.constant 16 : index\n")
                w.WriteAscii("    %v0 = memref.view %buf[%c0][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    memref.store %tag, %v0[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %v1 = memref.view %buf[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    memref.store %a0, %v1[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %v2 = memref.view %buf[%c16][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    memref.store %a1, %v2[%c0] : memref<1xi64>\n")
                w.WriteAscii("    func.return %buf : memref<?xi8>\n")
                w.WriteAscii("  }\n")

                // 4. `@__seq_move_next(%desc: memref<?xi8>, %frame: memref<?xi8>) -> i1`
                nextSsa <- 0
                let dArg = this.FreshSsa()
                let fArg = this.FreshSsa()
                w.WriteAscii("  func.func private @__seq_move_next("); w.WriteSsa(dArg); w.WriteAscii(": memref<?xi8>, "); w.WriteSsa(fArg); w.WriteAscii(": memref<?xi8>) -> i1 {\n")
                let dTag = this.LoadBytesPortable(2, dArg, 0, MlirValKind.Index)
                let mnRes = this.FreshSsa()
                w.WriteAscii("    "); w.WriteSsa(mnRes); w.WriteAscii(" = scf.index_switch "); w.WriteSsa(dTag); w.WriteAscii(" -> i1\n")
                for si = 0 to seqCount - 1 do
                    let seqG = ws.SeqIds.[si]
                    w.WriteAscii("    case "); w.WriteInt(si + 1); w.WriteAscii(" {\n")
                    let r = this.FreshSsa()
                    w.WriteAscii("      "); w.WriteSsa(r); w.WriteAscii(" = func.call @__seq_next_"); w.WriteInt(seqG)
                    w.WriteByte('('B); w.WriteSsa(dArg); w.WriteAscii(", "); w.WriteSsa(fArg); w.WriteAscii(") : (memref<?xi8>, memref<?xi8>) -> i1\n")
                    w.WriteAscii("      scf.yield "); w.WriteSsa(r); w.WriteAscii(" : i1\n")
                    w.WriteAscii("    }\n")
                // case 1001: Seq.map(fn, src)
                w.WriteAscii("    case 1001 {\n")
                let r1001 = this.FreshSsa()
                w.WriteAscii("      "); w.WriteSsa(r1001); w.WriteAscii(" = func.call @__seq_next_map("); w.WriteSsa(dArg); w.WriteAscii(", "); w.WriteSsa(fArg); w.WriteAscii(") : (memref<?xi8>, memref<?xi8>) -> i1\n")
                w.WriteAscii("      scf.yield "); w.WriteSsa(r1001); w.WriteAscii(" : i1\n")
                w.WriteAscii("    }\n")
                // case 1002: Seq.filter(pred, src)
                w.WriteAscii("    case 1002 {\n")
                let r1002 = this.FreshSsa()
                w.WriteAscii("      "); w.WriteSsa(r1002); w.WriteAscii(" = func.call @__seq_next_filter("); w.WriteSsa(dArg); w.WriteAscii(", "); w.WriteSsa(fArg); w.WriteAscii(") : (memref<?xi8>, memref<?xi8>) -> i1\n")
                w.WriteAscii("      scf.yield "); w.WriteSsa(r1002); w.WriteAscii(" : i1\n")
                w.WriteAscii("    }\n")
                // case 1003: Seq.take(n, src)
                w.WriteAscii("    case 1003 {\n")
                let r1003 = this.FreshSsa()
                w.WriteAscii("      "); w.WriteSsa(r1003); w.WriteAscii(" = func.call @__seq_next_take("); w.WriteSsa(dArg); w.WriteAscii(", "); w.WriteSsa(fArg); w.WriteAscii(") : (memref<?xi8>, memref<?xi8>) -> i1\n")
                w.WriteAscii("      scf.yield "); w.WriteSsa(r1003); w.WriteAscii(" : i1\n")
                w.WriteAscii("    }\n")
                // case 1004: Seq.append(s1, s2)
                w.WriteAscii("    case 1004 {\n")
                let r1004 = this.FreshSsa()
                w.WriteAscii("      "); w.WriteSsa(r1004); w.WriteAscii(" = func.call @__seq_next_append("); w.WriteSsa(dArg); w.WriteAscii(", "); w.WriteSsa(fArg); w.WriteAscii(") : (memref<?xi8>, memref<?xi8>) -> i1\n")
                w.WriteAscii("      scf.yield "); w.WriteSsa(r1004); w.WriteAscii(" : i1\n")
                w.WriteAscii("    }\n")
                // case 1005: Seq.collect(fn, src)
                w.WriteAscii("    case 1005 {\n")
                let r1005 = this.FreshSsa()
                w.WriteAscii("      "); w.WriteSsa(r1005); w.WriteAscii(" = func.call @__seq_next_collect("); w.WriteSsa(dArg); w.WriteAscii(", "); w.WriteSsa(fArg); w.WriteAscii(") : (memref<?xi8>, memref<?xi8>) -> i1\n")
                w.WriteAscii("      scf.yield "); w.WriteSsa(r1005); w.WriteAscii(" : i1\n")
                w.WriteAscii("    }\n")
                // case 1010: ListCons (unified list-as-seq iteration!)
                w.WriteAscii("    case 1010 {\n")
                let r1010 = this.FreshSsa()
                w.WriteAscii("      "); w.WriteSsa(r1010); w.WriteAscii(" = func.call @__seq_next_list("); w.WriteSsa(dArg); w.WriteAscii(", "); w.WriteSsa(fArg); w.WriteAscii(") : (memref<?xi8>, memref<?xi8>) -> i1\n")
                w.WriteAscii("      scf.yield "); w.WriteSsa(r1010); w.WriteAscii(" : i1\n")
                w.WriteAscii("    }\n")
                // case 1013: Map.keys, case 1014: Map.values
                w.WriteAscii("    case 1013 {\n")
                let c8k = this.FreshSsa()
                w.WriteAscii("      "); w.WriteSsa(c8k); w.WriteAscii(" = arith.constant 8 : index\n")
                let r1013 = this.FreshSsa()
                w.WriteAscii("      "); w.WriteSsa(r1013); w.WriteAscii(" = func.call @__seq_next_map_kv("); w.WriteSsa(dArg); w.WriteAscii(", "); w.WriteSsa(fArg); w.WriteAscii(", "); w.WriteSsa(c8k); w.WriteAscii(") : (memref<?xi8>, memref<?xi8>, index) -> i1\n")
                w.WriteAscii("      scf.yield "); w.WriteSsa(r1013); w.WriteAscii(" : i1\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    case 1014 {\n")
                let c16v = this.FreshSsa()
                w.WriteAscii("      "); w.WriteSsa(c16v); w.WriteAscii(" = arith.constant 16 : index\n")
                let r1014 = this.FreshSsa()
                w.WriteAscii("      "); w.WriteSsa(r1014); w.WriteAscii(" = func.call @__seq_next_map_kv("); w.WriteSsa(dArg); w.WriteAscii(", "); w.WriteSsa(fArg); w.WriteAscii(", "); w.WriteSsa(c16v); w.WriteAscii(") : (memref<?xi8>, memref<?xi8>, index) -> i1\n")
                w.WriteAscii("      scf.yield "); w.WriteSsa(r1014); w.WriteAscii(" : i1\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    default {\n")
                let zf = this.EmitZeroValue(3, MlirValKind.I1)
                w.WriteAscii("      scf.yield "); w.WriteSsa(zf); w.WriteAscii(" : i1\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    func.return "); w.WriteSsa(mnRes); w.WriteAscii(" : i1\n")
                w.WriteAscii("  }\n")

                // 5. Combinator steppers & consumers (100% portable MLIR!)
                w.WriteAscii("  func.func private @__seq_alloc_frame() -> memref<?xi8> {\n")
                w.WriteAscii("    %raw = memref.alloc() : memref<256xi8>\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c256 = arith.constant 256 : index\n")
                w.WriteAscii("    %c1 = arith.constant 1 : index\n")
                w.WriteAscii("    %z8 = arith.constant 0 : i8\n")
                w.WriteAscii("    scf.for %i = %c0 to %c256 step %c1 {\n")
                w.WriteAscii("      memref.store %z8, %raw[%i] : memref<256xi8>\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %f = memref.cast %raw : memref<256xi8> to memref<?xi8>\n")
                w.WriteAscii("    func.return %f : memref<?xi8>\n")
                w.WriteAscii("  }\n")
                w.WriteAscii("  func.func private @__seq_next_map(%desc: memref<?xi8>, %frame: memref<?xi8>) -> i1 {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                w.WriteAscii("    %c16 = arith.constant 16 : index\n")
                w.WriteAscii("    %z64 = arith.constant 0 : i64\n")
                w.WriteAscii("    %o64 = arith.constant 1 : i64\n")
                w.WriteAscii("    %stV = memref.view %frame[%c0][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    %st = memref.load %stV[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %needInit = arith.cmpi eq, %st, %z64 : i64\n")
                w.WriteAscii("    %sfSlot = memref.view %frame[%c16][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    scf.if %needInit {\n")
                w.WriteAscii("      %sf = func.call @__seq_alloc_frame() : () -> memref<?xi8>\n")
                w.WriteAscii("      %sfH = func.call @__phg_box_ref(%sf) : (memref<?xi8>) -> i64\n")
                w.WriteAscii("      memref.store %sfH, %sfSlot[%c0] : memref<1xi64>\n")
                w.WriteAscii("      memref.store %o64, %stV[%c0] : memref<1xi64>\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %fnV = memref.view %desc[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    %fnH = memref.load %fnV[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %fnB = func.call @__phg_unbox_ref(%fnH) : (i64) -> memref<?xi8>\n")
                w.WriteAscii("    %srcV = memref.view %desc[%c16][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    %srcH = memref.load %srcV[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %srcB = func.call @__phg_unbox_ref(%srcH) : (i64) -> memref<?xi8>\n")
                w.WriteAscii("    %sfH2 = memref.load %sfSlot[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %sfB = func.call @__phg_unbox_ref(%sfH2) : (i64) -> memref<?xi8>\n")
                w.WriteAscii("    %ok = func.call @__seq_move_next(%srcB, %sfB) : (memref<?xi8>, memref<?xi8>) -> i1\n")
                w.WriteAscii("    scf.if %ok {\n")
                w.WriteAscii("      %inV = memref.view %sfB[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("      %inB = memref.load %inV[%c0] : memref<1xi64>\n")
                w.WriteAscii("      %outB = func.call @__seq_invoke1(%fnB, %inB) : (memref<?xi8>, i64) -> i64\n")
                w.WriteAscii("      %outV = memref.view %frame[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("      memref.store %outB, %outV[%c0] : memref<1xi64>\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    func.return %ok : i1\n")
                w.WriteAscii("  }\n")
                w.WriteAscii("  func.func private @__seq_next_filter(%desc: memref<?xi8>, %frame: memref<?xi8>) -> i1 {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                w.WriteAscii("    %c16 = arith.constant 16 : index\n")
                w.WriteAscii("    %z64 = arith.constant 0 : i64\n")
                w.WriteAscii("    %o64 = arith.constant 1 : i64\n")
                w.WriteAscii("    %stV = memref.view %frame[%c0][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    %st = memref.load %stV[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %needInit = arith.cmpi eq, %st, %z64 : i64\n")
                w.WriteAscii("    %sfSlot = memref.view %frame[%c16][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    scf.if %needInit {\n")
                w.WriteAscii("      %sf = func.call @__seq_alloc_frame() : () -> memref<?xi8>\n")
                w.WriteAscii("      %sfH = func.call @__phg_box_ref(%sf) : (memref<?xi8>) -> i64\n")
                w.WriteAscii("      memref.store %sfH, %sfSlot[%c0] : memref<1xi64>\n")
                w.WriteAscii("      memref.store %o64, %stV[%c0] : memref<1xi64>\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %fnV = memref.view %desc[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    %fnH = memref.load %fnV[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %fnB = func.call @__phg_unbox_ref(%fnH) : (i64) -> memref<?xi8>\n")
                w.WriteAscii("    %srcV = memref.view %desc[%c16][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    %srcH = memref.load %srcV[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %srcB = func.call @__phg_unbox_ref(%srcH) : (i64) -> memref<?xi8>\n")
                w.WriteAscii("    %sfH2 = memref.load %sfSlot[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %sfB = func.call @__phg_unbox_ref(%sfH2) : (i64) -> memref<?xi8>\n")
                w.WriteAscii("    %done = memref.alloca() : memref<i1>\n")
                w.WriteAscii("    %found = memref.alloca() : memref<i1>\n")
                w.WriteAscii("    %f0 = arith.constant false\n")
                w.WriteAscii("    %t0 = arith.constant true\n")
                w.WriteAscii("    memref.store %f0, %done[] : memref<i1>\n")
                w.WriteAscii("    memref.store %f0, %found[] : memref<i1>\n")
                w.WriteAscii("    scf.while : () -> () {\n")
                w.WriteAscii("      %d = memref.load %done[] : memref<i1>\n")
                w.WriteAscii("      %nd = arith.xori %d, %t0 : i1\n")
                w.WriteAscii("      scf.condition(%nd)\n")
                w.WriteAscii("    } do {\n")
                w.WriteAscii("      %ok = func.call @__seq_move_next(%srcB, %sfB) : (memref<?xi8>, memref<?xi8>) -> i1\n")
                w.WriteAscii("      scf.if %ok {\n")
                w.WriteAscii("        %inV = memref.view %sfB[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("        %inB = memref.load %inV[%c0] : memref<1xi64>\n")
                w.WriteAscii("        %pr = func.call @__seq_invoke1(%fnB, %inB) : (memref<?xi8>, i64) -> i64\n")
                w.WriteAscii("        %keep = arith.cmpi ne, %pr, %z64 : i64\n")
                w.WriteAscii("        scf.if %keep {\n")
                w.WriteAscii("          %outV = memref.view %frame[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("          memref.store %inB, %outV[%c0] : memref<1xi64>\n")
                w.WriteAscii("          memref.store %t0, %found[] : memref<i1>\n")
                w.WriteAscii("          memref.store %t0, %done[] : memref<i1>\n")
                w.WriteAscii("        }\n")
                w.WriteAscii("      } else {\n")
                w.WriteAscii("        memref.store %t0, %done[] : memref<i1>\n")
                w.WriteAscii("      }\n")
                w.WriteAscii("      scf.yield\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %res = memref.load %found[] : memref<i1>\n")
                w.WriteAscii("    func.return %res : i1\n")
                w.WriteAscii("  }\n")
                w.WriteAscii("  func.func private @__seq_next_take(%desc: memref<?xi8>, %frame: memref<?xi8>) -> i1 {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                w.WriteAscii("    %c16 = arith.constant 16 : index\n")
                w.WriteAscii("    %c24 = arith.constant 24 : index\n")
                w.WriteAscii("    %z64 = arith.constant 0 : i64\n")
                w.WriteAscii("    %o64 = arith.constant 1 : i64\n")
                w.WriteAscii("    %stV = memref.view %frame[%c0][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    %st = memref.load %stV[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %needInit = arith.cmpi eq, %st, %z64 : i64\n")
                w.WriteAscii("    %sfSlot = memref.view %frame[%c16][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    %remSlot = memref.view %frame[%c24][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    scf.if %needInit {\n")
                w.WriteAscii("      %sf = func.call @__seq_alloc_frame() : () -> memref<?xi8>\n")
                w.WriteAscii("      %sfH = func.call @__phg_box_ref(%sf) : (memref<?xi8>) -> i64\n")
                w.WriteAscii("      memref.store %sfH, %sfSlot[%c0] : memref<1xi64>\n")
                w.WriteAscii("      %nV = memref.view %desc[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("      %n = memref.load %nV[%c0] : memref<1xi64>\n")
                w.WriteAscii("      memref.store %n, %remSlot[%c0] : memref<1xi64>\n")
                w.WriteAscii("      memref.store %o64, %stV[%c0] : memref<1xi64>\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %rem = memref.load %remSlot[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %hasRem = arith.cmpi sgt, %rem, %z64 : i64\n")
                w.WriteAscii("    %res = scf.if %hasRem -> (i1) {\n")
                w.WriteAscii("      %nextRem = arith.subi %rem, %o64 : i64\n")
                w.WriteAscii("      memref.store %nextRem, %remSlot[%c0] : memref<1xi64>\n")
                w.WriteAscii("      %srcV = memref.view %desc[%c16][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("      %srcH = memref.load %srcV[%c0] : memref<1xi64>\n")
                w.WriteAscii("      %srcB = func.call @__phg_unbox_ref(%srcH) : (i64) -> memref<?xi8>\n")
                w.WriteAscii("      %sfH2 = memref.load %sfSlot[%c0] : memref<1xi64>\n")
                w.WriteAscii("      %sfB = func.call @__phg_unbox_ref(%sfH2) : (i64) -> memref<?xi8>\n")
                w.WriteAscii("      %ok = func.call @__seq_move_next(%srcB, %sfB) : (memref<?xi8>, memref<?xi8>) -> i1\n")
                w.WriteAscii("      scf.if %ok {\n")
                w.WriteAscii("        %inV = memref.view %sfB[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("        %inB = memref.load %inV[%c0] : memref<1xi64>\n")
                w.WriteAscii("        %outV = memref.view %frame[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("        memref.store %inB, %outV[%c0] : memref<1xi64>\n")
                w.WriteAscii("      }\n")
                w.WriteAscii("      scf.yield %ok : i1\n")
                w.WriteAscii("    } else {\n")
                w.WriteAscii("      %f0 = arith.constant false\n")
                w.WriteAscii("      scf.yield %f0 : i1\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    func.return %res : i1\n")
                w.WriteAscii("  }\n")
                w.WriteAscii("  func.func private @__seq_next_append(%desc: memref<?xi8>, %frame: memref<?xi8>) -> i1 {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                w.WriteAscii("    %c16 = arith.constant 16 : index\n")
                w.WriteAscii("    %z64 = arith.constant 0 : i64\n")
                w.WriteAscii("    %o64 = arith.constant 1 : i64\n")
                w.WriteAscii("    %two64 = arith.constant 2 : i64\n")
                w.WriteAscii("    %three64 = arith.constant 3 : i64\n")
                w.WriteAscii("    %stV = memref.view %frame[%c0][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    %sfSlot = memref.view %frame[%c16][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    %st0 = memref.load %stV[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %is0 = arith.cmpi eq, %st0, %z64 : i64\n")
                w.WriteAscii("    scf.if %is0 {\n")
                w.WriteAscii("      %sf = func.call @__seq_alloc_frame() : () -> memref<?xi8>\n")
                w.WriteAscii("      %sfH = func.call @__phg_box_ref(%sf) : (memref<?xi8>) -> i64\n")
                w.WriteAscii("      memref.store %sfH, %sfSlot[%c0] : memref<1xi64>\n")
                w.WriteAscii("      memref.store %o64, %stV[%c0] : memref<1xi64>\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %st1 = memref.load %stV[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %is1 = arith.cmpi eq, %st1, %o64 : i64\n")
                w.WriteAscii("    %sfH2 = memref.load %sfSlot[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %sfB = func.call @__phg_unbox_ref(%sfH2) : (i64) -> memref<?xi8>\n")
                w.WriteAscii("    %r1 = scf.if %is1 -> (i1) {\n")
                w.WriteAscii("      %s1V = memref.view %desc[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("      %s1H = memref.load %s1V[%c0] : memref<1xi64>\n")
                w.WriteAscii("      %s1B = func.call @__phg_unbox_ref(%s1H) : (i64) -> memref<?xi8>\n")
                w.WriteAscii("      %ok1 = func.call @__seq_move_next(%s1B, %sfB) : (memref<?xi8>, memref<?xi8>) -> i1\n")
                w.WriteAscii("      scf.if %ok1 {\n")
                w.WriteAscii("        %inV = memref.view %sfB[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("        %inB = memref.load %inV[%c0] : memref<1xi64>\n")
                w.WriteAscii("        %outV = memref.view %frame[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("        memref.store %inB, %outV[%c0] : memref<1xi64>\n")
                w.WriteAscii("      } else {\n")
                w.WriteAscii("        %sfSt = memref.view %sfB[%c0][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("        memref.store %z64, %sfSt[%c0] : memref<1xi64>\n")
                w.WriteAscii("        memref.store %two64, %stV[%c0] : memref<1xi64>\n")
                w.WriteAscii("      }\n")
                w.WriteAscii("      scf.yield %ok1 : i1\n")
                w.WriteAscii("    } else {\n")
                w.WriteAscii("      %f0 = arith.constant false\n")
                w.WriteAscii("      scf.yield %f0 : i1\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %res = scf.if %r1 -> (i1) {\n")
                w.WriteAscii("      %t0 = arith.constant true\n")
                w.WriteAscii("      scf.yield %t0 : i1\n")
                w.WriteAscii("    } else {\n")
                w.WriteAscii("      %st2 = memref.load %stV[%c0] : memref<1xi64>\n")
                w.WriteAscii("      %is2 = arith.cmpi eq, %st2, %two64 : i64\n")
                w.WriteAscii("      %r2 = scf.if %is2 -> (i1) {\n")
                w.WriteAscii("        %s2V = memref.view %desc[%c16][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("        %s2H = memref.load %s2V[%c0] : memref<1xi64>\n")
                w.WriteAscii("        %s2B = func.call @__phg_unbox_ref(%s2H) : (i64) -> memref<?xi8>\n")
                w.WriteAscii("        %ok2 = func.call @__seq_move_next(%s2B, %sfB) : (memref<?xi8>, memref<?xi8>) -> i1\n")
                w.WriteAscii("        scf.if %ok2 {\n")
                w.WriteAscii("          %inV = memref.view %sfB[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("          %inB = memref.load %inV[%c0] : memref<1xi64>\n")
                w.WriteAscii("          %outV = memref.view %frame[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("          memref.store %inB, %outV[%c0] : memref<1xi64>\n")
                w.WriteAscii("        } else {\n")
                w.WriteAscii("          memref.store %three64, %stV[%c0] : memref<1xi64>\n")
                w.WriteAscii("        }\n")
                w.WriteAscii("        scf.yield %ok2 : i1\n")
                w.WriteAscii("      } else {\n")
                w.WriteAscii("        %f1 = arith.constant false\n")
                w.WriteAscii("        scf.yield %f1 : i1\n")
                w.WriteAscii("      }\n")
                w.WriteAscii("      scf.yield %r2 : i1\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    func.return %res : i1\n")
                w.WriteAscii("  }\n")
                w.WriteAscii("  func.func private @__seq_next_collect(%desc: memref<?xi8>, %frame: memref<?xi8>) -> i1 {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                w.WriteAscii("    %c16 = arith.constant 16 : index\n")
                w.WriteAscii("    %c24 = arith.constant 24 : index\n")
                w.WriteAscii("    %c32 = arith.constant 32 : index\n")
                w.WriteAscii("    %z64 = arith.constant 0 : i64\n")
                w.WriteAscii("    %o64 = arith.constant 1 : i64\n")
                w.WriteAscii("    %two64 = arith.constant 2 : i64\n")
                w.WriteAscii("    %three64 = arith.constant 3 : i64\n")
                w.WriteAscii("    %stV = memref.view %frame[%c0][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    %sfSlot = memref.view %frame[%c16][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    %idSlot = memref.view %frame[%c24][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    %ifSlot = memref.view %frame[%c32][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    %st0 = memref.load %stV[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %is0 = arith.cmpi eq, %st0, %z64 : i64\n")
                w.WriteAscii("    scf.if %is0 {\n")
                w.WriteAscii("      %sf = func.call @__seq_alloc_frame() : () -> memref<?xi8>\n")
                w.WriteAscii("      %sfH = func.call @__phg_box_ref(%sf) : (memref<?xi8>) -> i64\n")
                w.WriteAscii("      memref.store %sfH, %sfSlot[%c0] : memref<1xi64>\n")
                w.WriteAscii("      memref.store %o64, %stV[%c0] : memref<1xi64>\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %fnV = memref.view %desc[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    %fnH = memref.load %fnV[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %fnB = func.call @__phg_unbox_ref(%fnH) : (i64) -> memref<?xi8>\n")
                w.WriteAscii("    %srcV = memref.view %desc[%c16][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    %srcH = memref.load %srcV[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %srcB = func.call @__phg_unbox_ref(%srcH) : (i64) -> memref<?xi8>\n")
                w.WriteAscii("    %sfH2 = memref.load %sfSlot[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %sfB = func.call @__phg_unbox_ref(%sfH2) : (i64) -> memref<?xi8>\n")
                w.WriteAscii("    %done = memref.alloca() : memref<i1>\n")
                w.WriteAscii("    %found = memref.alloca() : memref<i1>\n")
                w.WriteAscii("    %f0 = arith.constant false\n")
                w.WriteAscii("    %t0 = arith.constant true\n")
                w.WriteAscii("    memref.store %f0, %done[] : memref<i1>\n")
                w.WriteAscii("    memref.store %f0, %found[] : memref<i1>\n")
                w.WriteAscii("    scf.while : () -> () {\n")
                w.WriteAscii("      %d = memref.load %done[] : memref<i1>\n")
                w.WriteAscii("      %nd = arith.xori %d, %t0 : i1\n")
                w.WriteAscii("      scf.condition(%nd)\n")
                w.WriteAscii("    } do {\n")
                w.WriteAscii("      %st = memref.load %stV[%c0] : memref<1xi64>\n")
                w.WriteAscii("      %is2 = arith.cmpi eq, %st, %two64 : i64\n")
                w.WriteAscii("      scf.if %is2 {\n")
                w.WriteAscii("        %idH = memref.load %idSlot[%c0] : memref<1xi64>\n")
                w.WriteAscii("        %idB = func.call @__phg_unbox_ref(%idH) : (i64) -> memref<?xi8>\n")
                w.WriteAscii("        %ifH = memref.load %ifSlot[%c0] : memref<1xi64>\n")
                w.WriteAscii("        %ifB = func.call @__phg_unbox_ref(%ifH) : (i64) -> memref<?xi8>\n")
                w.WriteAscii("        %okI = func.call @__seq_move_next(%idB, %ifB) : (memref<?xi8>, memref<?xi8>) -> i1\n")
                w.WriteAscii("        scf.if %okI {\n")
                w.WriteAscii("          %inV = memref.view %ifB[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("          %inB = memref.load %inV[%c0] : memref<1xi64>\n")
                w.WriteAscii("          %outV = memref.view %frame[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("          memref.store %inB, %outV[%c0] : memref<1xi64>\n")
                w.WriteAscii("          memref.store %t0, %found[] : memref<i1>\n")
                w.WriteAscii("          memref.store %t0, %done[] : memref<i1>\n")
                w.WriteAscii("        } else {\n")
                w.WriteAscii("          memref.store %o64, %stV[%c0] : memref<1xi64>\n")
                w.WriteAscii("        }\n")
                w.WriteAscii("      } else {\n")
                w.WriteAscii("        %is1 = arith.cmpi eq, %st, %o64 : i64\n")
                w.WriteAscii("        scf.if %is1 {\n")
                w.WriteAscii("          %okO = func.call @__seq_move_next(%srcB, %sfB) : (memref<?xi8>, memref<?xi8>) -> i1\n")
                w.WriteAscii("          scf.if %okO {\n")
                w.WriteAscii("            %oV = memref.view %sfB[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("            %oB = memref.load %oV[%c0] : memref<1xi64>\n")
                w.WriteAscii("            %childH = func.call @__seq_invoke1(%fnB, %oB) : (memref<?xi8>, i64) -> i64\n")
                w.WriteAscii("            memref.store %childH, %idSlot[%c0] : memref<1xi64>\n")
                w.WriteAscii("            %cf = func.call @__seq_alloc_frame() : () -> memref<?xi8>\n")
                w.WriteAscii("            %cfH = func.call @__phg_box_ref(%cf) : (memref<?xi8>) -> i64\n")
                w.WriteAscii("            memref.store %cfH, %ifSlot[%c0] : memref<1xi64>\n")
                w.WriteAscii("            memref.store %two64, %stV[%c0] : memref<1xi64>\n")
                w.WriteAscii("          } else {\n")
                w.WriteAscii("            memref.store %three64, %stV[%c0] : memref<1xi64>\n")
                w.WriteAscii("            memref.store %t0, %done[] : memref<i1>\n")
                w.WriteAscii("          }\n")
                w.WriteAscii("        } else {\n")
                w.WriteAscii("          memref.store %t0, %done[] : memref<i1>\n")
                w.WriteAscii("        }\n")
                w.WriteAscii("      }\n")
                w.WriteAscii("      scf.yield\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %res = memref.load %found[] : memref<i1>\n")
                w.WriteAscii("    func.return %res : i1\n")
                w.WriteAscii("  }\n")
                // 6. Eager consumers: @__seq_fold, @__seq_iter, @__seq_exists, @__seq_forall, @__seq_try_head, @__seq_try_pick
                w.WriteAscii("  func.func private @__seq_fold(%fn: memref<?xi8>, %initBits: i64, %src: memref<?xi8>) -> i64 {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                w.WriteAscii("    %f = func.call @__seq_alloc_frame() : () -> memref<?xi8>\n")
                w.WriteAscii("    %acc = memref.alloca() : memref<i64>\n")
                w.WriteAscii("    memref.store %initBits, %acc[] : memref<i64>\n")
                w.WriteAscii("    scf.while : () -> () {\n")
                w.WriteAscii("      %ok = func.call @__seq_move_next(%src, %f) : (memref<?xi8>, memref<?xi8>) -> i1\n")
                w.WriteAscii("      scf.condition(%ok)\n")
                w.WriteAscii("    } do {\n")
                w.WriteAscii("      %curS = memref.load %acc[] : memref<i64>\n")
                w.WriteAscii("      %v = memref.view %f[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("      %el = memref.load %v[%c0] : memref<1xi64>\n")
                w.WriteAscii("      %nx = func.call @__seq_invoke2(%fn, %curS, %el) : (memref<?xi8>, i64, i64) -> i64\n")
                w.WriteAscii("      memref.store %nx, %acc[] : memref<i64>\n")
                w.WriteAscii("      scf.yield\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %r = memref.load %acc[] : memref<i64>\n")
                w.WriteAscii("    func.return %r : i64\n")
                w.WriteAscii("  }\n")
                w.WriteAscii("  func.func private @__seq_iter(%fn: memref<?xi8>, %src: memref<?xi8>) -> i32 {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                w.WriteAscii("    %f = func.call @__seq_alloc_frame() : () -> memref<?xi8>\n")
                w.WriteAscii("    scf.while : () -> () {\n")
                w.WriteAscii("      %ok = func.call @__seq_move_next(%src, %f) : (memref<?xi8>, memref<?xi8>) -> i1\n")
                w.WriteAscii("      scf.condition(%ok)\n")
                w.WriteAscii("    } do {\n")
                w.WriteAscii("      %v = memref.view %f[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("      %el = memref.load %v[%c0] : memref<1xi64>\n")
                w.WriteAscii("      %ig = func.call @__seq_invoke1(%fn, %el) : (memref<?xi8>, i64) -> i64\n")
                w.WriteAscii("      scf.yield\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %z32 = arith.constant 0 : i32\n")
                w.WriteAscii("    func.return %z32 : i32\n")
                w.WriteAscii("  }\n")
                w.WriteAscii("  func.func private @__seq_exists(%pred: memref<?xi8>, %src: memref<?xi8>) -> i1 {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                w.WriteAscii("    %z64 = arith.constant 0 : i64\n")
                w.WriteAscii("    %f0 = arith.constant false\n")
                w.WriteAscii("    %t0 = arith.constant true\n")
                w.WriteAscii("    %f = func.call @__seq_alloc_frame() : () -> memref<?xi8>\n")
                w.WriteAscii("    %done = memref.alloca() : memref<i1>\n")
                w.WriteAscii("    %res = memref.alloca() : memref<i1>\n")
                w.WriteAscii("    memref.store %f0, %done[] : memref<i1>\n")
                w.WriteAscii("    memref.store %f0, %res[] : memref<i1>\n")
                w.WriteAscii("    scf.while : () -> () {\n")
                w.WriteAscii("      %d = memref.load %done[] : memref<i1>\n")
                w.WriteAscii("      %nd = arith.xori %d, %t0 : i1\n")
                w.WriteAscii("      scf.condition(%nd)\n")
                w.WriteAscii("    } do {\n")
                w.WriteAscii("      %ok = func.call @__seq_move_next(%src, %f) : (memref<?xi8>, memref<?xi8>) -> i1\n")
                w.WriteAscii("      scf.if %ok {\n")
                w.WriteAscii("        %v = memref.view %f[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("        %el = memref.load %v[%c0] : memref<1xi64>\n")
                w.WriteAscii("        %pr = func.call @__seq_invoke1(%pred, %el) : (memref<?xi8>, i64) -> i64\n")
                w.WriteAscii("        %hit = arith.cmpi ne, %pr, %z64 : i64\n")
                w.WriteAscii("        scf.if %hit {\n")
                w.WriteAscii("          memref.store %t0, %res[] : memref<i1>\n")
                w.WriteAscii("          memref.store %t0, %done[] : memref<i1>\n")
                w.WriteAscii("        }\n")
                w.WriteAscii("      } else {\n")
                w.WriteAscii("        memref.store %t0, %done[] : memref<i1>\n")
                w.WriteAscii("      }\n")
                w.WriteAscii("      scf.yield\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %r = memref.load %res[] : memref<i1>\n")
                w.WriteAscii("    func.return %r : i1\n")
                w.WriteAscii("  }\n")
                w.WriteAscii("  func.func private @__seq_forall(%pred: memref<?xi8>, %src: memref<?xi8>) -> i1 {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                w.WriteAscii("    %z64 = arith.constant 0 : i64\n")
                w.WriteAscii("    %f0 = arith.constant false\n")
                w.WriteAscii("    %t0 = arith.constant true\n")
                w.WriteAscii("    %f = func.call @__seq_alloc_frame() : () -> memref<?xi8>\n")
                w.WriteAscii("    %done = memref.alloca() : memref<i1>\n")
                w.WriteAscii("    %res = memref.alloca() : memref<i1>\n")
                w.WriteAscii("    memref.store %f0, %done[] : memref<i1>\n")
                w.WriteAscii("    memref.store %t0, %res[] : memref<i1>\n")
                w.WriteAscii("    scf.while : () -> () {\n")
                w.WriteAscii("      %d = memref.load %done[] : memref<i1>\n")
                w.WriteAscii("      %nd = arith.xori %d, %t0 : i1\n")
                w.WriteAscii("      scf.condition(%nd)\n")
                w.WriteAscii("    } do {\n")
                w.WriteAscii("      %ok = func.call @__seq_move_next(%src, %f) : (memref<?xi8>, memref<?xi8>) -> i1\n")
                w.WriteAscii("      scf.if %ok {\n")
                w.WriteAscii("        %v = memref.view %f[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("        %el = memref.load %v[%c0] : memref<1xi64>\n")
                w.WriteAscii("        %pr = func.call @__seq_invoke1(%pred, %el) : (memref<?xi8>, i64) -> i64\n")
                w.WriteAscii("        %fail = arith.cmpi eq, %pr, %z64 : i64\n")
                w.WriteAscii("        scf.if %fail {\n")
                w.WriteAscii("          memref.store %f0, %res[] : memref<i1>\n")
                w.WriteAscii("          memref.store %t0, %done[] : memref<i1>\n")
                w.WriteAscii("        }\n")
                w.WriteAscii("      } else {\n")
                w.WriteAscii("        memref.store %t0, %done[] : memref<i1>\n")
                w.WriteAscii("      }\n")
                w.WriteAscii("      scf.yield\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %r = memref.load %res[] : memref<i1>\n")
                w.WriteAscii("    func.return %r : i1\n")
                w.WriteAscii("  }\n")
                w.WriteAscii("  func.func private @__seq_try_head(%src: memref<?xi8>) -> memref<?xi8> {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                w.WriteAscii("    %f = func.call @__seq_alloc_frame() : () -> memref<?xi8>\n")
                w.WriteAscii("    %ok = func.call @__seq_move_next(%src, %f) : (memref<?xi8>, memref<?xi8>) -> i1\n")
                w.WriteAscii("    %raw = memref.alloc() : memref<16xi8>\n")
                w.WriteAscii("    %opt = memref.cast %raw : memref<16xi8> to memref<?xi8>\n")
                w.WriteAscii("    %tV = memref.view %opt[%c0][] : memref<?xi8> to memref<1xi8>\n")
                w.WriteAscii("    scf.if %ok {\n")
                w.WriteAscii("      %o8 = arith.constant 1 : i8\n")
                w.WriteAscii("      memref.store %o8, %tV[%c0] : memref<1xi8>\n")
                w.WriteAscii("      %inV = memref.view %f[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("      %el = memref.load %inV[%c0] : memref<1xi64>\n")
                w.WriteAscii("      %pV = memref.view %opt[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("      memref.store %el, %pV[%c0] : memref<1xi64>\n")
                w.WriteAscii("    } else {\n")
                w.WriteAscii("      %z8 = arith.constant 0 : i8\n")
                w.WriteAscii("      memref.store %z8, %tV[%c0] : memref<1xi8>\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    func.return %opt : memref<?xi8>\n")
                w.WriteAscii("  }\n")
                w.WriteAscii("  func.func private @__seq_try_pick(%chooser: memref<?xi8>, %src: memref<?xi8>) -> memref<?xi8> {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                w.WriteAscii("    %o8 = arith.constant 1 : i8\n")
                w.WriteAscii("    %z8 = arith.constant 0 : i8\n")
                w.WriteAscii("    %f0 = arith.constant false\n")
                w.WriteAscii("    %t0 = arith.constant true\n")
                w.WriteAscii("    %f = func.call @__seq_alloc_frame() : () -> memref<?xi8>\n")
                w.WriteAscii("    %rawN = memref.alloc() : memref<16xi8>\n")
                w.WriteAscii("    %noneB = memref.cast %rawN : memref<16xi8> to memref<?xi8>\n")
                w.WriteAscii("    %ntV = memref.view %noneB[%c0][] : memref<?xi8> to memref<1xi8>\n")
                w.WriteAscii("    memref.store %z8, %ntV[%c0] : memref<1xi8>\n")
                w.WriteAscii("    %done = memref.alloca() : memref<i1>\n")
                w.WriteAscii("    %resSlot = memref.alloca() : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("    memref.store %f0, %done[] : memref<i1>\n")
                w.WriteAscii("    memref.store %noneB, %resSlot[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("    scf.while : () -> () {\n")
                w.WriteAscii("      %d = memref.load %done[] : memref<i1>\n")
                w.WriteAscii("      %nd = arith.xori %d, %t0 : i1\n")
                w.WriteAscii("      scf.condition(%nd)\n")
                w.WriteAscii("    } do {\n")
                w.WriteAscii("      %ok = func.call @__seq_move_next(%src, %f) : (memref<?xi8>, memref<?xi8>) -> i1\n")
                w.WriteAscii("      scf.if %ok {\n")
                w.WriteAscii("        %v = memref.view %f[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("        %el = memref.load %v[%c0] : memref<1xi64>\n")
                w.WriteAscii("        %optH = func.call @__seq_invoke1(%chooser, %el) : (memref<?xi8>, i64) -> i64\n")
                w.WriteAscii("        %optB = func.call @__phg_unbox_ref(%optH) : (i64) -> memref<?xi8>\n")
                w.WriteAscii("        %tv = memref.view %optB[%c0][] : memref<?xi8> to memref<1xi8>\n")
                w.WriteAscii("        %tg = memref.load %tv[%c0] : memref<1xi8>\n")
                w.WriteAscii("        %isSome = arith.cmpi eq, %tg, %o8 : i8\n")
                w.WriteAscii("        scf.if %isSome {\n")
                w.WriteAscii("          memref.store %optB, %resSlot[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("          memref.store %t0, %done[] : memref<i1>\n")
                w.WriteAscii("        }\n")
                w.WriteAscii("      } else {\n")
                w.WriteAscii("        memref.store %t0, %done[] : memref<i1>\n")
                w.WriteAscii("      }\n")
                w.WriteAscii("      scf.yield\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %res = memref.load %resSlot[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("    func.return %res : memref<?xi8>\n")
                w.WriteAscii("  }\n")
                w.WriteAscii("  func.func private @__seq_next_list(%desc: memref<?xi8>, %frame: memref<?xi8>) -> i1 {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                w.WriteAscii("    %c16 = arith.constant 16 : index\n")
                w.WriteAscii("    %z64 = arith.constant 0 : i64\n")
                w.WriteAscii("    %o64 = arith.constant 1 : i64\n")
                w.WriteAscii("    %tCons = arith.constant 1010 : i64\n")
                w.WriteAscii("    %stV = memref.view %frame[%c0][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    %curSlot = memref.view %frame[%c16][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    %st = memref.load %stV[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %isInit = arith.cmpi eq, %st, %z64 : i64\n")
                w.WriteAscii("    scf.if %isInit {\n")
                w.WriteAscii("      %dH = func.call @__phg_box_ref(%desc) : (memref<?xi8>) -> i64\n")
                w.WriteAscii("      memref.store %dH, %curSlot[%c0] : memref<1xi64>\n")
                w.WriteAscii("      memref.store %o64, %stV[%c0] : memref<1xi64>\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %curH = memref.load %curSlot[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %cur = func.call @__phg_unbox_ref(%curH) : (i64) -> memref<?xi8>\n")
                w.WriteAscii("    %tv = memref.view %cur[%c0][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    %tg = memref.load %tv[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %isC = arith.cmpi eq, %tg, %tCons : i64\n")
                w.WriteAscii("    %ok = scf.if %isC -> (i1) {\n")
                w.WriteAscii("      %hv = memref.view %cur[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("      %h = memref.load %hv[%c0] : memref<1xi64>\n")
                w.WriteAscii("      %outV = memref.view %frame[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("      memref.store %h, %outV[%c0] : memref<1xi64>\n")
                w.WriteAscii("      %nv = memref.view %cur[%c16][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("      %nH = memref.load %nv[%c0] : memref<1xi64>\n")
                w.WriteAscii("      memref.store %nH, %curSlot[%c0] : memref<1xi64>\n")
                w.WriteAscii("      %cT = arith.constant true\n")
                w.WriteAscii("      scf.yield %cT : i1\n")
                w.WriteAscii("    } else {\n")
                w.WriteAscii("      %cF = arith.constant false\n")
                w.WriteAscii("      scf.yield %cF : i1\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    func.return %ok : i1\n")
                w.WriteAscii("  }\n")
                w.WriteAscii("  func.func private @__seq_next_map_kv(%desc: memref<?xi8>, %frame: memref<?xi8>, %valOff: index) -> i1 {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                w.WriteAscii("    %c16 = arith.constant 16 : index\n")
                w.WriteAscii("    %c24 = arith.constant 24 : index\n")
                w.WriteAscii("    %z64 = arith.constant 0 : i64\n")
                w.WriteAscii("    %o64 = arith.constant 1 : i64\n")
                w.WriteAscii("    %tEntry = arith.constant 1012 : i64\n")
                w.WriteAscii("    %stV = memref.view %frame[%c0][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    %curSlot = memref.view %frame[%c16][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    %st = memref.load %stV[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %isInit = arith.cmpi eq, %st, %z64 : i64\n")
                w.WriteAscii("    scf.if %isInit {\n")
                w.WriteAscii("      %mHv = memref.view %desc[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("      %mH = memref.load %mHv[%c0] : memref<1xi64>\n")
                w.WriteAscii("      memref.store %mH, %curSlot[%c0] : memref<1xi64>\n")
                w.WriteAscii("      memref.store %o64, %stV[%c0] : memref<1xi64>\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %curH = memref.load %curSlot[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %cur = func.call @__phg_unbox_ref(%curH) : (i64) -> memref<?xi8>\n")
                w.WriteAscii("    %tv = memref.view %cur[%c0][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    %tg = memref.load %tv[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %isE = arith.cmpi eq, %tg, %tEntry : i64\n")
                w.WriteAscii("    %ok = scf.if %isE -> (i1) {\n")
                w.WriteAscii("      %vv = memref.view %cur[%valOff][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("      %v = memref.load %vv[%c0] : memref<1xi64>\n")
                w.WriteAscii("      %outV = memref.view %frame[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("      memref.store %v, %outV[%c0] : memref<1xi64>\n")
                w.WriteAscii("      %nv = memref.view %cur[%c24][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("      %nH = memref.load %nv[%c0] : memref<1xi64>\n")
                w.WriteAscii("      memref.store %nH, %curSlot[%c0] : memref<1xi64>\n")
                w.WriteAscii("      %cT = arith.constant true\n")
                w.WriteAscii("      scf.yield %cT : i1\n")
                w.WriteAscii("    } else {\n")
                w.WriteAscii("      %cF = arith.constant false\n")
                w.WriteAscii("      scf.yield %cF : i1\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    func.return %ok : i1\n")
                w.WriteAscii("  }\n")
                w.WriteAscii("  func.func private @__seq_max(%src: memref<?xi8>) -> i64 {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                w.WriteAscii("    %f0 = arith.constant false\n")
                w.WriteAscii("    %t0 = arith.constant true\n")
                w.WriteAscii("    %z64 = arith.constant 0 : i64\n")
                w.WriteAscii("    %f = func.call @__seq_alloc_frame() : () -> memref<?xi8>\n")
                w.WriteAscii("    %has = memref.alloca() : memref<i1>\n")
                w.WriteAscii("    %best = memref.alloca() : memref<i64>\n")
                w.WriteAscii("    memref.store %f0, %has[] : memref<i1>\n")
                w.WriteAscii("    memref.store %z64, %best[] : memref<i64>\n")
                w.WriteAscii("    scf.while : () -> () {\n")
                w.WriteAscii("      %ok = func.call @__seq_move_next(%src, %f) : (memref<?xi8>, memref<?xi8>) -> i1\n")
                w.WriteAscii("      scf.condition(%ok)\n")
                w.WriteAscii("    } do {\n")
                w.WriteAscii("      %v = memref.view %f[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("      %el = memref.load %v[%c0] : memref<1xi64>\n")
                w.WriteAscii("      %h = memref.load %has[] : memref<i1>\n")
                w.WriteAscii("      scf.if %h {\n")
                w.WriteAscii("        %b = memref.load %best[] : memref<i64>\n")
                w.WriteAscii("        %m = arith.maxsi %b, %el : i64\n")
                w.WriteAscii("        memref.store %m, %best[] : memref<i64>\n")
                w.WriteAscii("      } else {\n")
                w.WriteAscii("        memref.store %el, %best[] : memref<i64>\n")
                w.WriteAscii("        memref.store %t0, %has[] : memref<i1>\n")
                w.WriteAscii("      }\n")
                w.WriteAscii("      scf.yield\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %r = memref.load %best[] : memref<i64>\n")
                w.WriteAscii("    func.return %r : i64\n")
                w.WriteAscii("  }\n")
                w.WriteAscii("  func.func private @__seq_min_by(%proj: memref<?xi8>, %src: memref<?xi8>) -> i64 {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                w.WriteAscii("    %f0 = arith.constant false\n")
                w.WriteAscii("    %t0 = arith.constant true\n")
                w.WriteAscii("    %z64 = arith.constant 0 : i64\n")
                w.WriteAscii("    %f = func.call @__seq_alloc_frame() : () -> memref<?xi8>\n")
                w.WriteAscii("    %has = memref.alloca() : memref<i1>\n")
                w.WriteAscii("    %bestEl = memref.alloca() : memref<i64>\n")
                w.WriteAscii("    %bestK = memref.alloca() : memref<i64>\n")
                w.WriteAscii("    memref.store %f0, %has[] : memref<i1>\n")
                w.WriteAscii("    memref.store %z64, %bestEl[] : memref<i64>\n")
                w.WriteAscii("    memref.store %z64, %bestK[] : memref<i64>\n")
                w.WriteAscii("    scf.while : () -> () {\n")
                w.WriteAscii("      %ok = func.call @__seq_move_next(%src, %f) : (memref<?xi8>, memref<?xi8>) -> i1\n")
                w.WriteAscii("      scf.condition(%ok)\n")
                w.WriteAscii("    } do {\n")
                w.WriteAscii("      %v = memref.view %f[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("      %el = memref.load %v[%c0] : memref<1xi64>\n")
                w.WriteAscii("      %k = func.call @__seq_invoke1(%proj, %el) : (memref<?xi8>, i64) -> i64\n")
                w.WriteAscii("      %h = memref.load %has[] : memref<i1>\n")
                w.WriteAscii("      scf.if %h {\n")
                w.WriteAscii("        %bk = memref.load %bestK[] : memref<i64>\n")
                w.WriteAscii("        %lt = arith.cmpi slt, %k, %bk : i64\n")
                w.WriteAscii("        scf.if %lt {\n")
                w.WriteAscii("          memref.store %el, %bestEl[] : memref<i64>\n")
                w.WriteAscii("          memref.store %k, %bestK[] : memref<i64>\n")
                w.WriteAscii("        }\n")
                w.WriteAscii("      } else {\n")
                w.WriteAscii("        memref.store %el, %bestEl[] : memref<i64>\n")
                w.WriteAscii("        memref.store %k, %bestK[] : memref<i64>\n")
                w.WriteAscii("        memref.store %t0, %has[] : memref<i1>\n")
                w.WriteAscii("      }\n")
                w.WriteAscii("      scf.yield\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %r = memref.load %bestEl[] : memref<i64>\n")
                w.WriteAscii("    func.return %r : i64\n")
                w.WriteAscii("  }\n")

            if usesBitsEq then
                usesRefBoxing <- true
                usesStrEq <- true
                w.WriteAscii("  func.func private @__phg_bits_eq(%a: i64, %b: i64, %isStr: i1) -> i1 {\n")
                w.WriteAscii("    %r = scf.if %isStr -> (i1) {\n")
                w.WriteAscii("      %sa = func.call @__phg_unbox_ref(%a) : (i64) -> memref<?xi8>\n")
                w.WriteAscii("      %sb = func.call @__phg_unbox_ref(%b) : (i64) -> memref<?xi8>\n")
                w.WriteAscii("      %eq = func.call @__phg_str_eq(%sa, %sb) : (memref<?xi8>, memref<?xi8>) -> i1\n")
                w.WriteAscii("      scf.yield %eq : i1\n")
                w.WriteAscii("    } else {\n")
                w.WriteAscii("      %eq = arith.cmpi eq, %a, %b : i64\n")
                w.WriteAscii("      scf.yield %eq : i1\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    func.return %r : i1\n")
                w.WriteAscii("  }\n")

            if usesListRuntime then
                usesRefBoxing <- true
                w.WriteAscii("  func.func private @__list_empty() -> memref<?xi8> {\n")
                w.WriteAscii("    %raw = memref.alloc() : memref<24xi8>\n")
                w.WriteAscii("    %buf = memref.cast %raw : memref<24xi8> to memref<?xi8>\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %tNil = arith.constant 1009 : i64\n")
                w.WriteAscii("    %v0 = memref.view %buf[%c0][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    memref.store %tNil, %v0[%c0] : memref<1xi64>\n")
                w.WriteAscii("    func.return %buf : memref<?xi8>\n")
                w.WriteAscii("  }\n")
                w.WriteAscii("  func.func private @__list_cons(%h: i64, %t: memref<?xi8>) -> memref<?xi8> {\n")
                w.WriteAscii("    %raw = memref.alloc() : memref<24xi8>\n")
                w.WriteAscii("    %buf = memref.cast %raw : memref<24xi8> to memref<?xi8>\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                w.WriteAscii("    %c16 = arith.constant 16 : index\n")
                w.WriteAscii("    %tCons = arith.constant 1010 : i64\n")
                w.WriteAscii("    %tH = func.call @__phg_box_ref(%t) : (memref<?xi8>) -> i64\n")
                w.WriteAscii("    %v0 = memref.view %buf[%c0][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    memref.store %tCons, %v0[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %v1 = memref.view %buf[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    memref.store %h, %v1[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %v2 = memref.view %buf[%c16][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    memref.store %tH, %v2[%c0] : memref<1xi64>\n")
                w.WriteAscii("    func.return %buf : memref<?xi8>\n")
                w.WriteAscii("  }\n")
                w.WriteAscii("  func.func private @__list_is_empty(%xs: memref<?xi8>) -> i1 {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %tCons = arith.constant 1010 : i64\n")
                w.WriteAscii("    %v0 = memref.view %xs[%c0][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    %tg = memref.load %v0[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %ne = arith.cmpi ne, %tg, %tCons : i64\n")
                w.WriteAscii("    func.return %ne : i1\n")
                w.WriteAscii("  }\n")
                w.WriteAscii("  func.func private @__list_length(%xs: memref<?xi8>) -> i64 {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c16 = arith.constant 16 : index\n")
                w.WriteAscii("    %tCons = arith.constant 1010 : i64\n")
                w.WriteAscii("    %z64 = arith.constant 0 : i64\n")
                w.WriteAscii("    %o64 = arith.constant 1 : i64\n")
                w.WriteAscii("    %curSlot = memref.alloca() : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("    %cnt = memref.alloca() : memref<i64>\n")
                w.WriteAscii("    memref.store %xs, %curSlot[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("    memref.store %z64, %cnt[] : memref<i64>\n")
                w.WriteAscii("    scf.while : () -> () {\n")
                w.WriteAscii("      %c = memref.load %curSlot[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("      %v0 = memref.view %c[%c0][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("      %tg = memref.load %v0[%c0] : memref<1xi64>\n")
                w.WriteAscii("      %isC = arith.cmpi eq, %tg, %tCons : i64\n")
                w.WriteAscii("      scf.condition(%isC)\n")
                w.WriteAscii("    } do {\n")
                w.WriteAscii("      %c = memref.load %curSlot[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("      %nv = memref.view %c[%c16][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("      %nH = memref.load %nv[%c0] : memref<1xi64>\n")
                w.WriteAscii("      %nxt = func.call @__phg_unbox_ref(%nH) : (i64) -> memref<?xi8>\n")
                w.WriteAscii("      memref.store %nxt, %curSlot[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("      %n0 = memref.load %cnt[] : memref<i64>\n")
                w.WriteAscii("      %n1 = arith.addi %n0, %o64 : i64\n")
                w.WriteAscii("      memref.store %n1, %cnt[] : memref<i64>\n")
                w.WriteAscii("      scf.yield\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %r = memref.load %cnt[] : memref<i64>\n")
                w.WriteAscii("    func.return %r : i64\n")
                w.WriteAscii("  }\n")
                w.WriteAscii("  func.func private @__list_head(%xs: memref<?xi8>) -> i64 {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                w.WriteAscii("    %tCons = arith.constant 1010 : i64\n")
                w.WriteAscii("    %z64 = arith.constant 0 : i64\n")
                w.WriteAscii("    %v0 = memref.view %xs[%c0][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    %tg = memref.load %v0[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %isC = arith.cmpi eq, %tg, %tCons : i64\n")
                w.WriteAscii("    %r = scf.if %isC -> (i64) {\n")
                w.WriteAscii("      %hv = memref.view %xs[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("      %h = memref.load %hv[%c0] : memref<1xi64>\n")
                w.WriteAscii("      scf.yield %h : i64\n")
                w.WriteAscii("    } else {\n")
                w.WriteAscii("      scf.yield %z64 : i64\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    func.return %r : i64\n")
                w.WriteAscii("  }\n")
                w.WriteAscii("  func.func private @__list_tail(%xs: memref<?xi8>) -> memref<?xi8> {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c16 = arith.constant 16 : index\n")
                w.WriteAscii("    %tCons = arith.constant 1010 : i64\n")
                w.WriteAscii("    %v0 = memref.view %xs[%c0][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    %tg = memref.load %v0[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %isC = arith.cmpi eq, %tg, %tCons : i64\n")
                w.WriteAscii("    %r = scf.if %isC -> (memref<?xi8>) {\n")
                w.WriteAscii("      %nv = memref.view %xs[%c16][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("      %nH = memref.load %nv[%c0] : memref<1xi64>\n")
                w.WriteAscii("      %t = func.call @__phg_unbox_ref(%nH) : (i64) -> memref<?xi8>\n")
                w.WriteAscii("      scf.yield %t : memref<?xi8>\n")
                w.WriteAscii("    } else {\n")
                w.WriteAscii("      %e = func.call @__list_empty() : () -> memref<?xi8>\n")
                w.WriteAscii("      scf.yield %e : memref<?xi8>\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    func.return %r : memref<?xi8>\n")
                w.WriteAscii("  }\n")
                w.WriteAscii("  func.func private @__list_rev(%xs: memref<?xi8>) -> memref<?xi8> {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                w.WriteAscii("    %c16 = arith.constant 16 : index\n")
                w.WriteAscii("    %tCons = arith.constant 1010 : i64\n")
                w.WriteAscii("    %acc = memref.alloca() : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("    %cur = memref.alloca() : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("    %emp = func.call @__list_empty() : () -> memref<?xi8>\n")
                w.WriteAscii("    memref.store %emp, %acc[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("    memref.store %xs, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("    scf.while : () -> () {\n")
                w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("      %v0 = memref.view %c[%c0][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("      %tg = memref.load %v0[%c0] : memref<1xi64>\n")
                w.WriteAscii("      %isC = arith.cmpi eq, %tg, %tCons : i64\n")
                w.WriteAscii("      scf.condition(%isC)\n")
                w.WriteAscii("    } do {\n")
                w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("      %hv = memref.view %c[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("      %h = memref.load %hv[%c0] : memref<1xi64>\n")
                w.WriteAscii("      %a0 = memref.load %acc[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("      %a1 = func.call @__list_cons(%h, %a0) : (i64, memref<?xi8>) -> memref<?xi8>\n")
                w.WriteAscii("      memref.store %a1, %acc[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("      %nv = memref.view %c[%c16][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("      %nH = memref.load %nv[%c0] : memref<1xi64>\n")
                w.WriteAscii("      %nxt = func.call @__phg_unbox_ref(%nH) : (i64) -> memref<?xi8>\n")
                w.WriteAscii("      memref.store %nxt, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("      scf.yield\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %r = memref.load %acc[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("    func.return %r : memref<?xi8>\n")
                w.WriteAscii("  }\n")
                w.WriteAscii("  func.func private @__list_append(%xs: memref<?xi8>, %ys: memref<?xi8>) -> memref<?xi8> {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                w.WriteAscii("    %c16 = arith.constant 16 : index\n")
                w.WriteAscii("    %tCons = arith.constant 1010 : i64\n")
                w.WriteAscii("    %revX = func.call @__list_rev(%xs) : (memref<?xi8>) -> memref<?xi8>\n")
                w.WriteAscii("    %acc = memref.alloca() : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("    %cur = memref.alloca() : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("    memref.store %ys, %acc[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("    memref.store %revX, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("    scf.while : () -> () {\n")
                w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("      %v0 = memref.view %c[%c0][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("      %tg = memref.load %v0[%c0] : memref<1xi64>\n")
                w.WriteAscii("      %isC = arith.cmpi eq, %tg, %tCons : i64\n")
                w.WriteAscii("      scf.condition(%isC)\n")
                w.WriteAscii("    } do {\n")
                w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("      %hv = memref.view %c[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("      %h = memref.load %hv[%c0] : memref<1xi64>\n")
                w.WriteAscii("      %a0 = memref.load %acc[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("      %a1 = func.call @__list_cons(%h, %a0) : (i64, memref<?xi8>) -> memref<?xi8>\n")
                w.WriteAscii("      memref.store %a1, %acc[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("      %nv = memref.view %c[%c16][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("      %nH = memref.load %nv[%c0] : memref<1xi64>\n")
                w.WriteAscii("      %nxt = func.call @__phg_unbox_ref(%nH) : (i64) -> memref<?xi8>\n")
                w.WriteAscii("      memref.store %nxt, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("      scf.yield\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %r = memref.load %acc[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("    func.return %r : memref<?xi8>\n")
                w.WriteAscii("  }\n")
                w.WriteAscii("  func.func private @__list_range(%start: i64, %step: i64, %stop: i64) -> memref<?xi8> {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %z64 = arith.constant 0 : i64\n")
                w.WriteAscii("    %isPos = arith.cmpi sgt, %step, %z64 : i64\n")
                w.WriteAscii("    %isNeg = arith.cmpi slt, %step, %z64 : i64\n")
                w.WriteAscii("    %cur = memref.alloca() : memref<i64>\n")
                w.WriteAscii("    %acc = memref.alloca() : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("    %emp = func.call @__list_empty() : () -> memref<?xi8>\n")
                w.WriteAscii("    memref.store %start, %cur[] : memref<i64>\n")
                w.WriteAscii("    memref.store %emp, %acc[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("    scf.while : () -> () {\n")
                w.WriteAscii("      %v = memref.load %cur[] : memref<i64>\n")
                w.WriteAscii("      %okP = arith.cmpi sle, %v, %stop : i64\n")
                w.WriteAscii("      %okN = arith.cmpi sge, %v, %stop : i64\n")
                w.WriteAscii("      %cP = arith.andi %isPos, %okP : i1\n")
                w.WriteAscii("      %cN = arith.andi %isNeg, %okN : i1\n")
                w.WriteAscii("      %go = arith.ori %cP, %cN : i1\n")
                w.WriteAscii("      scf.condition(%go)\n")
                w.WriteAscii("    } do {\n")
                w.WriteAscii("      %v = memref.load %cur[] : memref<i64>\n")
                w.WriteAscii("      %a0 = memref.load %acc[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("      %a1 = func.call @__list_cons(%v, %a0) : (i64, memref<?xi8>) -> memref<?xi8>\n")
                w.WriteAscii("      memref.store %a1, %acc[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("      %nv = arith.addi %v, %step : i64\n")
                w.WriteAscii("      memref.store %nv, %cur[] : memref<i64>\n")
                w.WriteAscii("      scf.yield\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %aF = memref.load %acc[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("    %res = func.call @__list_rev(%aF) : (memref<?xi8>) -> memref<?xi8>\n")
                w.WriteAscii("    func.return %res : memref<?xi8>\n")
                w.WriteAscii("  }\n")
                if usesBitsEq then
                    w.WriteAscii("  func.func private @__list_contains(%val: i64, %xs: memref<?xi8>, %isStr: i1) -> i1 {\n")
                    w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                    w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                    w.WriteAscii("    %c16 = arith.constant 16 : index\n")
                    w.WriteAscii("    %tCons = arith.constant 1010 : i64\n")
                    w.WriteAscii("    %f0 = arith.constant false\n")
                    w.WriteAscii("    %t0 = arith.constant true\n")
                    w.WriteAscii("    %cur = memref.alloca() : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    %found = memref.alloca() : memref<i1>\n")
                    w.WriteAscii("    memref.store %xs, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    memref.store %f0, %found[] : memref<i1>\n")
                    w.WriteAscii("    scf.while : () -> () {\n")
                    w.WriteAscii("      %fd = memref.load %found[] : memref<i1>\n")
                    w.WriteAscii("      %nf = arith.xori %fd, %t0 : i1\n")
                    w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %v0 = memref.view %c[%c0][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %tg = memref.load %v0[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %isC = arith.cmpi eq, %tg, %tCons : i64\n")
                    w.WriteAscii("      %go = arith.andi %nf, %isC : i1\n")
                    w.WriteAscii("      scf.condition(%go)\n")
                    w.WriteAscii("    } do {\n")
                    w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %hv = memref.view %c[%c8][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %h = memref.load %hv[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %eq = func.call @__phg_bits_eq(%h, %val, %isStr) : (i64, i64, i1) -> i1\n")
                    w.WriteAscii("      scf.if %eq {\n")
                    w.WriteAscii("        memref.store %t0, %found[] : memref<i1>\n")
                    w.WriteAscii("      }\n")
                    w.WriteAscii("      %nv = memref.view %c[%c16][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %nH = memref.load %nv[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %nxt = func.call @__phg_unbox_ref(%nH) : (i64) -> memref<?xi8>\n")
                    w.WriteAscii("      memref.store %nxt, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      scf.yield\n")
                    w.WriteAscii("    }\n")
                    w.WriteAscii("    %r = memref.load %found[] : memref<i1>\n")
                    w.WriteAscii("    func.return %r : i1\n")
                    w.WriteAscii("  }\n")
                if seqCount > 0 || usesSeqRuntime then
                    w.WriteAscii("  func.func private @__seq_to_list(%src: memref<?xi8>) -> memref<?xi8> {\n")
                    w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                    w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                    w.WriteAscii("    %f = func.call @__seq_alloc_frame() : () -> memref<?xi8>\n")
                    w.WriteAscii("    %acc = memref.alloca() : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    %emp = func.call @__list_empty() : () -> memref<?xi8>\n")
                    w.WriteAscii("    memref.store %emp, %acc[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    scf.while : () -> () {\n")
                    w.WriteAscii("      %ok = func.call @__seq_move_next(%src, %f) : (memref<?xi8>, memref<?xi8>) -> i1\n")
                    w.WriteAscii("      scf.condition(%ok)\n")
                    w.WriteAscii("    } do {\n")
                    w.WriteAscii("      %v = memref.view %f[%c8][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %el = memref.load %v[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %a0 = memref.load %acc[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %a1 = func.call @__list_cons(%el, %a0) : (i64, memref<?xi8>) -> memref<?xi8>\n")
                    w.WriteAscii("      memref.store %a1, %acc[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      scf.yield\n")
                    w.WriteAscii("    }\n")
                    w.WriteAscii("    %aF = memref.load %acc[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    %res = func.call @__list_rev(%aF) : (memref<?xi8>) -> memref<?xi8>\n")
                    w.WriteAscii("    func.return %res : memref<?xi8>\n")
                    w.WriteAscii("  }\n")
                    w.WriteAscii("  func.func private @__list_map(%fn: memref<?xi8>, %xs: memref<?xi8>) -> memref<?xi8> {\n")
                    w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                    w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                    w.WriteAscii("    %c16 = arith.constant 16 : index\n")
                    w.WriteAscii("    %tCons = arith.constant 1010 : i64\n")
                    w.WriteAscii("    %acc = memref.alloca() : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    %cur = memref.alloca() : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    %emp = func.call @__list_empty() : () -> memref<?xi8>\n")
                    w.WriteAscii("    memref.store %emp, %acc[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    memref.store %xs, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    scf.while : () -> () {\n")
                    w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %v0 = memref.view %c[%c0][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %tg = memref.load %v0[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %isC = arith.cmpi eq, %tg, %tCons : i64\n")
                    w.WriteAscii("      scf.condition(%isC)\n")
                    w.WriteAscii("    } do {\n")
                    w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %hv = memref.view %c[%c8][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %h = memref.load %hv[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %m = func.call @__seq_invoke1(%fn, %h) : (memref<?xi8>, i64) -> i64\n")
                    w.WriteAscii("      %a0 = memref.load %acc[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %a1 = func.call @__list_cons(%m, %a0) : (i64, memref<?xi8>) -> memref<?xi8>\n")
                    w.WriteAscii("      memref.store %a1, %acc[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %nv = memref.view %c[%c16][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %nH = memref.load %nv[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %nxt = func.call @__phg_unbox_ref(%nH) : (i64) -> memref<?xi8>\n")
                    w.WriteAscii("      memref.store %nxt, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      scf.yield\n")
                    w.WriteAscii("    }\n")
                    w.WriteAscii("    %aF = memref.load %acc[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    %res = func.call @__list_rev(%aF) : (memref<?xi8>) -> memref<?xi8>\n")
                    w.WriteAscii("    func.return %res : memref<?xi8>\n")
                    w.WriteAscii("  }\n")
                    w.WriteAscii("  func.func private @__list_filter(%pred: memref<?xi8>, %xs: memref<?xi8>) -> memref<?xi8> {\n")
                    w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                    w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                    w.WriteAscii("    %c16 = arith.constant 16 : index\n")
                    w.WriteAscii("    %tCons = arith.constant 1010 : i64\n")
                    w.WriteAscii("    %z64 = arith.constant 0 : i64\n")
                    w.WriteAscii("    %acc = memref.alloca() : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    %cur = memref.alloca() : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    %emp = func.call @__list_empty() : () -> memref<?xi8>\n")
                    w.WriteAscii("    memref.store %emp, %acc[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    memref.store %xs, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    scf.while : () -> () {\n")
                    w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %v0 = memref.view %c[%c0][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %tg = memref.load %v0[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %isC = arith.cmpi eq, %tg, %tCons : i64\n")
                    w.WriteAscii("      scf.condition(%isC)\n")
                    w.WriteAscii("    } do {\n")
                    w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %hv = memref.view %c[%c8][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %h = memref.load %hv[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %pb = func.call @__seq_invoke1(%pred, %h) : (memref<?xi8>, i64) -> i64\n")
                    w.WriteAscii("      %keep = arith.cmpi ne, %pb, %z64 : i64\n")
                    w.WriteAscii("      scf.if %keep {\n")
                    w.WriteAscii("        %a0 = memref.load %acc[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("        %a1 = func.call @__list_cons(%h, %a0) : (i64, memref<?xi8>) -> memref<?xi8>\n")
                    w.WriteAscii("        memref.store %a1, %acc[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      }\n")
                    w.WriteAscii("      %nv = memref.view %c[%c16][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %nH = memref.load %nv[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %nxt = func.call @__phg_unbox_ref(%nH) : (i64) -> memref<?xi8>\n")
                    w.WriteAscii("      memref.store %nxt, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      scf.yield\n")
                    w.WriteAscii("    }\n")
                    w.WriteAscii("    %aF = memref.load %acc[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    %res = func.call @__list_rev(%aF) : (memref<?xi8>) -> memref<?xi8>\n")
                    w.WriteAscii("    func.return %res : memref<?xi8>\n")
                    w.WriteAscii("  }\n")
                    w.WriteAscii("  func.func private @__list_fold(%fn: memref<?xi8>, %init: i64, %xs: memref<?xi8>) -> i64 {\n")
                    w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                    w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                    w.WriteAscii("    %c16 = arith.constant 16 : index\n")
                    w.WriteAscii("    %tCons = arith.constant 1010 : i64\n")
                    w.WriteAscii("    %acc = memref.alloca() : memref<i64>\n")
                    w.WriteAscii("    %cur = memref.alloca() : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    memref.store %init, %acc[] : memref<i64>\n")
                    w.WriteAscii("    memref.store %xs, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    scf.while : () -> () {\n")
                    w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %v0 = memref.view %c[%c0][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %tg = memref.load %v0[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %isC = arith.cmpi eq, %tg, %tCons : i64\n")
                    w.WriteAscii("      scf.condition(%isC)\n")
                    w.WriteAscii("    } do {\n")
                    w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %hv = memref.view %c[%c8][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %h = memref.load %hv[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %a0 = memref.load %acc[] : memref<i64>\n")
                    w.WriteAscii("      %a1 = func.call @__seq_invoke2(%fn, %a0, %h) : (memref<?xi8>, i64, i64) -> i64\n")
                    w.WriteAscii("      memref.store %a1, %acc[] : memref<i64>\n")
                    w.WriteAscii("      %nv = memref.view %c[%c16][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %nH = memref.load %nv[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %nxt = func.call @__phg_unbox_ref(%nH) : (i64) -> memref<?xi8>\n")
                    w.WriteAscii("      memref.store %nxt, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      scf.yield\n")
                    w.WriteAscii("    }\n")
                    w.WriteAscii("    %r = memref.load %acc[] : memref<i64>\n")
                    w.WriteAscii("    func.return %r : i64\n")
                    w.WriteAscii("  }\n")
                    w.WriteAscii("  func.func private @__list_exists(%pred: memref<?xi8>, %xs: memref<?xi8>) -> i1 {\n")
                    w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                    w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                    w.WriteAscii("    %c16 = arith.constant 16 : index\n")
                    w.WriteAscii("    %tCons = arith.constant 1010 : i64\n")
                    w.WriteAscii("    %z64 = arith.constant 0 : i64\n")
                    w.WriteAscii("    %f0 = arith.constant false\n")
                    w.WriteAscii("    %t0 = arith.constant true\n")
                    w.WriteAscii("    %cur = memref.alloca() : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    %found = memref.alloca() : memref<i1>\n")
                    w.WriteAscii("    memref.store %xs, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    memref.store %f0, %found[] : memref<i1>\n")
                    w.WriteAscii("    scf.while : () -> () {\n")
                    w.WriteAscii("      %fd = memref.load %found[] : memref<i1>\n")
                    w.WriteAscii("      %nf = arith.xori %fd, %t0 : i1\n")
                    w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %v0 = memref.view %c[%c0][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %tg = memref.load %v0[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %isC = arith.cmpi eq, %tg, %tCons : i64\n")
                    w.WriteAscii("      %go = arith.andi %nf, %isC : i1\n")
                    w.WriteAscii("      scf.condition(%go)\n")
                    w.WriteAscii("    } do {\n")
                    w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %hv = memref.view %c[%c8][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %h = memref.load %hv[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %pb = func.call @__seq_invoke1(%pred, %h) : (memref<?xi8>, i64) -> i64\n")
                    w.WriteAscii("      %hit = arith.cmpi ne, %pb, %z64 : i64\n")
                    w.WriteAscii("      scf.if %hit {\n")
                    w.WriteAscii("        memref.store %t0, %found[] : memref<i1>\n")
                    w.WriteAscii("      }\n")
                    w.WriteAscii("      %nv = memref.view %c[%c16][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %nH = memref.load %nv[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %nxt = func.call @__phg_unbox_ref(%nH) : (i64) -> memref<?xi8>\n")
                    w.WriteAscii("      memref.store %nxt, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      scf.yield\n")
                    w.WriteAscii("    }\n")
                    w.WriteAscii("    %r = memref.load %found[] : memref<i1>\n")
                    w.WriteAscii("    func.return %r : i1\n")
                    w.WriteAscii("  }\n")
                    w.WriteAscii("  func.func private @__list_forall(%pred: memref<?xi8>, %xs: memref<?xi8>) -> i1 {\n")
                    w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                    w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                    w.WriteAscii("    %c16 = arith.constant 16 : index\n")
                    w.WriteAscii("    %tCons = arith.constant 1010 : i64\n")
                    w.WriteAscii("    %z64 = arith.constant 0 : i64\n")
                    w.WriteAscii("    %f0 = arith.constant false\n")
                    w.WriteAscii("    %t0 = arith.constant true\n")
                    w.WriteAscii("    %cur = memref.alloca() : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    %ok = memref.alloca() : memref<i1>\n")
                    w.WriteAscii("    memref.store %xs, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    memref.store %t0, %ok[] : memref<i1>\n")
                    w.WriteAscii("    scf.while : () -> () {\n")
                    w.WriteAscii("      %a = memref.load %ok[] : memref<i1>\n")
                    w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %v0 = memref.view %c[%c0][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %tg = memref.load %v0[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %isC = arith.cmpi eq, %tg, %tCons : i64\n")
                    w.WriteAscii("      %go = arith.andi %a, %isC : i1\n")
                    w.WriteAscii("      scf.condition(%go)\n")
                    w.WriteAscii("    } do {\n")
                    w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %hv = memref.view %c[%c8][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %h = memref.load %hv[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %pb = func.call @__seq_invoke1(%pred, %h) : (memref<?xi8>, i64) -> i64\n")
                    w.WriteAscii("      %fail = arith.cmpi eq, %pb, %z64 : i64\n")
                    w.WriteAscii("      scf.if %fail {\n")
                    w.WriteAscii("        memref.store %f0, %ok[] : memref<i1>\n")
                    w.WriteAscii("      }\n")
                    w.WriteAscii("      %nv = memref.view %c[%c16][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %nH = memref.load %nv[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %nxt = func.call @__phg_unbox_ref(%nH) : (i64) -> memref<?xi8>\n")
                    w.WriteAscii("      memref.store %nxt, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      scf.yield\n")
                    w.WriteAscii("    }\n")
                    w.WriteAscii("    %r = memref.load %ok[] : memref<i1>\n")
                    w.WriteAscii("    func.return %r : i1\n")
                    w.WriteAscii("  }\n")
                    w.WriteAscii("  func.func private @__list_forall2(%pred: memref<?xi8>, %xs: memref<?xi8>, %ys: memref<?xi8>) -> i1 {\n")
                    w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                    w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                    w.WriteAscii("    %c16 = arith.constant 16 : index\n")
                    w.WriteAscii("    %tCons = arith.constant 1010 : i64\n")
                    w.WriteAscii("    %z64 = arith.constant 0 : i64\n")
                    w.WriteAscii("    %f0 = arith.constant false\n")
                    w.WriteAscii("    %t0 = arith.constant true\n")
                    w.WriteAscii("    %c1 = memref.alloca() : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    %c2 = memref.alloca() : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    %ok = memref.alloca() : memref<i1>\n")
                    w.WriteAscii("    memref.store %xs, %c1[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    memref.store %ys, %c2[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    memref.store %t0, %ok[] : memref<i1>\n")
                    w.WriteAscii("    scf.while : () -> () {\n")
                    w.WriteAscii("      %a = memref.load %ok[] : memref<i1>\n")
                    w.WriteAscii("      %x = memref.load %c1[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %y = memref.load %c2[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %vx = memref.view %x[%c0][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %vy = memref.view %y[%c0][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %tx = memref.load %vx[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %ty = memref.load %vy[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %isX = arith.cmpi eq, %tx, %tCons : i64\n")
                    w.WriteAscii("      %isY = arith.cmpi eq, %ty, %tCons : i64\n")
                    w.WriteAscii("      %both = arith.andi %isX, %isY : i1\n")
                    w.WriteAscii("      %go = arith.andi %a, %both : i1\n")
                    w.WriteAscii("      scf.condition(%go)\n")
                    w.WriteAscii("    } do {\n")
                    w.WriteAscii("      %x = memref.load %c1[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %y = memref.load %c2[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %hxV = memref.view %x[%c8][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %hyV = memref.view %y[%c8][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %hx = memref.load %hxV[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %hy = memref.load %hyV[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %pb = func.call @__seq_invoke2(%pred, %hx, %hy) : (memref<?xi8>, i64, i64) -> i64\n")
                    w.WriteAscii("      %fail = arith.cmpi eq, %pb, %z64 : i64\n")
                    w.WriteAscii("      scf.if %fail {\n")
                    w.WriteAscii("        memref.store %f0, %ok[] : memref<i1>\n")
                    w.WriteAscii("      }\n")
                    w.WriteAscii("      %nxV = memref.view %x[%c16][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %nyV = memref.view %y[%c16][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %nxH = memref.load %nxV[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %nyH = memref.load %nyV[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %nx = func.call @__phg_unbox_ref(%nxH) : (i64) -> memref<?xi8>\n")
                    w.WriteAscii("      %ny = func.call @__phg_unbox_ref(%nyH) : (i64) -> memref<?xi8>\n")
                    w.WriteAscii("      memref.store %nx, %c1[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      memref.store %ny, %c2[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      scf.yield\n")
                    w.WriteAscii("    }\n")
                    w.WriteAscii("    %r = memref.load %ok[] : memref<i1>\n")
                    w.WriteAscii("    func.return %r : i1\n")
                    w.WriteAscii("  }\n")
                    w.WriteAscii("  func.func private @__list_sum_by(%proj: memref<?xi8>, %xs: memref<?xi8>) -> i64 {\n")
                    w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                    w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                    w.WriteAscii("    %c16 = arith.constant 16 : index\n")
                    w.WriteAscii("    %tCons = arith.constant 1010 : i64\n")
                    w.WriteAscii("    %z64 = arith.constant 0 : i64\n")
                    w.WriteAscii("    %sum = memref.alloca() : memref<i64>\n")
                    w.WriteAscii("    %cur = memref.alloca() : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    memref.store %z64, %sum[] : memref<i64>\n")
                    w.WriteAscii("    memref.store %xs, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    scf.while : () -> () {\n")
                    w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %v0 = memref.view %c[%c0][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %tg = memref.load %v0[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %isC = arith.cmpi eq, %tg, %tCons : i64\n")
                    w.WriteAscii("      scf.condition(%isC)\n")
                    w.WriteAscii("    } do {\n")
                    w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %hv = memref.view %c[%c8][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %h = memref.load %hv[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %pv = func.call @__seq_invoke1(%proj, %h) : (memref<?xi8>, i64) -> i64\n")
                    w.WriteAscii("      %s0 = memref.load %sum[] : memref<i64>\n")
                    w.WriteAscii("      %s1 = arith.addi %s0, %pv : i64\n")
                    w.WriteAscii("      memref.store %s1, %sum[] : memref<i64>\n")
                    w.WriteAscii("      %nv = memref.view %c[%c16][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %nH = memref.load %nv[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %nxt = func.call @__phg_unbox_ref(%nH) : (i64) -> memref<?xi8>\n")
                    w.WriteAscii("      memref.store %nxt, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      scf.yield\n")
                    w.WriteAscii("    }\n")
                    w.WriteAscii("    %r = memref.load %sum[] : memref<i64>\n")
                    w.WriteAscii("    func.return %r : i64\n")
                    w.WriteAscii("  }\n")

            if usesMapRuntime then
                usesRefBoxing <- true
                w.WriteAscii("  func.func private @__map_empty() -> memref<?xi8> {\n")
                w.WriteAscii("    %raw = memref.alloc() : memref<32xi8>\n")
                w.WriteAscii("    %buf = memref.cast %raw : memref<32xi8> to memref<?xi8>\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %tNil = arith.constant 1011 : i64\n")
                w.WriteAscii("    %v0 = memref.view %buf[%c0][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    memref.store %tNil, %v0[%c0] : memref<1xi64>\n")
                w.WriteAscii("    func.return %buf : memref<?xi8>\n")
                w.WriteAscii("  }\n")
                w.WriteAscii("  func.func private @__map_cons(%k: i64, %v: i64, %nxt: memref<?xi8>) -> memref<?xi8> {\n")
                w.WriteAscii("    %raw = memref.alloc() : memref<32xi8>\n")
                w.WriteAscii("    %buf = memref.cast %raw : memref<32xi8> to memref<?xi8>\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                w.WriteAscii("    %c16 = arith.constant 16 : index\n")
                w.WriteAscii("    %c24 = arith.constant 24 : index\n")
                w.WriteAscii("    %tE = arith.constant 1012 : i64\n")
                w.WriteAscii("    %nH = func.call @__phg_box_ref(%nxt) : (memref<?xi8>) -> i64\n")
                w.WriteAscii("    %v0 = memref.view %buf[%c0][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    memref.store %tE, %v0[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %v1 = memref.view %buf[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    memref.store %k, %v1[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %v2 = memref.view %buf[%c16][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    memref.store %v, %v2[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %v3 = memref.view %buf[%c24][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    memref.store %nH, %v3[%c0] : memref<1xi64>\n")
                w.WriteAscii("    func.return %buf : memref<?xi8>\n")
                w.WriteAscii("  }\n")
                w.WriteAscii("  func.func private @__map_is_empty(%m: memref<?xi8>) -> i1 {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %tE = arith.constant 1012 : i64\n")
                w.WriteAscii("    %v0 = memref.view %m[%c0][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    %tg = memref.load %v0[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %ne = arith.cmpi ne, %tg, %tE : i64\n")
                w.WriteAscii("    func.return %ne : i1\n")
                w.WriteAscii("  }\n")
                w.WriteAscii("  func.func private @__map_count(%m: memref<?xi8>) -> i64 {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c24 = arith.constant 24 : index\n")
                w.WriteAscii("    %tE = arith.constant 1012 : i64\n")
                w.WriteAscii("    %z64 = arith.constant 0 : i64\n")
                w.WriteAscii("    %o64 = arith.constant 1 : i64\n")
                w.WriteAscii("    %cur = memref.alloca() : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("    %cnt = memref.alloca() : memref<i64>\n")
                w.WriteAscii("    memref.store %m, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("    memref.store %z64, %cnt[] : memref<i64>\n")
                w.WriteAscii("    scf.while : () -> () {\n")
                w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("      %v0 = memref.view %c[%c0][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("      %tg = memref.load %v0[%c0] : memref<1xi64>\n")
                w.WriteAscii("      %isE = arith.cmpi eq, %tg, %tE : i64\n")
                w.WriteAscii("      scf.condition(%isE)\n")
                w.WriteAscii("    } do {\n")
                w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("      %nv = memref.view %c[%c24][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("      %nH = memref.load %nv[%c0] : memref<1xi64>\n")
                w.WriteAscii("      %nxt = func.call @__phg_unbox_ref(%nH) : (i64) -> memref<?xi8>\n")
                w.WriteAscii("      memref.store %nxt, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("      %n0 = memref.load %cnt[] : memref<i64>\n")
                w.WriteAscii("      %n1 = arith.addi %n0, %o64 : i64\n")
                w.WriteAscii("      memref.store %n1, %cnt[] : memref<i64>\n")
                w.WriteAscii("      scf.yield\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %r = memref.load %cnt[] : memref<i64>\n")
                w.WriteAscii("    func.return %r : i64\n")
                w.WriteAscii("  }\n")
                if usesBitsEq then
                    w.WriteAscii("  func.func private @__map_remove(%key: i64, %m: memref<?xi8>, %isStr: i1) -> memref<?xi8> {\n")
                    w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                    w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                    w.WriteAscii("    %c16 = arith.constant 16 : index\n")
                    w.WriteAscii("    %c24 = arith.constant 24 : index\n")
                    w.WriteAscii("    %tE = arith.constant 1012 : i64\n")
                    w.WriteAscii("    %acc = memref.alloca() : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    %cur = memref.alloca() : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    %emp = func.call @__map_empty() : () -> memref<?xi8>\n")
                    w.WriteAscii("    memref.store %emp, %acc[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    memref.store %m, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    scf.while : () -> () {\n")
                    w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %v0 = memref.view %c[%c0][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %tg = memref.load %v0[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %isE = arith.cmpi eq, %tg, %tE : i64\n")
                    w.WriteAscii("      scf.condition(%isE)\n")
                    w.WriteAscii("    } do {\n")
                    w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %kv = memref.view %c[%c8][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %k = memref.load %kv[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %eq = func.call @__phg_bits_eq(%k, %key, %isStr) : (i64, i64, i1) -> i1\n")
                    w.WriteAscii("      %t0 = arith.constant true\n")
                    w.WriteAscii("      %keep = arith.xori %eq, %t0 : i1\n")
                    w.WriteAscii("      scf.if %keep {\n")
                    w.WriteAscii("        %vv = memref.view %c[%c16][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("        %v = memref.load %vv[%c0] : memref<1xi64>\n")
                    w.WriteAscii("        %a0 = memref.load %acc[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("        %a1 = func.call @__map_cons(%k, %v, %a0) : (i64, i64, memref<?xi8>) -> memref<?xi8>\n")
                    w.WriteAscii("        memref.store %a1, %acc[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      }\n")
                    w.WriteAscii("      %nv = memref.view %c[%c24][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %nH = memref.load %nv[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %nxt = func.call @__phg_unbox_ref(%nH) : (i64) -> memref<?xi8>\n")
                    w.WriteAscii("      memref.store %nxt, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      scf.yield\n")
                    w.WriteAscii("    }\n")
                    w.WriteAscii("    %r = memref.load %acc[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    func.return %r : memref<?xi8>\n")
                    w.WriteAscii("  }\n")
                    w.WriteAscii("  func.func private @__map_contains_key(%key: i64, %m: memref<?xi8>, %isStr: i1) -> i1 {\n")
                    w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                    w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                    w.WriteAscii("    %c24 = arith.constant 24 : index\n")
                    w.WriteAscii("    %tE = arith.constant 1012 : i64\n")
                    w.WriteAscii("    %f0 = arith.constant false\n")
                    w.WriteAscii("    %t0 = arith.constant true\n")
                    w.WriteAscii("    %cur = memref.alloca() : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    %found = memref.alloca() : memref<i1>\n")
                    w.WriteAscii("    memref.store %m, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    memref.store %f0, %found[] : memref<i1>\n")
                    w.WriteAscii("    scf.while : () -> () {\n")
                    w.WriteAscii("      %fd = memref.load %found[] : memref<i1>\n")
                    w.WriteAscii("      %nf = arith.xori %fd, %t0 : i1\n")
                    w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %v0 = memref.view %c[%c0][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %tg = memref.load %v0[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %isE = arith.cmpi eq, %tg, %tE : i64\n")
                    w.WriteAscii("      %go = arith.andi %nf, %isE : i1\n")
                    w.WriteAscii("      scf.condition(%go)\n")
                    w.WriteAscii("    } do {\n")
                    w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %kv = memref.view %c[%c8][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %k = memref.load %kv[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %eq = func.call @__phg_bits_eq(%k, %key, %isStr) : (i64, i64, i1) -> i1\n")
                    w.WriteAscii("      scf.if %eq {\n")
                    w.WriteAscii("        memref.store %t0, %found[] : memref<i1>\n")
                    w.WriteAscii("      }\n")
                    w.WriteAscii("      %nv = memref.view %c[%c24][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %nH = memref.load %nv[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %nxt = func.call @__phg_unbox_ref(%nH) : (i64) -> memref<?xi8>\n")
                    w.WriteAscii("      memref.store %nxt, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      scf.yield\n")
                    w.WriteAscii("    }\n")
                    w.WriteAscii("    %r = memref.load %found[] : memref<i1>\n")
                    w.WriteAscii("    func.return %r : i1\n")
                    w.WriteAscii("  }\n")
                    w.WriteAscii("  func.func private @__map_add(%key: i64, %val: i64, %m: memref<?xi8>, %isStr: i1) -> memref<?xi8> {\n")
                    w.WriteAscii("    %has = func.call @__map_contains_key(%key, %m, %isStr) : (i64, memref<?xi8>, i1) -> i1\n")
                    w.WriteAscii("    %base = scf.if %has -> (memref<?xi8>) {\n")
                    w.WriteAscii("      %rm = func.call @__map_remove(%key, %m, %isStr) : (i64, memref<?xi8>, i1) -> memref<?xi8>\n")
                    w.WriteAscii("      scf.yield %rm : memref<?xi8>\n")
                    w.WriteAscii("    } else {\n")
                    w.WriteAscii("      scf.yield %m : memref<?xi8>\n")
                    w.WriteAscii("    }\n")
                    w.WriteAscii("    %res = func.call @__map_cons(%key, %val, %base) : (i64, i64, memref<?xi8>) -> memref<?xi8>\n")
                    w.WriteAscii("    func.return %res : memref<?xi8>\n")
                    w.WriteAscii("  }\n")
                    w.WriteAscii("  func.func private @__map_try_find(%key: i64, %m: memref<?xi8>, %isStr: i1) -> memref<?xi8> {\n")
                    w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                    w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                    w.WriteAscii("    %c16 = arith.constant 16 : index\n")
                    w.WriteAscii("    %c24 = arith.constant 24 : index\n")
                    w.WriteAscii("    %tE = arith.constant 1012 : i64\n")
                    w.WriteAscii("    %z8 = arith.constant 0 : i8\n")
                    w.WriteAscii("    %o8 = arith.constant 1 : i8\n")
                    w.WriteAscii("    %f0 = arith.constant false\n")
                    w.WriteAscii("    %t0 = arith.constant true\n")
                    w.WriteAscii("    %rawO = memref.alloc() : memref<16xi8>\n")
                    w.WriteAscii("    %opt = memref.cast %rawO : memref<16xi8> to memref<?xi8>\n")
                    w.WriteAscii("    %otV = memref.view %opt[%c0][] : memref<?xi8> to memref<1xi8>\n")
                    w.WriteAscii("    memref.store %z8, %otV[%c0] : memref<1xi8>\n")
                    w.WriteAscii("    %cur = memref.alloca() : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    %found = memref.alloca() : memref<i1>\n")
                    w.WriteAscii("    memref.store %m, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    memref.store %f0, %found[] : memref<i1>\n")
                    w.WriteAscii("    scf.while : () -> () {\n")
                    w.WriteAscii("      %fd = memref.load %found[] : memref<i1>\n")
                    w.WriteAscii("      %nf = arith.xori %fd, %t0 : i1\n")
                    w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %v0 = memref.view %c[%c0][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %tg = memref.load %v0[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %isE = arith.cmpi eq, %tg, %tE : i64\n")
                    w.WriteAscii("      %go = arith.andi %nf, %isE : i1\n")
                    w.WriteAscii("      scf.condition(%go)\n")
                    w.WriteAscii("    } do {\n")
                    w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %kv = memref.view %c[%c8][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %k = memref.load %kv[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %eq = func.call @__phg_bits_eq(%k, %key, %isStr) : (i64, i64, i1) -> i1\n")
                    w.WriteAscii("      scf.if %eq {\n")
                    w.WriteAscii("        %vv = memref.view %c[%c16][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("        %v = memref.load %vv[%c0] : memref<1xi64>\n")
                    w.WriteAscii("        memref.store %o8, %otV[%c0] : memref<1xi8>\n")
                    w.WriteAscii("        %ovV = memref.view %opt[%c8][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("        memref.store %v, %ovV[%c0] : memref<1xi64>\n")
                    w.WriteAscii("        memref.store %t0, %found[] : memref<i1>\n")
                    w.WriteAscii("      }\n")
                    w.WriteAscii("      %nv = memref.view %c[%c24][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %nH = memref.load %nv[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %nxt = func.call @__phg_unbox_ref(%nH) : (i64) -> memref<?xi8>\n")
                    w.WriteAscii("      memref.store %nxt, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      scf.yield\n")
                    w.WriteAscii("    }\n")
                    w.WriteAscii("    func.return %opt : memref<?xi8>\n")
                    w.WriteAscii("  }\n")
                if seqCount > 0 || usesSeqRuntime then
                    w.WriteAscii("  func.func private @__map_forall(%pred: memref<?xi8>, %m: memref<?xi8>) -> i1 {\n")
                    w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                    w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                    w.WriteAscii("    %c16 = arith.constant 16 : index\n")
                    w.WriteAscii("    %c24 = arith.constant 24 : index\n")
                    w.WriteAscii("    %tE = arith.constant 1012 : i64\n")
                    w.WriteAscii("    %z64 = arith.constant 0 : i64\n")
                    w.WriteAscii("    %f0 = arith.constant false\n")
                    w.WriteAscii("    %t0 = arith.constant true\n")
                    w.WriteAscii("    %cur = memref.alloca() : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    %ok = memref.alloca() : memref<i1>\n")
                    w.WriteAscii("    memref.store %m, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    memref.store %t0, %ok[] : memref<i1>\n")
                    w.WriteAscii("    scf.while : () -> () {\n")
                    w.WriteAscii("      %a = memref.load %ok[] : memref<i1>\n")
                    w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %v0 = memref.view %c[%c0][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %tg = memref.load %v0[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %isE = arith.cmpi eq, %tg, %tE : i64\n")
                    w.WriteAscii("      %go = arith.andi %a, %isE : i1\n")
                    w.WriteAscii("      scf.condition(%go)\n")
                    w.WriteAscii("    } do {\n")
                    w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %kv = memref.view %c[%c8][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %k = memref.load %kv[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %vv = memref.view %c[%c16][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %v = memref.load %vv[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %pb = func.call @__seq_invoke2(%pred, %k, %v) : (memref<?xi8>, i64, i64) -> i64\n")
                    w.WriteAscii("      %fail = arith.cmpi eq, %pb, %z64 : i64\n")
                    w.WriteAscii("      scf.if %fail {\n")
                    w.WriteAscii("        memref.store %f0, %ok[] : memref<i1>\n")
                    w.WriteAscii("      }\n")
                    w.WriteAscii("      %nv = memref.view %c[%c24][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %nH = memref.load %nv[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %nxt = func.call @__phg_unbox_ref(%nH) : (i64) -> memref<?xi8>\n")
                    w.WriteAscii("      memref.store %nxt, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      scf.yield\n")
                    w.WriteAscii("    }\n")
                    w.WriteAscii("    %r = memref.load %ok[] : memref<i1>\n")
                    w.WriteAscii("    func.return %r : i1\n")
                    w.WriteAscii("  }\n")

            if usesSetRuntime then
                usesRefBoxing <- true
                w.WriteAscii("  func.func private @__set_empty() -> memref<?xi8> {\n")
                w.WriteAscii("    %raw = memref.alloc() : memref<24xi8>\n")
                w.WriteAscii("    %buf = memref.cast %raw : memref<24xi8> to memref<?xi8>\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %tNil = arith.constant 1015 : i64\n")
                w.WriteAscii("    %v0 = memref.view %buf[%c0][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    memref.store %tNil, %v0[%c0] : memref<1xi64>\n")
                w.WriteAscii("    func.return %buf : memref<?xi8>\n")
                w.WriteAscii("  }\n")
                w.WriteAscii("  func.func private @__set_cons(%x: i64, %nxt: memref<?xi8>) -> memref<?xi8> {\n")
                w.WriteAscii("    %raw = memref.alloc() : memref<24xi8>\n")
                w.WriteAscii("    %buf = memref.cast %raw : memref<24xi8> to memref<?xi8>\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                w.WriteAscii("    %c16 = arith.constant 16 : index\n")
                w.WriteAscii("    %tE = arith.constant 1016 : i64\n")
                w.WriteAscii("    %nH = func.call @__phg_box_ref(%nxt) : (memref<?xi8>) -> i64\n")
                w.WriteAscii("    %v0 = memref.view %buf[%c0][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    memref.store %tE, %v0[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %v1 = memref.view %buf[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    memref.store %x, %v1[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %v2 = memref.view %buf[%c16][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    memref.store %nH, %v2[%c0] : memref<1xi64>\n")
                w.WriteAscii("    func.return %buf : memref<?xi8>\n")
                w.WriteAscii("  }\n")
                w.WriteAscii("  func.func private @__set_is_empty(%s: memref<?xi8>) -> i1 {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %tE = arith.constant 1016 : i64\n")
                w.WriteAscii("    %v0 = memref.view %s[%c0][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("    %tg = memref.load %v0[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %ne = arith.cmpi ne, %tg, %tE : i64\n")
                w.WriteAscii("    func.return %ne : i1\n")
                w.WriteAscii("  }\n")
                w.WriteAscii("  func.func private @__set_count(%s: memref<?xi8>) -> i64 {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c16 = arith.constant 16 : index\n")
                w.WriteAscii("    %tE = arith.constant 1016 : i64\n")
                w.WriteAscii("    %z64 = arith.constant 0 : i64\n")
                w.WriteAscii("    %o64 = arith.constant 1 : i64\n")
                w.WriteAscii("    %cur = memref.alloca() : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("    %cnt = memref.alloca() : memref<i64>\n")
                w.WriteAscii("    memref.store %s, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("    memref.store %z64, %cnt[] : memref<i64>\n")
                w.WriteAscii("    scf.while : () -> () {\n")
                w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("      %v0 = memref.view %c[%c0][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("      %tg = memref.load %v0[%c0] : memref<1xi64>\n")
                w.WriteAscii("      %isE = arith.cmpi eq, %tg, %tE : i64\n")
                w.WriteAscii("      scf.condition(%isE)\n")
                w.WriteAscii("    } do {\n")
                w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("      %nv = memref.view %c[%c16][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("      %nH = memref.load %nv[%c0] : memref<1xi64>\n")
                w.WriteAscii("      %nxt = func.call @__phg_unbox_ref(%nH) : (i64) -> memref<?xi8>\n")
                w.WriteAscii("      memref.store %nxt, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("      %n0 = memref.load %cnt[] : memref<i64>\n")
                w.WriteAscii("      %n1 = arith.addi %n0, %o64 : i64\n")
                w.WriteAscii("      memref.store %n1, %cnt[] : memref<i64>\n")
                w.WriteAscii("      scf.yield\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %r = memref.load %cnt[] : memref<i64>\n")
                w.WriteAscii("    func.return %r : i64\n")
                w.WriteAscii("  }\n")
                if usesBitsEq then
                    w.WriteAscii("  func.func private @__set_contains(%x: i64, %s: memref<?xi8>, %isStr: i1) -> i1 {\n")
                    w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                    w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                    w.WriteAscii("    %c16 = arith.constant 16 : index\n")
                    w.WriteAscii("    %tE = arith.constant 1016 : i64\n")
                    w.WriteAscii("    %f0 = arith.constant false\n")
                    w.WriteAscii("    %t0 = arith.constant true\n")
                    w.WriteAscii("    %cur = memref.alloca() : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    %found = memref.alloca() : memref<i1>\n")
                    w.WriteAscii("    memref.store %s, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    memref.store %f0, %found[] : memref<i1>\n")
                    w.WriteAscii("    scf.while : () -> () {\n")
                    w.WriteAscii("      %fd = memref.load %found[] : memref<i1>\n")
                    w.WriteAscii("      %nf = arith.xori %fd, %t0 : i1\n")
                    w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %v0 = memref.view %c[%c0][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %tg = memref.load %v0[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %isE = arith.cmpi eq, %tg, %tE : i64\n")
                    w.WriteAscii("      %go = arith.andi %nf, %isE : i1\n")
                    w.WriteAscii("      scf.condition(%go)\n")
                    w.WriteAscii("    } do {\n")
                    w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %ev = memref.view %c[%c8][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %el = memref.load %ev[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %eq = func.call @__phg_bits_eq(%el, %x, %isStr) : (i64, i64, i1) -> i1\n")
                    w.WriteAscii("      scf.if %eq {\n")
                    w.WriteAscii("        memref.store %t0, %found[] : memref<i1>\n")
                    w.WriteAscii("      }\n")
                    w.WriteAscii("      %nv = memref.view %c[%c16][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %nH = memref.load %nv[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %nxt = func.call @__phg_unbox_ref(%nH) : (i64) -> memref<?xi8>\n")
                    w.WriteAscii("      memref.store %nxt, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      scf.yield\n")
                    w.WriteAscii("    }\n")
                    w.WriteAscii("    %r = memref.load %found[] : memref<i1>\n")
                    w.WriteAscii("    func.return %r : i1\n")
                    w.WriteAscii("  }\n")
                    w.WriteAscii("  func.func private @__set_add(%x: i64, %s: memref<?xi8>, %isStr: i1) -> memref<?xi8> {\n")
                    w.WriteAscii("    %has = func.call @__set_contains(%x, %s, %isStr) : (i64, memref<?xi8>, i1) -> i1\n")
                    w.WriteAscii("    %r = scf.if %has -> (memref<?xi8>) {\n")
                    w.WriteAscii("      scf.yield %s : memref<?xi8>\n")
                    w.WriteAscii("    } else {\n")
                    w.WriteAscii("      %ns = func.call @__set_cons(%x, %s) : (i64, memref<?xi8>) -> memref<?xi8>\n")
                    w.WriteAscii("      scf.yield %ns : memref<?xi8>\n")
                    w.WriteAscii("    }\n")
                    w.WriteAscii("    func.return %r : memref<?xi8>\n")
                    w.WriteAscii("  }\n")
                    w.WriteAscii("  func.func private @__set_remove(%x: i64, %s: memref<?xi8>, %isStr: i1) -> memref<?xi8> {\n")
                    w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                    w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                    w.WriteAscii("    %c16 = arith.constant 16 : index\n")
                    w.WriteAscii("    %tE = arith.constant 1016 : i64\n")
                    w.WriteAscii("    %t0 = arith.constant true\n")
                    w.WriteAscii("    %acc = memref.alloca() : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    %cur = memref.alloca() : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    %emp = func.call @__set_empty() : () -> memref<?xi8>\n")
                    w.WriteAscii("    memref.store %emp, %acc[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    memref.store %s, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    scf.while : () -> () {\n")
                    w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %v0 = memref.view %c[%c0][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %tg = memref.load %v0[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %isE = arith.cmpi eq, %tg, %tE : i64\n")
                    w.WriteAscii("      scf.condition(%isE)\n")
                    w.WriteAscii("    } do {\n")
                    w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %ev = memref.view %c[%c8][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %el = memref.load %ev[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %eq = func.call @__phg_bits_eq(%el, %x, %isStr) : (i64, i64, i1) -> i1\n")
                    w.WriteAscii("      %keep = arith.xori %eq, %t0 : i1\n")
                    w.WriteAscii("      scf.if %keep {\n")
                    w.WriteAscii("        %a0 = memref.load %acc[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("        %a1 = func.call @__set_cons(%el, %a0) : (i64, memref<?xi8>) -> memref<?xi8>\n")
                    w.WriteAscii("        memref.store %a1, %acc[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      }\n")
                    w.WriteAscii("      %nv = memref.view %c[%c16][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %nH = memref.load %nv[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %nxt = func.call @__phg_unbox_ref(%nH) : (i64) -> memref<?xi8>\n")
                    w.WriteAscii("      memref.store %nxt, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      scf.yield\n")
                    w.WriteAscii("    }\n")
                    w.WriteAscii("    %r = memref.load %acc[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    func.return %r : memref<?xi8>\n")
                    w.WriteAscii("  }\n")
                    w.WriteAscii("  func.func private @__set_union(%sa: memref<?xi8>, %sb: memref<?xi8>, %isStr: i1) -> memref<?xi8> {\n")
                    w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                    w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                    w.WriteAscii("    %c16 = arith.constant 16 : index\n")
                    w.WriteAscii("    %tE = arith.constant 1016 : i64\n")
                    w.WriteAscii("    %acc = memref.alloca() : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    %cur = memref.alloca() : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    memref.store %sa, %acc[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    memref.store %sb, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    scf.while : () -> () {\n")
                    w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %v0 = memref.view %c[%c0][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %tg = memref.load %v0[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %isE = arith.cmpi eq, %tg, %tE : i64\n")
                    w.WriteAscii("      scf.condition(%isE)\n")
                    w.WriteAscii("    } do {\n")
                    w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %ev = memref.view %c[%c8][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %el = memref.load %ev[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %a0 = memref.load %acc[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %a1 = func.call @__set_add(%el, %a0, %isStr) : (i64, memref<?xi8>, i1) -> memref<?xi8>\n")
                    w.WriteAscii("      memref.store %a1, %acc[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %nv = memref.view %c[%c16][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %nH = memref.load %nv[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %nxt = func.call @__phg_unbox_ref(%nH) : (i64) -> memref<?xi8>\n")
                    w.WriteAscii("      memref.store %nxt, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      scf.yield\n")
                    w.WriteAscii("    }\n")
                    w.WriteAscii("    %r = memref.load %acc[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    func.return %r : memref<?xi8>\n")
                    w.WriteAscii("  }\n")
                    w.WriteAscii("  func.func private @__set_intersect(%sa: memref<?xi8>, %sb: memref<?xi8>, %isStr: i1) -> memref<?xi8> {\n")
                    w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                    w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                    w.WriteAscii("    %c16 = arith.constant 16 : index\n")
                    w.WriteAscii("    %tE = arith.constant 1016 : i64\n")
                    w.WriteAscii("    %acc = memref.alloca() : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    %cur = memref.alloca() : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    %emp = func.call @__set_empty() : () -> memref<?xi8>\n")
                    w.WriteAscii("    memref.store %emp, %acc[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    memref.store %sa, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    scf.while : () -> () {\n")
                    w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %v0 = memref.view %c[%c0][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %tg = memref.load %v0[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %isE = arith.cmpi eq, %tg, %tE : i64\n")
                    w.WriteAscii("      scf.condition(%isE)\n")
                    w.WriteAscii("    } do {\n")
                    w.WriteAscii("      %c = memref.load %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      %ev = memref.view %c[%c8][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %el = memref.load %ev[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %inB = func.call @__set_contains(%el, %sb, %isStr) : (i64, memref<?xi8>, i1) -> i1\n")
                    w.WriteAscii("      scf.if %inB {\n")
                    w.WriteAscii("        %a0 = memref.load %acc[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("        %a1 = func.call @__set_cons(%el, %a0) : (i64, memref<?xi8>) -> memref<?xi8>\n")
                    w.WriteAscii("        memref.store %a1, %acc[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      }\n")
                    w.WriteAscii("      %nv = memref.view %c[%c16][] : memref<?xi8> to memref<1xi64>\n")
                    w.WriteAscii("      %nH = memref.load %nv[%c0] : memref<1xi64>\n")
                    w.WriteAscii("      %nxt = func.call @__phg_unbox_ref(%nH) : (i64) -> memref<?xi8>\n")
                    w.WriteAscii("      memref.store %nxt, %cur[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("      scf.yield\n")
                    w.WriteAscii("    }\n")
                    w.WriteAscii("    %r = memref.load %acc[%c0] : memref<1xmemref<?xi8>>\n")
                    w.WriteAscii("    func.return %r : memref<?xi8>\n")
                    w.WriteAscii("  }\n")

            if usesStrConcat then
                usesStrConcat2 <- true
                usesRefBoxing <- true
                w.WriteAscii("  func.func private @__str_concat_list(%sep: memref<?xi8>, %src: memref<?xi8>) -> memref<?xi8> {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c8 = arith.constant 8 : index\n")
                w.WriteAscii("    %f0 = arith.constant false\n")
                w.WriteAscii("    %t0 = arith.constant true\n")
                w.WriteAscii("    %f = func.call @__seq_alloc_frame() : () -> memref<?xi8>\n")
                w.WriteAscii("    %c1i = arith.constant 1 : index\n")
                w.WriteAscii("    %emptyRaw = memref.alloc(%c1i) : memref<?xi8>\n")
                w.WriteAscii("    %nul0 = arith.constant 0 : i8\n")
                w.WriteAscii("    memref.store %nul0, %emptyRaw[%c0] : memref<?xi8>\n")
                w.WriteAscii("    %emptyS = memref.subview %emptyRaw[0][%c0][1] : memref<?xi8> to memref<?xi8>\n")
                w.WriteAscii("    %acc = memref.alloca() : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("    %has = memref.alloca() : memref<i1>\n")
                w.WriteAscii("    memref.store %emptyS, %acc[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("    memref.store %f0, %has[] : memref<i1>\n")
                w.WriteAscii("    scf.while : () -> () {\n")
                w.WriteAscii("      %ok = func.call @__seq_move_next(%src, %f) : (memref<?xi8>, memref<?xi8>) -> i1\n")
                w.WriteAscii("      scf.condition(%ok)\n")
                w.WriteAscii("    } do {\n")
                w.WriteAscii("      %v = memref.view %f[%c8][] : memref<?xi8> to memref<1xi64>\n")
                w.WriteAscii("      %elH = memref.load %v[%c0] : memref<1xi64>\n")
                w.WriteAscii("      %elS = func.call @__phg_unbox_ref(%elH) : (i64) -> memref<?xi8>\n")
                w.WriteAscii("      %h = memref.load %has[] : memref<i1>\n")
                w.WriteAscii("      scf.if %h {\n")
                w.WriteAscii("        %a0 = memref.load %acc[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("        %a1 = func.call @__phg_str_concat2(%a0, %sep) : (memref<?xi8>, memref<?xi8>) -> memref<?xi8>\n")
                w.WriteAscii("        %a2 = func.call @__phg_str_concat2(%a1, %elS) : (memref<?xi8>, memref<?xi8>) -> memref<?xi8>\n")
                w.WriteAscii("        memref.store %a2, %acc[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("      } else {\n")
                w.WriteAscii("        memref.store %elS, %acc[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("        memref.store %t0, %has[] : memref<i1>\n")
                w.WriteAscii("      }\n")
                w.WriteAscii("      scf.yield\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %r = memref.load %acc[%c0] : memref<1xmemref<?xi8>>\n")
                w.WriteAscii("    func.return %r : memref<?xi8>\n")
                w.WriteAscii("  }\n")

            if usesFormatInt then
                w.WriteAscii("  func.func private @__phg_format_int(%n: i64) -> memref<?xi8> {\n")
                w.WriteAscii("    %tmp = memref.alloca() : memref<24xi8>\n")
                w.WriteAscii("    %c0i = arith.constant 0 : index\n")
                w.WriteAscii("    %c1i = arith.constant 1 : index\n")
                w.WriteAscii("    %z64 = arith.constant 0 : i64\n")
                w.WriteAscii("    %ten = arith.constant 10 : i64\n")
                w.WriteAscii("    %asc0 = arith.constant 48 : i64\n")
                w.WriteAscii("    %dash = arith.constant 45 : i8\n")
                w.WriteAscii("    %isNeg = arith.cmpi slt, %n, %z64 : i64\n")
                w.WriteAscii("    %negN = arith.subi %z64, %n : i64\n")
                w.WriteAscii("    %absN = arith.select %isNeg, %negN, %n : i64\n")
                w.WriteAscii("    %cur = memref.alloca() : memref<i64>\n")
                w.WriteAscii("    %len = memref.alloca() : memref<index>\n")
                w.WriteAscii("    memref.store %absN, %cur[] : memref<i64>\n")
                w.WriteAscii("    memref.store %c0i, %len[] : memref<index>\n")
                w.WriteAscii("    %isZ = arith.cmpi eq, %absN, %z64 : i64\n")
                w.WriteAscii("    scf.if %isZ {\n")
                w.WriteAscii("      %ch0 = arith.constant 48 : i8\n")
                w.WriteAscii("      memref.store %ch0, %tmp[%c0i] : memref<24xi8>\n")
                w.WriteAscii("      memref.store %c1i, %len[] : memref<index>\n")
                w.WriteAscii("    } else {\n")
                w.WriteAscii("      scf.while : () -> () {\n")
                w.WriteAscii("        %v = memref.load %cur[] : memref<i64>\n")
                w.WriteAscii("        %gt = arith.cmpi sgt, %v, %z64 : i64\n")
                w.WriteAscii("        scf.condition(%gt)\n")
                w.WriteAscii("      } do {\n")
                w.WriteAscii("        %v = memref.load %cur[] : memref<i64>\n")
                w.WriteAscii("        %d = arith.remsi %v, %ten : i64\n")
                w.WriteAscii("        %q = arith.divsi %v, %ten : i64\n")
                w.WriteAscii("        memref.store %q, %cur[] : memref<i64>\n")
                w.WriteAscii("        %c64 = arith.addi %d, %asc0 : i64\n")
                w.WriteAscii("        %c8 = arith.trunci %c64 : i64 to i8\n")
                w.WriteAscii("        %p = memref.load %len[] : memref<index>\n")
                w.WriteAscii("        memref.store %c8, %tmp[%p] : memref<24xi8>\n")
                w.WriteAscii("        %np = arith.addi %p, %c1i : index\n")
                w.WriteAscii("        memref.store %np, %len[] : memref<index>\n")
                w.WriteAscii("        scf.yield\n")
                w.WriteAscii("      }\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    scf.if %isNeg {\n")
                w.WriteAscii("      %p = memref.load %len[] : memref<index>\n")
                w.WriteAscii("      memref.store %dash, %tmp[%p] : memref<24xi8>\n")
                w.WriteAscii("      %np = arith.addi %p, %c1i : index\n")
                w.WriteAscii("      memref.store %np, %len[] : memref<index>\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %tot = memref.load %len[] : memref<index>\n")
                w.WriteAscii("    %tot1 = arith.addi %tot, %c1i : index\n")
                w.WriteAscii("    %outRaw = memref.alloc(%tot1) : memref<?xi8>\n")
                w.WriteAscii("    %last = arith.subi %tot, %c1i : index\n")
                w.WriteAscii("    scf.for %i = %c0i to %tot step %c1i {\n")
                w.WriteAscii("      %srcI = arith.subi %last, %i : index\n")
                w.WriteAscii("      %ch = memref.load %tmp[%srcI] : memref<24xi8>\n")
                w.WriteAscii("      memref.store %ch, %outRaw[%i] : memref<?xi8>\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %nul = arith.constant 0 : i8\n")
                w.WriteAscii("    memref.store %nul, %outRaw[%tot] : memref<?xi8>\n")
                w.WriteAscii("    %out = memref.subview %outRaw[0][%tot][1] : memref<?xi8> to memref<?xi8>\n")
                w.WriteAscii("    func.return %out : memref<?xi8>\n")
                w.WriteAscii("  }\n")

            if usesStrConcat2 then
                w.WriteAscii("  func.func private @__phg_str_concat2(%a: memref<?xi8>, %b: memref<?xi8>) -> memref<?xi8> {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c1 = arith.constant 1 : index\n")
                w.WriteAscii("    %la = memref.dim %a, %c0 : memref<?xi8>\n")
                w.WriteAscii("    %lb = memref.dim %b, %c0 : memref<?xi8>\n")
                w.WriteAscii("    %tot = arith.addi %la, %lb : index\n")
                w.WriteAscii("    %tot1 = arith.addi %tot, %c1 : index\n")
                w.WriteAscii("    %outRaw = memref.alloc(%tot1) : memref<?xi8>\n")
                w.WriteAscii("    scf.for %i = %c0 to %la step %c1 {\n")
                w.WriteAscii("      %ch = memref.load %a[%i] : memref<?xi8>\n")
                w.WriteAscii("      memref.store %ch, %outRaw[%i] : memref<?xi8>\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    scf.for %j = %c0 to %lb step %c1 {\n")
                w.WriteAscii("      %ch = memref.load %b[%j] : memref<?xi8>\n")
                w.WriteAscii("      %dst = arith.addi %la, %j : index\n")
                w.WriteAscii("      memref.store %ch, %outRaw[%dst] : memref<?xi8>\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %nul = arith.constant 0 : i8\n")
                w.WriteAscii("    memref.store %nul, %outRaw[%tot] : memref<?xi8>\n")
                w.WriteAscii("    %out = memref.subview %outRaw[0][%tot][1] : memref<?xi8> to memref<?xi8>\n")
                w.WriteAscii("    func.return %out : memref<?xi8>\n")
                w.WriteAscii("  }\n")

            if usesStrEq then
                w.WriteAscii("  func.func private @__phg_str_eq(%a: memref<?xi8>, %b: memref<?xi8>) -> i1 {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c1 = arith.constant 1 : index\n")
                w.WriteAscii("    %la = memref.dim %a, %c0 : memref<?xi8>\n")
                w.WriteAscii("    %lb = memref.dim %b, %c0 : memref<?xi8>\n")
                w.WriteAscii("    %sameLen = arith.cmpi eq, %la, %lb : index\n")
                w.WriteAscii("    %res = scf.if %sameLen -> (i1) {\n")
                w.WriteAscii("      %okSlot = memref.alloca() : memref<i1>\n")
                w.WriteAscii("      %cT = arith.constant true\n")
                w.WriteAscii("      memref.store %cT, %okSlot[] : memref<i1>\n")
                w.WriteAscii("      scf.for %i = %c0 to %la step %c1 {\n")
                w.WriteAscii("        %ca = memref.load %a[%i] : memref<?xi8>\n")
                w.WriteAscii("        %cb = memref.load %b[%i] : memref<?xi8>\n")
                w.WriteAscii("        %eq = arith.cmpi eq, %ca, %cb : i8\n")
                w.WriteAscii("        %cur = memref.load %okSlot[] : memref<i1>\n")
                w.WriteAscii("        %nxt = arith.andi %cur, %eq : i1\n")
                w.WriteAscii("        memref.store %nxt, %okSlot[] : memref<i1>\n")
                w.WriteAscii("      }\n")
                w.WriteAscii("      %ok = memref.load %okSlot[] : memref<i1>\n")
                w.WriteAscii("      scf.yield %ok : i1\n")
                w.WriteAscii("    } else {\n")
                w.WriteAscii("      %cF = arith.constant false\n")
                w.WriteAscii("      scf.yield %cF : i1\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    func.return %res : i1\n")
                w.WriteAscii("  }\n")

            if usesFormatFloat then
                w.WriteAscii("  func.func private @__phg_format_float(%x: f64) -> memref<?xi8> {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c1 = arith.constant 1 : index\n")
                w.WriteAscii("    %c6 = arith.constant 6 : index\n")
                w.WriteAscii("    %zf = arith.constant 0.000000e+00 : f64\n")
                w.WriteAscii("    %scale = arith.constant 1.000000e+06 : f64\n")
                w.WriteAscii("    %half = arith.constant 5.000000e-01 : f64\n")
                w.WriteAscii("    %isNeg = arith.cmpf olt, %x, %zf : f64\n")
                w.WriteAscii("    %negX = arith.negf %x : f64\n")
                w.WriteAscii("    %absX = arith.select %isNeg, %negX, %x : f64\n")
                w.WriteAscii("    %scaledF = arith.mulf %absX, %scale : f64\n")
                w.WriteAscii("    %roundedF = arith.addf %scaledF, %half : f64\n")
                w.WriteAscii("    %scaled = arith.fptosi %roundedF : f64 to i64\n")
                w.WriteAscii("    %mil = arith.constant 1000000 : i64\n")
                w.WriteAscii("    %intPart = arith.divsi %scaled, %mil : i64\n")
                w.WriteAscii("    %fracPart = arith.remsi %scaled, %mil : i64\n")
                w.WriteAscii("    %intStr = func.call @__phg_format_int(%intPart) : (i64) -> memref<?xi8>\n")
                w.WriteAscii("    %intLen = memref.dim %intStr, %c0 : memref<?xi8>\n")
                w.WriteAscii("    %fracBuf = memref.alloca() : memref<6xi8>\n")
                w.WriteAscii("    %fcur = memref.alloca() : memref<i64>\n")
                w.WriteAscii("    memref.store %fracPart, %fcur[] : memref<i64>\n")
                w.WriteAscii("    %ten = arith.constant 10 : i64\n")
                w.WriteAscii("    %asc0 = arith.constant 48 : i64\n")
                w.WriteAscii("    %c5 = arith.constant 5 : index\n")
                w.WriteAscii("    scf.for %i = %c0 to %c6 step %c1 {\n")
                w.WriteAscii("      %v = memref.load %fcur[] : memref<i64>\n")
                w.WriteAscii("      %d = arith.remsi %v, %ten : i64\n")
                w.WriteAscii("      %q = arith.divsi %v, %ten : i64\n")
                w.WriteAscii("      memref.store %q, %fcur[] : memref<i64>\n")
                w.WriteAscii("      %c64 = arith.addi %d, %asc0 : i64\n")
                w.WriteAscii("      %c8 = arith.trunci %c64 : i64 to i8\n")
                w.WriteAscii("      %pos = arith.subi %c5, %i : index\n")
                w.WriteAscii("      memref.store %c8, %fracBuf[%pos] : memref<6xi8>\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %flenSlot = memref.alloca() : memref<index>\n")
                w.WriteAscii("    memref.store %c6, %flenSlot[] : memref<index>\n")
                w.WriteAscii("    %ch0 = arith.constant 48 : i8\n")
                w.WriteAscii("    scf.while : () -> () {\n")
                w.WriteAscii("      %fl = memref.load %flenSlot[] : memref<index>\n")
                w.WriteAscii("      %gt = arith.cmpi ugt, %fl, %c0 : index\n")
                w.WriteAscii("      %cont = scf.if %gt -> (i1) {\n")
                w.WriteAscii("        %last = arith.subi %fl, %c1 : index\n")
                w.WriteAscii("        %b = memref.load %fracBuf[%last] : memref<6xi8>\n")
                w.WriteAscii("        %is0 = arith.cmpi eq, %b, %ch0 : i8\n")
                w.WriteAscii("        scf.yield %is0 : i1\n")
                w.WriteAscii("      } else {\n")
                w.WriteAscii("        %f = arith.constant false\n")
                w.WriteAscii("        scf.yield %f : i1\n")
                w.WriteAscii("      }\n")
                w.WriteAscii("      scf.condition(%cont)\n")
                w.WriteAscii("    } do {\n")
                w.WriteAscii("      %fl = memref.load %flenSlot[] : memref<index>\n")
                w.WriteAscii("      %nfl = arith.subi %fl, %c1 : index\n")
                w.WriteAscii("      memref.store %nfl, %flenSlot[] : memref<index>\n")
                w.WriteAscii("      scf.yield\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %flen = memref.load %flenSlot[] : memref<index>\n")
                w.WriteAscii("    %signLen = arith.select %isNeg, %c1, %c0 : index\n")
                w.WriteAscii("    %hasFrac = arith.cmpi ugt, %flen, %c0 : index\n")
                w.WriteAscii("    %dotLen = arith.select %hasFrac, %c1, %c0 : index\n")
                w.WriteAscii("    %t0 = arith.addi %signLen, %intLen : index\n")
                w.WriteAscii("    %t1 = arith.addi %t0, %dotLen : index\n")
                w.WriteAscii("    %tot = arith.addi %t1, %flen : index\n")
                w.WriteAscii("    %tot1 = arith.addi %tot, %c1 : index\n")
                w.WriteAscii("    %outRaw = memref.alloc(%tot1) : memref<?xi8>\n")
                w.WriteAscii("    scf.if %isNeg {\n")
                w.WriteAscii("      %dash = arith.constant 45 : i8\n")
                w.WriteAscii("      memref.store %dash, %outRaw[%c0] : memref<?xi8>\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    scf.for %i = %c0 to %intLen step %c1 {\n")
                w.WriteAscii("      %ch = memref.load %intStr[%i] : memref<?xi8>\n")
                w.WriteAscii("      %dst = arith.addi %signLen, %i : index\n")
                w.WriteAscii("      memref.store %ch, %outRaw[%dst] : memref<?xi8>\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    scf.if %hasFrac {\n")
                w.WriteAscii("      %dot = arith.constant 46 : i8\n")
                w.WriteAscii("      memref.store %dot, %outRaw[%t0] : memref<?xi8>\n")
                w.WriteAscii("      scf.for %j = %c0 to %flen step %c1 {\n")
                w.WriteAscii("        %ch = memref.load %fracBuf[%j] : memref<6xi8>\n")
                w.WriteAscii("        %dst = arith.addi %t1, %j : index\n")
                w.WriteAscii("        memref.store %ch, %outRaw[%dst] : memref<?xi8>\n")
                w.WriteAscii("      }\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %nul = arith.constant 0 : i8\n")
                w.WriteAscii("    memref.store %nul, %outRaw[%tot] : memref<?xi8>\n")
                w.WriteAscii("    %out = memref.subview %outRaw[0][%tot][1] : memref<?xi8> to memref<?xi8>\n")
                w.WriteAscii("    func.return %out : memref<?xi8>\n")
                w.WriteAscii("  }\n")

            if usesStdin then
                w.WriteAscii("  func.func private @__phg_read_stdin(memref<?xi8>, i64) -> i64\n")
                w.WriteAscii("  func.func private @__phg_readln() -> memref<?xi8> {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c1 = arith.constant 1 : index\n")
                w.WriteAscii("    %capI = arith.constant 1024 : index\n")
                w.WriteAscii("    %cap64 = arith.constant 1024 : i64\n")
                w.WriteAscii("    %tmp = memref.alloc(%capI) : memref<?xi8>\n")
                w.WriteAscii("    %n64 = func.call @__phg_read_stdin(%tmp, %cap64) : (memref<?xi8>, i64) -> i64\n")
                w.WriteAscii("    %nIdx = arith.index_cast %n64 : i64 to index\n")
                w.WriteAscii("    %nPlus1 = arith.addi %nIdx, %c1 : index\n")
                w.WriteAscii("    %outRaw = memref.alloc(%nPlus1) : memref<?xi8>\n")
                w.WriteAscii("    scf.for %i = %c0 to %nIdx step %c1 {\n")
                w.WriteAscii("      %ch = memref.load %tmp[%i] : memref<?xi8>\n")
                w.WriteAscii("      memref.store %ch, %outRaw[%i] : memref<?xi8>\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %nul = arith.constant 0 : i8\n")
                w.WriteAscii("    memref.store %nul, %outRaw[%nIdx] : memref<?xi8>\n")
                w.WriteAscii("    %out = memref.subview %outRaw[0][%nIdx][1] : memref<?xi8> to memref<?xi8>\n")
                w.WriteAscii("    func.return %out : memref<?xi8>\n")
                w.WriteAscii("  }\n")

            if usesStrContains then
                w.WriteAscii("  func.func private @__phg_str_contains_char(%s: memref<?xi8>, %ch32: i32) -> i1 {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c1 = arith.constant 1 : index\n")
                w.WriteAscii("    %len = memref.dim %s, %c0 : memref<?xi8>\n")
                w.WriteAscii("    %ch8 = arith.trunci %ch32 : i32 to i8\n")
                w.WriteAscii("    %found = memref.alloca() : memref<i1>\n")
                w.WriteAscii("    %cF = arith.constant false\n")
                w.WriteAscii("    memref.store %cF, %found[] : memref<i1>\n")
                w.WriteAscii("    scf.for %i = %c0 to %len step %c1 {\n")
                w.WriteAscii("      %b = memref.load %s[%i] : memref<?xi8>\n")
                w.WriteAscii("      %eq = arith.cmpi eq, %b, %ch8 : i8\n")
                w.WriteAscii("      %cur = memref.load %found[] : memref<i1>\n")
                w.WriteAscii("      %nxt = arith.ori %cur, %eq : i1\n")
                w.WriteAscii("      memref.store %nxt, %found[] : memref<i1>\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %res = memref.load %found[] : memref<i1>\n")
                w.WriteAscii("    func.return %res : i1\n")
                w.WriteAscii("  }\n")

            if usesParseInt then
                w.WriteAscii("  func.func private @__phg_parse_int(%s: memref<?xi8>) -> i64 {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c1 = arith.constant 1 : index\n")
                w.WriteAscii("    %len = memref.dim %s, %c0 : memref<?xi8>\n")
                w.WriteAscii("    %acc = memref.alloca() : memref<i64>\n")
                w.WriteAscii("    %neg = memref.alloca() : memref<i1>\n")
                w.WriteAscii("    %z64 = arith.constant 0 : i64\n")
                w.WriteAscii("    %cF = arith.constant false\n")
                w.WriteAscii("    %cT = arith.constant true\n")
                w.WriteAscii("    %ten = arith.constant 10 : i64\n")
                w.WriteAscii("    %dash = arith.constant 45 : i8\n")
                w.WriteAscii("    %asc0 = arith.constant 48 : i8\n")
                w.WriteAscii("    %asc9 = arith.constant 57 : i8\n")
                w.WriteAscii("    memref.store %z64, %acc[] : memref<i64>\n")
                w.WriteAscii("    memref.store %cF, %neg[] : memref<i1>\n")
                w.WriteAscii("    scf.for %i = %c0 to %len step %c1 {\n")
                w.WriteAscii("      %b = memref.load %s[%i] : memref<?xi8>\n")
                w.WriteAscii("      %isDash = arith.cmpi eq, %b, %dash : i8\n")
                w.WriteAscii("      scf.if %isDash {\n")
                w.WriteAscii("        memref.store %cT, %neg[] : memref<i1>\n")
                w.WriteAscii("      }\n")
                w.WriteAscii("      %ge0 = arith.cmpi uge, %b, %asc0 : i8\n")
                w.WriteAscii("      %le9 = arith.cmpi ule, %b, %asc9 : i8\n")
                w.WriteAscii("      %isDig = arith.andi %ge0, %le9 : i1\n")
                w.WriteAscii("      scf.if %isDig {\n")
                w.WriteAscii("        %d8 = arith.subi %b, %asc0 : i8\n")
                w.WriteAscii("        %d64 = arith.extui %d8 : i8 to i64\n")
                w.WriteAscii("        %cur = memref.load %acc[] : memref<i64>\n")
                w.WriteAscii("        %m = arith.muli %cur, %ten : i64\n")
                w.WriteAscii("        %nx = arith.addi %m, %d64 : i64\n")
                w.WriteAscii("        memref.store %nx, %acc[] : memref<i64>\n")
                w.WriteAscii("      }\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %v = memref.load %acc[] : memref<i64>\n")
                w.WriteAscii("    %isN = memref.load %neg[] : memref<i1>\n")
                w.WriteAscii("    %nv = arith.subi %z64, %v : i64\n")
                w.WriteAscii("    %out = arith.select %isN, %nv, %v : i64\n")
                w.WriteAscii("    func.return %out : i64\n")
                w.WriteAscii("  }\n")

            if usesParseFloat then
                w.WriteAscii("  func.func private @__phg_parse_float(%s: memref<?xi8>) -> f64 {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c1 = arith.constant 1 : index\n")
                w.WriteAscii("    %len = memref.dim %s, %c0 : memref<?xi8>\n")
                w.WriteAscii("    %acc = memref.alloca() : memref<f64>\n")
                w.WriteAscii("    %scale = memref.alloca() : memref<f64>\n")
                w.WriteAscii("    %inFrac = memref.alloca() : memref<i1>\n")
                w.WriteAscii("    %neg = memref.alloca() : memref<i1>\n")
                w.WriteAscii("    %zf = arith.constant 0.000000e+00 : f64\n")
                w.WriteAscii("    %onef = arith.constant 1.000000e+00 : f64\n")
                w.WriteAscii("    %tenf = arith.constant 1.000000e+01 : f64\n")
                w.WriteAscii("    %cF = arith.constant false\n")
                w.WriteAscii("    %cT = arith.constant true\n")
                w.WriteAscii("    %dash = arith.constant 45 : i8\n")
                w.WriteAscii("    %dot = arith.constant 46 : i8\n")
                w.WriteAscii("    %asc0 = arith.constant 48 : i8\n")
                w.WriteAscii("    %asc9 = arith.constant 57 : i8\n")
                w.WriteAscii("    memref.store %zf, %acc[] : memref<f64>\n")
                w.WriteAscii("    memref.store %onef, %scale[] : memref<f64>\n")
                w.WriteAscii("    memref.store %cF, %inFrac[] : memref<i1>\n")
                w.WriteAscii("    memref.store %cF, %neg[] : memref<i1>\n")
                w.WriteAscii("    scf.for %i = %c0 to %len step %c1 {\n")
                w.WriteAscii("      %b = memref.load %s[%i] : memref<?xi8>\n")
                w.WriteAscii("      %isDash = arith.cmpi eq, %b, %dash : i8\n")
                w.WriteAscii("      scf.if %isDash {\n")
                w.WriteAscii("        memref.store %cT, %neg[] : memref<i1>\n")
                w.WriteAscii("      }\n")
                w.WriteAscii("      %isDot = arith.cmpi eq, %b, %dot : i8\n")
                w.WriteAscii("      scf.if %isDot {\n")
                w.WriteAscii("        memref.store %cT, %inFrac[] : memref<i1>\n")
                w.WriteAscii("      }\n")
                w.WriteAscii("      %ge0 = arith.cmpi uge, %b, %asc0 : i8\n")
                w.WriteAscii("      %le9 = arith.cmpi ule, %b, %asc9 : i8\n")
                w.WriteAscii("      %isDig = arith.andi %ge0, %le9 : i1\n")
                w.WriteAscii("      scf.if %isDig {\n")
                w.WriteAscii("        %d8 = arith.subi %b, %asc0 : i8\n")
                w.WriteAscii("        %d64 = arith.extui %d8 : i8 to i64\n")
                w.WriteAscii("        %df = arith.sitofp %d64 : i64 to f64\n")
                w.WriteAscii("        %fr = memref.load %inFrac[] : memref<i1>\n")
                w.WriteAscii("        scf.if %fr {\n")
                w.WriteAscii("          %sc = memref.load %scale[] : memref<f64>\n")
                w.WriteAscii("          %nsc = arith.mulf %sc, %tenf : f64\n")
                w.WriteAscii("          memref.store %nsc, %scale[] : memref<f64>\n")
                w.WriteAscii("          %addv = arith.divf %df, %nsc : f64\n")
                w.WriteAscii("          %cur = memref.load %acc[] : memref<f64>\n")
                w.WriteAscii("          %nx = arith.addf %cur, %addv : f64\n")
                w.WriteAscii("          memref.store %nx, %acc[] : memref<f64>\n")
                w.WriteAscii("        } else {\n")
                w.WriteAscii("          %cur = memref.load %acc[] : memref<f64>\n")
                w.WriteAscii("          %m = arith.mulf %cur, %tenf : f64\n")
                w.WriteAscii("          %nx = arith.addf %m, %df : f64\n")
                w.WriteAscii("          memref.store %nx, %acc[] : memref<f64>\n")
                w.WriteAscii("        }\n")
                w.WriteAscii("      }\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    %v = memref.load %acc[] : memref<f64>\n")
                w.WriteAscii("    %isN = memref.load %neg[] : memref<i1>\n")
                w.WriteAscii("    %nv = arith.negf %v : f64\n")
                w.WriteAscii("    %out = arith.select %isN, %nv, %v : f64\n")
                w.WriteAscii("    func.return %out : f64\n")
                w.WriteAscii("  }\n")

            if usesTimeRuntime then
                w.WriteAscii("  func.func private @__phg_time_now_ms() -> i64\n")
                w.WriteAscii("  func.func private @__phg_time_utc_offset_sec() -> i64\n")
                w.WriteAscii("  func.func private @__phg_sys_nanosleep(i64) -> i32\n")

            if usesAsyncRuntime || asyncIds.Count > 0 then
                usesRefBoxing <- true
                usesRef64Boxing <- true
                nextSsa <- 0
                let fArg = this.FreshSsa()
                w.WriteAscii("  func.func private @__async_run("); w.WriteSsa(fArg); w.WriteAscii(": memref<?xi8>) -> i64 {\n")
                let tagIdx = this.LoadBytesPortable(2, fArg, 0, MlirValKind.Index)
                let resS = this.FreshSsa()
                w.WriteAscii("    "); w.WriteSsa(resS); w.WriteAscii(" = scf.index_switch "); w.WriteSsa(tagIdx); w.WriteAscii(" -> i64\n")
                // case 19999: Async.Return v
                w.WriteAscii("    case 19999 {\n")
                let vRet = this.LoadBytesPortable(3, fArg, 8, MlirValKind.I64)
                w.WriteAscii("      scf.yield "); w.WriteSsa(vRet); w.WriteAscii(" : i64\n")
                w.WriteAscii("    }\n")
                // case 20000: Async.Parallel tasks (deterministic portable scf.for dispatch per scheduler-contract.md §1, §7)
                w.WriteAscii("    case 20000 {\n")
                let tasksArr = this.LoadBytesPortable(3, fArg, 8, MlirValKind.MemRefI64)
                let c0p = this.EmitZeroValue(3, MlirValKind.Index)
                let c1p = this.FreshSsa()
                w.WriteAscii("      "); w.WriteSsa(c1p); w.WriteAscii(" = arith.constant 1 : index\n")
                let lenP = this.FreshSsa()
                w.WriteAscii("      "); w.WriteSsa(lenP); w.WriteAscii(" = memref.dim "); w.WriteSsa(tasksArr); w.WriteAscii(", "); w.WriteSsa(c0p); w.WriteAscii(" : memref<?xi64>\n")
                let outP = this.FreshSsa()
                w.WriteAscii("      "); w.WriteSsa(outP); w.WriteAscii(" = memref.alloc("); w.WriteSsa(lenP); w.WriteAscii(") : memref<?xi64>\n")
                let ivP = this.FreshSsa()
                w.WriteAscii("      scf.for "); w.WriteSsa(ivP); w.WriteAscii(" = "); w.WriteSsa(c0p); w.WriteAscii(" to "); w.WriteSsa(lenP); w.WriteAscii(" step "); w.WriteSsa(c1p); w.WriteAscii(" {\n")
                let tH = this.FreshSsa()
                w.WriteAscii("        "); w.WriteSsa(tH); w.WriteAscii(" = memref.load "); w.WriteSsa(tasksArr); w.WriteByte('['B); w.WriteSsa(ivP); w.WriteAscii("] : memref<?xi64>\n")
                let tRef = this.FreshSsa()
                w.WriteAscii("        "); w.WriteSsa(tRef); w.WriteAscii(" = func.call @__phg_unbox_ref("); w.WriteSsa(tH); w.WriteAscii(") : (i64) -> memref<?xi8>\n")
                let rEl = this.FreshSsa()
                w.WriteAscii("        "); w.WriteSsa(rEl); w.WriteAscii(" = func.call @__async_run("); w.WriteSsa(tRef); w.WriteAscii(") : (memref<?xi8>) -> i64\n")
                w.WriteAscii("        memref.store "); w.WriteSsa(rEl); w.WriteAscii(", "); w.WriteSsa(outP); w.WriteByte('['B); w.WriteSsa(ivP); w.WriteAscii("] : memref<?xi64>\n")
                w.WriteAscii("      }\n")
                let outH = this.FreshSsa()
                w.WriteAscii("      "); w.WriteSsa(outH); w.WriteAscii(" = func.call @__phg_box_ref64("); w.WriteSsa(outP); w.WriteAscii(") : (memref<?xi64>) -> i64\n")
                w.WriteAscii("      scf.yield "); w.WriteSsa(outH); w.WriteAscii(" : i64\n")
                w.WriteAscii("    }\n")
                for ai = 0 to asyncIds.Count - 1 do
                    let asyncG = asyncIds.[ai]
                    w.WriteAscii("    case "); w.WriteInt(20001 + ai); w.WriteAscii(" {\n")
                    let rA = this.FreshSsa()
                    w.WriteAscii("      "); w.WriteSsa(rA); w.WriteAscii(" = func.call @__async_body_"); w.WriteInt(asyncG)
                    w.WriteByte('('B); w.WriteSsa(fArg); w.WriteAscii(") : (memref<?xi8>) -> i64\n")
                    w.WriteAscii("      scf.yield "); w.WriteSsa(rA); w.WriteAscii(" : i64\n")
                    w.WriteAscii("    }\n")
                w.WriteAscii("    default {\n")
                let zA = this.EmitZeroValue(3, MlirValKind.I64)
                w.WriteAscii("      scf.yield "); w.WriteSsa(zA); w.WriteAscii(" : i64\n")
                w.WriteAscii("    }\n")
                w.WriteAscii("    func.return "); w.WriteSsa(resS); w.WriteAscii(" : i64\n")
                w.WriteAscii("  }\n")

            // Emit portable handle table (`@__phg_box_ref`/`@__phg_unbox_ref`) on demand when any nested `MemRefI8` is stored!
            if usesArgv then
                w.WriteAscii("  func.func private @__phg_c_argv_at(index, i64) -> memref<?xi8>\n")
            if usesFreeRaw then
                w.WriteAscii("  func.func private @__phg_free_raw(index)\n")
            if usesCstrZeroCopy then
                w.WriteAscii("  func.func private @__phg_cstr_try_zero_copy(memref<?xi8>) -> index\n")
            if usesViewFromRaw && externDeclSeen.Add("__phg_view_from_raw") then
                w.WriteAscii("  func.func private @__phg_view_from_raw(index, i64) -> memref<?xi8>\n")

            // Emit shared O(S + C) outlined closure dispatch helpers BEFORE `usesRefBoxing` so any
            // boxing triggered inside `@__phg_inv_*` also emits `@__phg_handles`!
            let mutable outlinedEmittedCount = 0
            let emitPendingOutlinedInvokes () =
                if outlinedEmittedCount < outlinedInvokeOrder.Count then
                    emittingOutlinedInvoke <- true
                    while outlinedEmittedCount < outlinedInvokeOrder.Count do
                        let sigKey = outlinedInvokeOrder.[outlinedEmittedCount]
                        outlinedEmittedCount <- outlinedEmittedCount + 1
                        let struct (argKinds, resK, allowIntr) = outlinedInvokeSigs.[sigKey]
                        let argCnt = argKinds.Length
                        nextSsa <- 0
                        let envParam = this.FreshSsa()
                        let pSsas = Array.zeroCreate<int> argCnt
                        for j = 0 to argCnt - 1 do pSsas.[j] <- this.FreshSsa()
                        w.WriteAscii("  func.func private @__phg_inv_"); w.WriteAscii(sigKey); w.WriteByte('('B)
                        w.WriteSsa(envParam); w.WriteAscii(": memref<?xi8>")
                        for j = 0 to argCnt - 1 do
                            w.WriteAscii(", "); w.WriteSsa(pSsas.[j]); w.WriteAscii(": "); writeValKind w argKinds.[j]
                        w.WriteAscii(") -> "); writeValKind w resK; w.WriteAscii(" {\n")
                        let cb = argTop
                        ws.EnsureArgScratch(cb + argCnt + 1); argTop <- cb + argCnt
                        for j = 0 to argCnt - 1 do
                            ws.ArgSsaScratch.[cb + j] <- pSsas.[j]
                            ws.ArgKindScratch.[cb + j] <- argKinds.[j]
                        let struct (outS, _) = this.EmitInvokeClosureImpl(2, envParam, cb, argCnt, resK, allowIntr)
                        argTop <- cb
                        w.WriteAscii("    func.return "); w.WriteSsa(outS); w.WriteAscii(" : "); writeValKind w resK; w.WriteByte('\n'B)
                        w.WriteAscii("  }\n")
                    emittingOutlinedInvoke <- false
            emitPendingOutlinedInvokes ()

            if usesSignals && (usesSignalClosures || usesSignalsExtended) then
                usesRefBoxing <- true
            if usesRefBoxing then
                w.WriteAscii("  memref.global \"private\" @__phg_handles : memref<262144xmemref<?xi8>> = uninitialized\n")
                w.WriteAscii("  memref.global \"private\" @__phg_htop : memref<1xi64> = dense<1>\n")
                w.WriteAscii("  func.func private @__phg_box_ref(%v: memref<?xi8>) -> i64 {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c1 = arith.constant 1 : i64\n")
                w.WriteAscii("    %topRef = memref.get_global @__phg_htop : memref<1xi64>\n")
                w.WriteAscii("    %id = memref.load %topRef[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %next = arith.addi %id, %c1 : i64\n")
                w.WriteAscii("    memref.store %next, %topRef[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %idx = arith.index_cast %id : i64 to index\n")
                w.WriteAscii("    %tbl = memref.get_global @__phg_handles : memref<262144xmemref<?xi8>>\n")
                w.WriteAscii("    memref.store %v, %tbl[%idx] : memref<262144xmemref<?xi8>>\n")
                w.WriteAscii("    func.return %id : i64\n")
                w.WriteAscii("  }\n")
                w.WriteAscii("  func.func private @__phg_unbox_ref(%id: i64) -> memref<?xi8> {\n")
                w.WriteAscii("    %idx = arith.index_cast %id : i64 to index\n")
                w.WriteAscii("    %tbl = memref.get_global @__phg_handles : memref<262144xmemref<?xi8>>\n")
                w.WriteAscii("    %v = memref.load %tbl[%idx] : memref<262144xmemref<?xi8>>\n")
                w.WriteAscii("    func.return %v : memref<?xi8>\n")
                w.WriteAscii("  }\n")

            if usesRef16Boxing then
                w.WriteAscii("  memref.global \"private\" @__phg_handles16 : memref<65536xmemref<?xi16>> = uninitialized\n")
                w.WriteAscii("  memref.global \"private\" @__phg_htop16 : memref<1xi64> = dense<1>\n")
                w.WriteAscii("  func.func private @__phg_box_ref16(%v: memref<?xi16>) -> i64 {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c1 = arith.constant 1 : i64\n")
                w.WriteAscii("    %topRef = memref.get_global @__phg_htop16 : memref<1xi64>\n")
                w.WriteAscii("    %id = memref.load %topRef[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %next = arith.addi %id, %c1 : i64\n")
                w.WriteAscii("    memref.store %next, %topRef[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %idx = arith.index_cast %id : i64 to index\n")
                w.WriteAscii("    %tbl = memref.get_global @__phg_handles16 : memref<65536xmemref<?xi16>>\n")
                w.WriteAscii("    memref.store %v, %tbl[%idx] : memref<65536xmemref<?xi16>>\n")
                w.WriteAscii("    func.return %id : i64\n")
                w.WriteAscii("  }\n")
                w.WriteAscii("  func.func private @__phg_unbox_ref16(%id: i64) -> memref<?xi16> {\n")
                w.WriteAscii("    %idx = arith.index_cast %id : i64 to index\n")
                w.WriteAscii("    %tbl = memref.get_global @__phg_handles16 : memref<65536xmemref<?xi16>>\n")
                w.WriteAscii("    %v = memref.load %tbl[%idx] : memref<65536xmemref<?xi16>>\n")
                w.WriteAscii("    func.return %v : memref<?xi16>\n")
                w.WriteAscii("  }\n")

            if usesRef32Boxing then
                w.WriteAscii("  memref.global \"private\" @__phg_handles32 : memref<65536xmemref<?xi32>> = uninitialized\n")
                w.WriteAscii("  memref.global \"private\" @__phg_htop32 : memref<1xi64> = dense<1>\n")
                w.WriteAscii("  func.func private @__phg_box_ref32(%v: memref<?xi32>) -> i64 {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c1 = arith.constant 1 : i64\n")
                w.WriteAscii("    %topRef = memref.get_global @__phg_htop32 : memref<1xi64>\n")
                w.WriteAscii("    %id = memref.load %topRef[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %next = arith.addi %id, %c1 : i64\n")
                w.WriteAscii("    memref.store %next, %topRef[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %idx = arith.index_cast %id : i64 to index\n")
                w.WriteAscii("    %tbl = memref.get_global @__phg_handles32 : memref<65536xmemref<?xi32>>\n")
                w.WriteAscii("    memref.store %v, %tbl[%idx] : memref<65536xmemref<?xi32>>\n")
                w.WriteAscii("    func.return %id : i64\n")
                w.WriteAscii("  }\n")
                w.WriteAscii("  func.func private @__phg_unbox_ref32(%id: i64) -> memref<?xi32> {\n")
                w.WriteAscii("    %idx = arith.index_cast %id : i64 to index\n")
                w.WriteAscii("    %tbl = memref.get_global @__phg_handles32 : memref<65536xmemref<?xi32>>\n")
                w.WriteAscii("    %v = memref.load %tbl[%idx] : memref<65536xmemref<?xi32>>\n")
                w.WriteAscii("    func.return %v : memref<?xi32>\n")
                w.WriteAscii("  }\n")

            if usesRef64Boxing then
                w.WriteAscii("  memref.global \"private\" @__phg_handles64 : memref<65536xmemref<?xi64>> = uninitialized\n")
                w.WriteAscii("  memref.global \"private\" @__phg_htop64 : memref<1xi64> = dense<1>\n")
                w.WriteAscii("  func.func private @__phg_box_ref64(%v: memref<?xi64>) -> i64 {\n")
                w.WriteAscii("    %c0 = arith.constant 0 : index\n")
                w.WriteAscii("    %c1 = arith.constant 1 : i64\n")
                w.WriteAscii("    %topRef = memref.get_global @__phg_htop64 : memref<1xi64>\n")
                w.WriteAscii("    %id = memref.load %topRef[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %next = arith.addi %id, %c1 : i64\n")
                w.WriteAscii("    memref.store %next, %topRef[%c0] : memref<1xi64>\n")
                w.WriteAscii("    %idx = arith.index_cast %id : i64 to index\n")
                w.WriteAscii("    %tbl = memref.get_global @__phg_handles64 : memref<65536xmemref<?xi64>>\n")
                w.WriteAscii("    memref.store %v, %tbl[%idx] : memref<65536xmemref<?xi64>>\n")
                w.WriteAscii("    func.return %id : i64\n")
                w.WriteAscii("  }\n")
                w.WriteAscii("  func.func private @__phg_unbox_ref64(%id: i64) -> memref<?xi64> {\n")
                w.WriteAscii("    %idx = arith.index_cast %id : i64 to index\n")
                w.WriteAscii("    %tbl = memref.get_global @__phg_handles64 : memref<65536xmemref<?xi64>>\n")
                w.WriteAscii("    %v = memref.load %tbl[%idx] : memref<65536xmemref<?xi64>>\n")
                w.WriteAscii("    func.return %v : memref<?xi64>\n")
                w.WriteAscii("  }\n")

            if usesAtomicFence then
                w.WriteAscii("  memref.global \"private\" @__phg_atomic_fence : memref<1xi64> = dense<0>\n")

            // Portable FIPS 180-4 SHA-1 (`Cryptography.sha1`: memref<?xi8> -> 20-byte memref<?xi8>, 0 llvm.* ops!)
            if usesSha1 then
                w.WriteAscii("""  func.func private @__crypto_sha1(%in: memref<?xi8>) -> memref<?xi8> {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c4 = arith.constant 4 : index
    %c8 = arith.constant 8 : index
    %c9 = arith.constant 9 : index
    %c16 = arith.constant 16 : index
    %c20 = arith.constant 20 : index
    %c40 = arith.constant 40 : index
    %c60 = arith.constant 60 : index
    %c63 = arith.constant 63 : index
    %c64 = arith.constant 64 : index
    %c80 = arith.constant 80 : index
    %z8 = arith.constant 0 : i8
    %pad80 = arith.constant -128 : i8
    %s1 = arith.constant 1 : i32
    %s2 = arith.constant 2 : i32
    %s5 = arith.constant 5 : i32
    %s8 = arith.constant 8 : i32
    %s16 = arith.constant 16 : i32
    %s24 = arith.constant 24 : i32
    %s27 = arith.constant 27 : i32
    %s30 = arith.constant 30 : i32
    %s31 = arith.constant 31 : i32
    %all1 = arith.constant -1 : i32
    %len = memref.dim %in, %c0 : memref<?xi8>
    %l9 = arith.addi %len, %c9 : index
    %l72 = arith.addi %l9, %c63 : index
    %nBlk = arith.divui %l72, %c64 : index
    %pLen = arith.muli %nBlk, %c64 : index
    %buf = memref.alloc(%pLen) : memref<?xi8>
    scf.for %zi = %c0 to %pLen step %c1 {
      memref.store %z8, %buf[%zi] : memref<?xi8>
    }
    scf.for %ci = %c0 to %len step %c1 {
      %b = memref.load %in[%ci] : memref<?xi8>
      memref.store %b, %buf[%ci] : memref<?xi8>
    }
    memref.store %pad80, %buf[%len] : memref<?xi8>
    %len64 = arith.index_cast %len : index to i64
    %c8_64 = arith.constant 8 : i64
    %bitLen = arith.muli %len64, %c8_64 : i64
    %c56_64 = arith.constant 56 : i64
    scf.for %bi = %c0 to %c8 step %c1 {
      %bi64 = arith.index_cast %bi : index to i64
      %sh0 = arith.muli %bi64, %c8_64 : i64
      %sh = arith.subi %c56_64, %sh0 : i64
      %v64 = arith.shrui %bitLen, %sh : i64
      %v8 = arith.trunci %v64 : i64 to i8
      %pos0 = arith.subi %pLen, %c8 : index
      %pos = arith.addi %pos0, %bi : index
      memref.store %v8, %buf[%pos] : memref<?xi8>
    }
    %h = memref.alloca() : memref<5xi32>
    %h0i = arith.constant 1732584193 : i32
    %h1i = arith.constant -271733879 : i32
    %h2i = arith.constant -1732584194 : i32
    %h3i = arith.constant 271733878 : i32
    %h4i = arith.constant -1009589776 : i32
    memref.store %h0i, %h[%c0] : memref<5xi32>
    memref.store %h1i, %h[%c1] : memref<5xi32>
    memref.store %h2i, %h[%c2] : memref<5xi32>
    memref.store %h3i, %h[%c3] : memref<5xi32>
    memref.store %h4i, %h[%c4] : memref<5xi32>
    %wArr = memref.alloca() : memref<80xi32>
    %k0 = arith.constant 1518500249 : i32
    %k1 = arith.constant 1859775393 : i32
    %k2 = arith.constant -1894007588 : i32
    %k3 = arith.constant -899497514 : i32
    %c14 = arith.constant 14 : index
    scf.for %blk = %c0 to %pLen step %c64 {
      scf.for %wi = %c0 to %c16 step %c1 {
        %off0 = arith.muli %wi, %c4 : index
        %o0 = arith.addi %blk, %off0 : index
        %o1 = arith.addi %o0, %c1 : index
        %o2 = arith.addi %o0, %c2 : index
        %o3 = arith.addi %o0, %c3 : index
        %b0 = memref.load %buf[%o0] : memref<?xi8>
        %b1 = memref.load %buf[%o1] : memref<?xi8>
        %b2 = memref.load %buf[%o2] : memref<?xi8>
        %b3 = memref.load %buf[%o3] : memref<?xi8>
        %u0 = arith.extui %b0 : i8 to i32
        %u1 = arith.extui %b1 : i8 to i32
        %u2 = arith.extui %b2 : i8 to i32
        %u3 = arith.extui %b3 : i8 to i32
        %p0 = arith.shli %u0, %s24 : i32
        %p1 = arith.shli %u1, %s16 : i32
        %p2 = arith.shli %u2, %s8 : i32
        %m01 = arith.ori %p0, %p1 : i32
        %m23 = arith.ori %p2, %u3 : i32
        %word = arith.ori %m01, %m23 : i32
        memref.store %word, %wArr[%wi] : memref<80xi32>
      }
      scf.for %wi = %c16 to %c80 step %c1 {
        %i3 = arith.subi %wi, %c3 : index
        %i8 = arith.subi %wi, %c8 : index
        %i14 = arith.subi %wi, %c14 : index
        %i16 = arith.subi %wi, %c16 : index
        %w3 = memref.load %wArr[%i3] : memref<80xi32>
        %w8 = memref.load %wArr[%i8] : memref<80xi32>
        %w14 = memref.load %wArr[%i14] : memref<80xi32>
        %w16 = memref.load %wArr[%i16] : memref<80xi32>
        %x0 = arith.xori %w3, %w8 : i32
        %x1 = arith.xori %w14, %w16 : i32
        %xt = arith.xori %x0, %x1 : i32
        %rl = arith.shli %xt, %s1 : i32
        %rr = arith.shrui %xt, %s31 : i32
        %rot = arith.ori %rl, %rr : i32
        memref.store %rot, %wArr[%wi] : memref<80xi32>
      }
      %a0 = memref.load %h[%c0] : memref<5xi32>
      %b0v = memref.load %h[%c1] : memref<5xi32>
      %c0v = memref.load %h[%c2] : memref<5xi32>
      %d0v = memref.load %h[%c3] : memref<5xi32>
      %e0v = memref.load %h[%c4] : memref<5xi32>
      %fa, %fb, %fc, %fd, %fe = scf.for %ri = %c0 to %c80 step %c1 iter_args(%a = %a0, %b = %b0v, %c = %c0v, %d = %d0v, %e = %e0v) -> (i32, i32, i32, i32, i32) {
        %lt20 = arith.cmpi ult, %ri, %c20 : index
        %fv, %kv = scf.if %lt20 -> (i32, i32) {
          %bc = arith.andi %b, %c : i32
          %nb = arith.xori %b, %all1 : i32
          %nbd = arith.andi %nb, %d : i32
          %f1 = arith.ori %bc, %nbd : i32
          scf.yield %f1, %k0 : i32, i32
        } else {
          %lt40 = arith.cmpi ult, %ri, %c40 : index
          %f2, %k2r = scf.if %lt40 -> (i32, i32) {
            %bx = arith.xori %b, %c : i32
            %bxd = arith.xori %bx, %d : i32
            scf.yield %bxd, %k1 : i32, i32
          } else {
            %lt60 = arith.cmpi ult, %ri, %c60 : index
            %f3, %k3r = scf.if %lt60 -> (i32, i32) {
              %bc2 = arith.andi %b, %c : i32
              %bd2 = arith.andi %b, %d : i32
              %cd2 = arith.andi %c, %d : i32
              %m1 = arith.ori %bc2, %bd2 : i32
              %m2 = arith.ori %m1, %cd2 : i32
              scf.yield %m2, %k2 : i32, i32
            } else {
              %bx2 = arith.xori %b, %c : i32
              %bxd2 = arith.xori %bx2, %d : i32
              scf.yield %bxd2, %k3 : i32, i32
            }
            scf.yield %f3, %k3r : i32, i32
          }
          scf.yield %f2, %k2r : i32, i32
        }
        %al = arith.shli %a, %s5 : i32
        %ar = arith.shrui %a, %s27 : i32
        %arot = arith.ori %al, %ar : i32
        %wv = memref.load %wArr[%ri] : memref<80xi32>
        %t0 = arith.addi %arot, %fv : i32
        %t1 = arith.addi %t0, %e : i32
        %t2 = arith.addi %t1, %kv : i32
        %temp = arith.addi %t2, %wv : i32
        %bl = arith.shli %b, %s30 : i32
        %br = arith.shrui %b, %s2 : i32
        %brot = arith.ori %bl, %br : i32
        scf.yield %temp, %a, %brot, %c, %d : i32, i32, i32, i32, i32
      }
      %nh0 = arith.addi %a0, %fa : i32
      %nh1 = arith.addi %b0v, %fb : i32
      %nh2 = arith.addi %c0v, %fc : i32
      %nh3 = arith.addi %d0v, %fd : i32
      %nh4 = arith.addi %e0v, %fe : i32
      memref.store %nh0, %h[%c0] : memref<5xi32>
      memref.store %nh1, %h[%c1] : memref<5xi32>
      memref.store %nh2, %h[%c2] : memref<5xi32>
      memref.store %nh3, %h[%c3] : memref<5xi32>
      memref.store %nh4, %h[%c4] : memref<5xi32>
    }
    memref.dealloc %buf : memref<?xi8>
    %out = memref.alloc(%c20) : memref<?xi8>
    %c5 = arith.constant 5 : index
    scf.for %hi = %c0 to %c5 step %c1 {
      %hv = memref.load %h[%hi] : memref<5xi32>
      %base = arith.muli %hi, %c4 : index
      %p0 = arith.addi %base, %c0 : index
      %p1 = arith.addi %base, %c1 : index
      %p2 = arith.addi %base, %c2 : index
      %p3 = arith.addi %base, %c3 : index
      %v0 = arith.shrui %hv, %s24 : i32
      %v1 = arith.shrui %hv, %s16 : i32
      %v2 = arith.shrui %hv, %s8 : i32
      %o0 = arith.trunci %v0 : i32 to i8
      %o1 = arith.trunci %v1 : i32 to i8
      %o2 = arith.trunci %v2 : i32 to i8
      %o3 = arith.trunci %hv : i32 to i8
      memref.store %o0, %out[%p0] : memref<?xi8>
      memref.store %o1, %out[%p1] : memref<?xi8>
      memref.store %o2, %out[%p2] : memref<?xi8>
      memref.store %o3, %out[%p3] : memref<?xi8>
    }
    func.return %out : memref<?xi8>
  }
                """)

            // Portable RFC 4648 Base64 encode & decode (`Cryptography.base64Encode`/`base64Decode`, 0 llvm.* ops!)
            if usesBase64 then
                w.WriteAscii("""  memref.global "private" constant @__b64_alpha : memref<64xi8> = dense<[65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 43, 47]>
  func.func private @__crypto_b64_encode(%in: memref<?xi8>) -> memref<?xi8> {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c4 = arith.constant 4 : index
    %z32 = arith.constant 0 : i32
    %s6 = arith.constant 6 : i32
    %s8 = arith.constant 8 : i32
    %s12 = arith.constant 12 : i32
    %s16 = arith.constant 16 : i32
    %s18 = arith.constant 18 : i32
    %m63 = arith.constant 63 : i32
    %eq8 = arith.constant 61 : i8
    %len = memref.dim %in, %c0 : memref<?xi8>
    %l2 = arith.addi %len, %c2 : index
    %groups = arith.divui %l2, %c3 : index
    %outLen = arith.muli %groups, %c4 : index
    %out = memref.alloc(%outLen) : memref<?xi8>
    %alpha = memref.get_global @__b64_alpha : memref<64xi8>
    scf.for %g = %c0 to %groups step %c1 {
      %i = arith.muli %g, %c3 : index
      %o = arith.muli %g, %c4 : index
      %i1 = arith.addi %i, %c1 : index
      %i2 = arith.addi %i, %c2 : index
      %b0r = memref.load %in[%i] : memref<?xi8>
      %b0 = arith.extui %b0r : i8 to i32
      %has1 = arith.cmpi ult, %i1, %len : index
      %b1 = scf.if %has1 -> (i32) {
        %r1 = memref.load %in[%i1] : memref<?xi8>
        %u1 = arith.extui %r1 : i8 to i32
        scf.yield %u1 : i32
      } else {
        scf.yield %z32 : i32
      }
      %has2 = arith.cmpi ult, %i2, %len : index
      %b2 = scf.if %has2 -> (i32) {
        %r2 = memref.load %in[%i2] : memref<?xi8>
        %u2 = arith.extui %r2 : i8 to i32
        scf.yield %u2 : i32
      } else {
        scf.yield %z32 : i32
      }
      %t0 = arith.shli %b0, %s16 : i32
      %t1 = arith.shli %b1, %s8 : i32
      %t01 = arith.ori %t0, %t1 : i32
      %tr = arith.ori %t01, %b2 : i32
      %e0s = arith.shrui %tr, %s18 : i32
      %e0m = arith.andi %e0s, %m63 : i32
      %e0i = arith.index_cast %e0m : i32 to index
      %c0ch = memref.load %alpha[%e0i] : memref<64xi8>
      %e1s = arith.shrui %tr, %s12 : i32
      %e1m = arith.andi %e1s, %m63 : i32
      %e1i = arith.index_cast %e1m : i32 to index
      %c1ch = memref.load %alpha[%e1i] : memref<64xi8>
      %c2ch = scf.if %has1 -> (i8) {
        %e2s = arith.shrui %tr, %s6 : i32
        %e2m = arith.andi %e2s, %m63 : i32
        %e2i = arith.index_cast %e2m : i32 to index
        %ch = memref.load %alpha[%e2i] : memref<64xi8>
        scf.yield %ch : i8
      } else {
        scf.yield %eq8 : i8
      }
      %c3ch = scf.if %has2 -> (i8) {
        %e3m = arith.andi %tr, %m63 : i32
        %e3i = arith.index_cast %e3m : i32 to index
        %ch = memref.load %alpha[%e3i] : memref<64xi8>
        scf.yield %ch : i8
      } else {
        scf.yield %eq8 : i8
      }
      %o1 = arith.addi %o, %c1 : index
      %o2 = arith.addi %o, %c2 : index
      %o3 = arith.addi %o, %c3 : index
      memref.store %c0ch, %out[%o] : memref<?xi8>
      memref.store %c1ch, %out[%o1] : memref<?xi8>
      memref.store %c2ch, %out[%o2] : memref<?xi8>
      memref.store %c3ch, %out[%o3] : memref<?xi8>
    }
    func.return %out : memref<?xi8>
  }
  func.func private @__b64_val(%ch: i8) -> i32 {
    %u = arith.extui %ch : i8 to i32
    %cA = arith.constant 65 : i32
    %cZ = arith.constant 90 : i32
    %ca = arith.constant 97 : i32
    %cz = arith.constant 122 : i32
    %c0 = arith.constant 48 : i32
    %c9 = arith.constant 57 : i32
    %cPl = arith.constant 43 : i32
    %cSl = arith.constant 47 : i32
    %c71 = arith.constant 71 : i32
    %c4 = arith.constant 4 : i32
    %c62 = arith.constant 62 : i32
    %c63 = arith.constant 63 : i32
    %z32 = arith.constant 0 : i32
    %geA = arith.cmpi sge, %u, %cA : i32
    %leZ = arith.cmpi sle, %u, %cZ : i32
    %isUp = arith.andi %geA, %leZ : i1
    %r0 = scf.if %isUp -> (i32) {
      %v = arith.subi %u, %cA : i32
      scf.yield %v : i32
    } else {
      %gea = arith.cmpi sge, %u, %ca : i32
      %lez = arith.cmpi sle, %u, %cz : i32
      %isLo = arith.andi %gea, %lez : i1
      %r1 = scf.if %isLo -> (i32) {
        %v = arith.subi %u, %c71 : i32
        scf.yield %v : i32
      } else {
        %ge0 = arith.cmpi sge, %u, %c0 : i32
        %le9 = arith.cmpi sle, %u, %c9 : i32
        %isDg = arith.andi %ge0, %le9 : i1
        %r2 = scf.if %isDg -> (i32) {
          %v = arith.addi %u, %c4 : i32
          scf.yield %v : i32
        } else {
          %isPl = arith.cmpi eq, %u, %cPl : i32
          %r3 = scf.if %isPl -> (i32) {
            scf.yield %c62 : i32
          } else {
            %isSl = arith.cmpi eq, %u, %cSl : i32
            %r4 = arith.select %isSl, %c63, %z32 : i32
            scf.yield %r4 : i32
          }
          scf.yield %r3 : i32
        }
        scf.yield %r2 : i32
      }
      scf.yield %r1 : i32
    }
    func.return %r0 : i32
  }
  func.func private @__crypto_b64_decode(%in: memref<?xi8>) -> memref<?xi8> {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c4 = arith.constant 4 : index
    %eq8 = arith.constant 61 : i8
    %s6 = arith.constant 6 : i32
    %s8 = arith.constant 8 : i32
    %s12 = arith.constant 12 : i32
    %s16 = arith.constant 16 : i32
    %s18 = arith.constant 18 : i32
    %len = memref.dim %in, %c0 : memref<?xi8>
    %groups = arith.divui %len, %c4 : index
    %rawOut = arith.muli %groups, %c3 : index
    %hasAny = arith.cmpi ugt, %len, %c0 : index
    %outLen = scf.if %hasAny -> (index) {
      %p1 = arith.subi %len, %c1 : index
      %ch1 = memref.load %in[%p1] : memref<?xi8>
      %isEq1 = arith.cmpi eq, %ch1, %eq8 : i8
      %d1 = arith.select %isEq1, %c1, %c0 : index
      %has2 = arith.cmpi uge, %len, %c2 : index
      %d2 = scf.if %has2 -> (index) {
        %p2 = arith.subi %len, %c2 : index
        %ch2 = memref.load %in[%p2] : memref<?xi8>
        %isEq2 = arith.cmpi eq, %ch2, %eq8 : i8
        %v2 = arith.select %isEq2, %c1, %c0 : index
        scf.yield %v2 : index
      } else {
        scf.yield %c0 : index
      }
      %pad = arith.addi %d1, %d2 : index
      %ol = arith.subi %rawOut, %pad : index
      scf.yield %ol : index
    } else {
      scf.yield %c0 : index
    }
    %out = memref.alloc(%outLen) : memref<?xi8>
    scf.for %g = %c0 to %groups step %c1 {
      %i = arith.muli %g, %c4 : index
      %o = arith.muli %g, %c3 : index
      %i1 = arith.addi %i, %c1 : index
      %i2 = arith.addi %i, %c2 : index
      %i3 = arith.addi %i, %c3 : index
      %ch0 = memref.load %in[%i] : memref<?xi8>
      %ch1 = memref.load %in[%i1] : memref<?xi8>
      %ch2 = memref.load %in[%i2] : memref<?xi8>
      %ch3 = memref.load %in[%i3] : memref<?xi8>
      %v0 = func.call @__b64_val(%ch0) : (i8) -> i32
      %v1 = func.call @__b64_val(%ch1) : (i8) -> i32
      %v2 = func.call @__b64_val(%ch2) : (i8) -> i32
      %v3 = func.call @__b64_val(%ch3) : (i8) -> i32
      %t0 = arith.shli %v0, %s18 : i32
      %t1 = arith.shli %v1, %s12 : i32
      %t2 = arith.shli %v2, %s6 : i32
      %a0 = arith.ori %t0, %t1 : i32
      %a1 = arith.ori %t2, %v3 : i32
      %tr = arith.ori %a0, %a1 : i32
      %b0i = arith.shrui %tr, %s16 : i32
      %b0 = arith.trunci %b0i : i32 to i8
      %b1i = arith.shrui %tr, %s8 : i32
      %b1 = arith.trunci %b1i : i32 to i8
      %b2 = arith.trunci %tr : i32 to i8
      %w0 = arith.cmpi ult, %o, %outLen : index
      scf.if %w0 {
        memref.store %b0, %out[%o] : memref<?xi8>
      }
      %o1 = arith.addi %o, %c1 : index
      %w1 = arith.cmpi ult, %o1, %outLen : index
      scf.if %w1 {
        memref.store %b1, %out[%o1] : memref<?xi8>
      }
      %o2 = arith.addi %o, %c2 : index
      %w2 = arith.cmpi ult, %o2, %outLen : index
      scf.if %w2 {
        memref.store %b2, %out[%o2] : memref<?xi8>
      }
    }
    func.return %out : memref<?xi8>
  }
                """)

            // Emit Rocq-verified pure portable MLIR Ranvier reactive engine on demand!
            if usesSignals then
                // @__sig_call_fn(%fid: i64) -> i64: dispatch 1-unit-param top-level functions (10000 + fi)
                // and boxed closures/lambdas (< 0) when inline lambdas or `incremental { ... }` CEs are passed.
                nextSsa <- 0
                let fidArg = this.FreshSsa()
                w.WriteAscii("  func.func private @__sig_call_fn("); w.WriteSsa(fidArg); w.WriteAscii(": i64) -> i64 {\n")
                let emitTopFnSwitch (swIndent: int) =
                    let fidIdx = this.Coerce(swIndent, fidArg, MlirValKind.I64, MlirValKind.Index)
                    let resS = this.FreshSsa()
                    w.WriteIndent(swIndent); w.WriteSsa(resS); w.WriteAscii(" = scf.index_switch "); w.WriteSsa(fidIdx); w.WriteAscii(" -> i64\n")
                    for fi = 0 to topFuncCount - 1 do
                        let fnG = ws.TopFuncs.[fi]
                        if fnG <> entryBindingG && ws.FnParamCount.[fnG] = 1 && ws.FnParamKinds.[ws.FnParamStart.[fnG]] = MlirValKind.I32 then
                            let rk = ws.FnRetKind.[fnG]
                            w.WriteIndent(swIndent); w.WriteAscii("case "); w.WriteInt(10000 + fi); w.WriteAscii(" {\n")
                            let u0 = this.EmitZeroValue(swIndent + 1, MlirValKind.I32)
                            let cS = this.FreshSsa()
                            w.WriteIndent(swIndent + 1); w.WriteSsa(cS); w.WriteAscii(" = func.call "); this.WriteBindingSymbol(fnG)
                            w.WriteByte('('B); w.WriteSsa(u0); w.WriteAscii(") : (i32) -> "); writeValKind w rk; w.WriteByte('\n'B)
                            let c64 =
                                if rk = MlirValKind.F64 then
                                    let bc = this.FreshSsa()
                                    w.WriteIndent(swIndent + 1); w.WriteSsa(bc); w.WriteAscii(" = arith.bitcast "); w.WriteSsa(cS); w.WriteAscii(" : f64 to i64\n")
                                    bc
                                elif rk = MlirValKind.MemRefI8 then
                                    usesRefBoxing <- true
                                    let h = this.FreshSsa()
                                    w.WriteIndent(swIndent + 1); w.WriteSsa(h); w.WriteAscii(" = func.call @__phg_box_ref("); w.WriteSsa(cS); w.WriteAscii(") : (memref<?xi8>) -> i64\n")
                                    h
                                else this.Coerce(swIndent + 1, cS, rk, MlirValKind.I64)
                            w.WriteIndent(swIndent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(c64); w.WriteAscii(" : i64\n")
                            w.WriteIndent(swIndent); w.WriteAscii("}\n")
                    w.WriteIndent(swIndent); w.WriteAscii("default {\n")
                    let z0 = this.EmitZeroValue(swIndent + 1, MlirValKind.I64)
                    w.WriteIndent(swIndent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(z0); w.WriteAscii(" : i64\n")
                    w.WriteIndent(swIndent); w.WriteAscii("}\n")
                    resS
                let finalRes =
                    if usesSignalClosures then
                        let z64 = this.EmitZeroValue(2, MlirValKind.I64)
                        let isClos = this.FreshSsa()
                        w.WriteAscii("    "); w.WriteSsa(isClos); w.WriteAscii(" = arith.cmpi slt, "); w.WriteSsa(fidArg); w.WriteAscii(", "); w.WriteSsa(z64); w.WriteAscii(" : i64\n")
                        let outS = this.FreshSsa()
                        w.WriteAscii("    "); w.WriteSsa(outS); w.WriteAscii(" = scf.if "); w.WriteSsa(isClos); w.WriteAscii(" -> (i64) {\n")
                        let hPos = this.FreshSsa()
                        w.WriteAscii("      "); w.WriteSsa(hPos); w.WriteAscii(" = arith.subi "); w.WriteSsa(z64); w.WriteAscii(", "); w.WriteSsa(fidArg); w.WriteAscii(" : i64\n")
                        let envS = this.FreshSsa()
                        w.WriteAscii("      "); w.WriteSsa(envS); w.WriteAscii(" = func.call @__phg_unbox_ref("); w.WriteSsa(hPos); w.WriteAscii(") : (i64) -> memref<?xi8>\n")
                        let cb = argTop
                        ws.EnsureArgScratch(cb + 2); argTop <- cb + 1
                        ws.ArgSsaScratch.[cb] <- this.EmitZeroValue(3, MlirValKind.I32)
                        ws.ArgKindScratch.[cb] <- MlirValKind.I32
                        let struct (closRes, _) = this.EmitInvokeClosureImpl(3, envS, cb, 1, MlirValKind.I64, false)
                        argTop <- cb
                        w.WriteAscii("      scf.yield "); w.WriteSsa(closRes); w.WriteAscii(" : i64\n")
                        w.WriteAscii("    } else {\n")
                        let swRes = emitTopFnSwitch 3
                        w.WriteAscii("      scf.yield "); w.WriteSsa(swRes); w.WriteAscii(" : i64\n")
                        w.WriteAscii("    }\n")
                        outS
                    else
                        emitTopFnSwitch 2
                w.WriteAscii("    func.return "); w.WriteSsa(finalRes); w.WriteAscii(" : i64\n")
                w.WriteAscii("  }\n")
                if usesSignalsExtended then
                    // @__sig_call_fn1(%fid: i64, %arg: i64) -> i64: dispatch 1-value-param callbacks
                    // (Signal.update, Store.subscribe, Boundary recoverFn, Memo.createOn, Effect.createOn, MemoTable)
                    nextSsa <- 0
                    let fidArg1 = this.FreshSsa()
                    let valArg1 = this.FreshSsa()
                    w.WriteAscii("  func.func private @__sig_call_fn1("); w.WriteSsa(fidArg1); w.WriteAscii(": i64, "); w.WriteSsa(valArg1); w.WriteAscii(": i64) -> i64 {\n")
                    let emitTopFn1Switch (swIndent: int) =
                        let fidIdx = this.Coerce(swIndent, fidArg1, MlirValKind.I64, MlirValKind.Index)
                        let resS = this.FreshSsa()
                        w.WriteIndent(swIndent); w.WriteSsa(resS); w.WriteAscii(" = scf.index_switch "); w.WriteSsa(fidIdx); w.WriteAscii(" -> i64\n")
                        for fi = 0 to topFuncCount - 1 do
                            let fnG = ws.TopFuncs.[fi]
                            if fnG <> entryBindingG && ws.FnParamCount.[fnG] = 1 then
                                let pk = ws.FnParamKinds.[ws.FnParamStart.[fnG]]
                                let rk = ws.FnRetKind.[fnG]
                                if pk <= MlirValKind.F64 || pk = MlirValKind.MemRefI8 then
                                    w.WriteIndent(swIndent); w.WriteAscii("case "); w.WriteInt(10000 + fi); w.WriteAscii(" {\n")
                                    let pS =
                                        if pk = MlirValKind.F64 then
                                            let bc = this.FreshSsa()
                                            w.WriteIndent(swIndent + 1); w.WriteSsa(bc); w.WriteAscii(" = arith.bitcast "); w.WriteSsa(valArg1); w.WriteAscii(" : i64 to f64\n")
                                            bc
                                        elif pk = MlirValKind.MemRefI8 then
                                            usesRefBoxing <- true
                                            let u = this.FreshSsa()
                                            w.WriteIndent(swIndent + 1); w.WriteSsa(u); w.WriteAscii(" = func.call @__phg_unbox_ref("); w.WriteSsa(valArg1); w.WriteAscii(") : (i64) -> memref<?xi8>\n")
                                            u
                                        else this.Coerce(swIndent + 1, valArg1, MlirValKind.I64, pk)
                                    let cS = this.FreshSsa()
                                    w.WriteIndent(swIndent + 1); w.WriteSsa(cS); w.WriteAscii(" = func.call "); this.WriteBindingSymbol(fnG)
                                    w.WriteByte('('B); w.WriteSsa(pS); w.WriteAscii(") : ("); writeValKind w pk; w.WriteAscii(") -> "); writeValKind w rk; w.WriteByte('\n'B)
                                    let c64 =
                                        if rk = MlirValKind.F64 then
                                            let bc = this.FreshSsa()
                                            w.WriteIndent(swIndent + 1); w.WriteSsa(bc); w.WriteAscii(" = arith.bitcast "); w.WriteSsa(cS); w.WriteAscii(" : f64 to i64\n")
                                            bc
                                        elif rk = MlirValKind.MemRefI8 then
                                            usesRefBoxing <- true
                                            let h = this.FreshSsa()
                                            w.WriteIndent(swIndent + 1); w.WriteSsa(h); w.WriteAscii(" = func.call @__phg_box_ref("); w.WriteSsa(cS); w.WriteAscii(") : (memref<?xi8>) -> i64\n")
                                            h
                                        else this.Coerce(swIndent + 1, cS, rk, MlirValKind.I64)
                                    w.WriteIndent(swIndent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(c64); w.WriteAscii(" : i64\n")
                                    w.WriteIndent(swIndent); w.WriteAscii("}\n")
                        w.WriteIndent(swIndent); w.WriteAscii("default {\n")
                        let z0 = this.EmitZeroValue(swIndent + 1, MlirValKind.I64)
                        w.WriteIndent(swIndent + 1); w.WriteAscii("scf.yield "); w.WriteSsa(z0); w.WriteAscii(" : i64\n")
                        w.WriteIndent(swIndent); w.WriteAscii("}\n")
                        resS
                    let finalRes1 =
                        if usesSignalClosures then
                            let z64 = this.EmitZeroValue(2, MlirValKind.I64)
                            let isClos = this.FreshSsa()
                            w.WriteAscii("    "); w.WriteSsa(isClos); w.WriteAscii(" = arith.cmpi slt, "); w.WriteSsa(fidArg1); w.WriteAscii(", "); w.WriteSsa(z64); w.WriteAscii(" : i64\n")
                            let outS = this.FreshSsa()
                            w.WriteAscii("    "); w.WriteSsa(outS); w.WriteAscii(" = scf.if "); w.WriteSsa(isClos); w.WriteAscii(" -> (i64) {\n")
                            let hPos = this.FreshSsa()
                            w.WriteAscii("      "); w.WriteSsa(hPos); w.WriteAscii(" = arith.subi "); w.WriteSsa(z64); w.WriteAscii(", "); w.WriteSsa(fidArg1); w.WriteAscii(" : i64\n")
                            let envS = this.FreshSsa()
                            w.WriteAscii("      "); w.WriteSsa(envS); w.WriteAscii(" = func.call @__phg_unbox_ref("); w.WriteSsa(hPos); w.WriteAscii(") : (i64) -> memref<?xi8>\n")
                            let cb = argTop
                            ws.EnsureArgScratch(cb + 2); argTop <- cb + 1
                            ws.ArgSsaScratch.[cb] <- valArg1
                            ws.ArgKindScratch.[cb] <- MlirValKind.I64
                            let struct (closRes, _) = this.EmitInvokeClosureImpl(3, envS, cb, 1, MlirValKind.I64, false)
                            argTop <- cb
                            w.WriteAscii("      scf.yield "); w.WriteSsa(closRes); w.WriteAscii(" : i64\n")
                            w.WriteAscii("    } else {\n")
                            let swRes = emitTopFn1Switch 3
                            w.WriteAscii("      scf.yield "); w.WriteSsa(swRes); w.WriteAscii(" : i64\n")
                            w.WriteAscii("    }\n")
                            outS
                        else
                            emitTopFn1Switch 2
                    w.WriteAscii("    func.return "); w.WriteSsa(finalRes1); w.WriteAscii(" : i64\n")
                    w.WriteAscii("  }\n")
                emitRanvierPortableMlirEngine w usesSignalsExtended

            // Drain any additional outlined invoke helpers queued by `@__sig_call_fn*`
            emitPendingOutlinedInvokes ()

            // Emit Phase 4 freestanding MBS / NSS / Credential Authority portable MLIR on demand!
            if usesMbs || usesNss || usesCredAuth then
                emitStorageAndCredPortableMlir w usesMbs usesNss usesCredAuth

            w.WriteAscii("}\n")
            MlirEmitStats(w.Length, emittedFns, strCount + mutGlobalCount, totalSsa, entryBindingG >= 0)

/// Emit portable MLIR 22.1.8 directly from a checked & lowered `CheckResult` with optional `cvc5` SMT guard elision.
let emitPortableMlirWithSmtInto (ws: MlirEmitterWorkspace) (res: CheckResult) (platform: PlatformProfile) (smt: inref<SmtElisionResult>) : MlirEmitStats =
    let ctx =
        if Object.ReferenceEquals(ws.CachedCtx, null) then
            let c = EmitterCtx(ws)
            ws.CachedCtx <- box c
            c
        else
            ws.CachedCtx :?> EmitterCtx
    ctx.Bind(res, platform, &smt)
    ctx.EmitModule()

/// Emit portable MLIR 22.1.8 directly from a checked & lowered `CheckResult` into a pooled `MlirEmitterWorkspace`.
let emitPortableMlirInto (ws: MlirEmitterWorkspace) (res: CheckResult) (platform: PlatformProfile) : MlirEmitStats =
    let mutable empty = SmtElisionResult.Empty
    emitPortableMlirWithSmtInto ws res platform &empty

/// Convenience helper returning an exact-sized UTF-8 portable MLIR byte array and emission stats.
let emitPortableMlir (res: CheckResult) (platform: PlatformProfile) : struct (byte[] * MlirEmitStats) =
    let ws = MlirEmitterWorkspace(max 512 res.Revision.SyntaxNodeCount, max 4096 (int res.Stats.TotalSourceBytes * 4))
    let stats = emitPortableMlirInto ws res platform
    struct (ws.Writer.ToExactBytes(), stats)

/// Detailed portable witnessed MLIR handoff bundle for `Composer` (zero `Alex.MLIROp`, zero `llvm.*` ops).
type PortableMlirBundle = {
    PortableMlir: byte[]
    ObligationsSmt2: byte[] option
    ObligationAnchors: string[]
    UnsupportedDiagnostics: string[]
    ExternLibraries: string[]
    Stats: MlirEmitStats
    UsesStdout: bool
    PointerBits: int
    ModuleName: string
}

/// ALEX004 / Thin-Middle-End invariant: verify that portable witnessed MLIR contains zero `llvm.` ops or `!llvm.` types.
let verifyPortableMlirNoLlvmDialect (mlirBytes: ReadOnlySpan<byte>) : Result<unit, string> =
    if mlirBytes.IndexOf("!llvm"B) >= 0 then
        Error "ALEX004 violation: portable witnessed MLIR contains target-specific '!llvm' dialect type"
    elif mlirBytes.IndexOf("llvm."B) >= 0 then
        Error "ALEX004 violation: portable witnessed MLIR contains target-specific 'llvm.' dialect operation"
    else
        Ok ()

/// Two-sided post-flattening correspondence verifier (*"Check first, then transform"*):
/// verifies zero `llvm.*` ops AND 1-for-1 reachable obligation anchor correspondence between `rev.Obligations`,
/// `{clef.obligations = [...]}` in `portableMlir`, and `obligationsSmt2` (when solver queries exist).
let verifyObligationCorrespondence
    (rev: PhgRevision)
    (portableMlir: byte[])
    (obligationsSmt2: byte[] option)
    : Result<int, string> =
    match verifyPortableMlirNoLlvmDialect (ReadOnlySpan<byte>(portableMlir)) with
    | Error e -> Error e
    | Ok () ->
        let obs = rev.Obligations
        if obs.Count = 0 then Ok 0
        else
            let mutable reachableCount = 0
            for i = 0 to obs.Count - 1 do
                let ob = obs.Items.[i]
                if ob.SiteNodeId < 0 || (ob.SiteNodeId < rev.TotalNodeCount && Bitset.test rev.Reachable ob.SiteNodeId) then
                    reachableCount <- reachableCount + 1
            if reachableCount = 0 then Ok 0
            else
                // Single-pass O(|header| + |SMT|) correspondence check (avoids O(O * |MLIR|) quadratic scans on large projects!)
                let mlirAnchors = System.Collections.Generic.HashSet<string>(StringComparer.Ordinal)
                let mlirSpan = ReadOnlySpan<byte>(portableMlir)
                let hdrIdx = mlirSpan.IndexOf("clef.obligations = ["B)
                if hdrIdx >= 0 then
                    let startPos = hdrIdx + "clef.obligations = ["B.Length
                    let mutable p = startPos
                    while p < portableMlir.Length && portableMlir.[p] <> ']'B do
                        if portableMlir.[p] = '"'B then
                            let q0 = p + 1
                            let mutable q1 = q0
                            while q1 < portableMlir.Length && portableMlir.[q1] <> '"'B do q1 <- q1 + 1
                            if q1 > q0 then
                                mlirAnchors.Add(System.Text.Encoding.UTF8.GetString(portableMlir, q0, q1 - q0)) |> ignore
                            p <- q1 + 1
                        else
                            p <- p + 1
                let smtAnchors =
                    match obligationsSmt2 with
                    | Some smtBytes ->
                        let set = System.Collections.Generic.HashSet<string>(StringComparer.Ordinal)
                        let prefix = "; solver scope "B
                        let mutable p = 0
                        while p < smtBytes.Length do
                            let mutable eol = p
                            while eol < smtBytes.Length && smtBytes.[eol] <> '\n'B do eol <- eol + 1
                            if eol - p > prefix.Length then
                                let mutable matched = true
                                for k = 0 to prefix.Length - 1 do
                                    if smtBytes.[p + k] <> prefix.[k] then matched <- false
                                if matched then
                                    let a0 = p + prefix.Length
                                    let mutable a1 = a0
                                    while a1 < eol && smtBytes.[a1] > 32uy do a1 <- a1 + 1
                                    if a1 > a0 then
                                        set.Add(System.Text.Encoding.UTF8.GetString(smtBytes, a0, a1 - a0)) |> ignore
                            p <- eol + 1
                        Some set
                    | None -> None
                let mutable err : string option = None
                let mutable verified = 0
                let mutable i = 0
                while i < obs.Count && err.IsNone do
                    let ob = obs.Items.[i]
                    let isReachable = ob.SiteNodeId < 0 || (ob.SiteNodeId < rev.TotalNodeCount && Bitset.test rev.Reachable ob.SiteNodeId)
                    if isReachable then
                        let anchor = ob.AnchorName
                        if not (mlirAnchors.Contains(anchor)) then
                            err <- Some $"Obligation correspondence mismatch: anchor '{anchor}' missing from portable MLIR clef.obligations"
                        else
                            match smtAnchors with
                            | Some smtSet when ob.Status <> PhgObligationStatus.DischargedStatically ->
                                if not (smtSet.Contains(anchor)) then
                                    err <- Some $"Obligation correspondence mismatch: anchor '{anchor}' missing from SMT-LIB2 obligation carrier"
                            | _ -> ()
                            verified <- verified + 1
                    i <- i + 1
                match err with
                | Some e -> Error e
                | None -> Ok verified

/// Single-pass portable witnessed MLIR + two-sided obligation bundle reusing a pooled `MlirEmitterWorkspace`.
let emitPortableMlirDetailedWithWorkspace (ws: MlirEmitterWorkspace) (res: CheckResult) (platform: PlatformProfile) (smt: inref<SmtElisionResult>) (moduleName: string) : PortableMlirBundle =
    let stats = emitPortableMlirWithSmtInto ws res platform &smt
    let mlirBytes = ws.Writer.ToExactBytes()
    let usesStdout = ReadOnlySpan<byte>(mlirBytes).IndexOf("@__phg_write_stdout"B) >= 0
    let rev = res.Revision
    let obs = rev.Obligations
    let reachableAnchors = ResizeArray<string>()
    for i = 0 to obs.Count - 1 do
        let ob = obs.Items.[i]
        if ob.SiteNodeId < 0 || (ob.SiteNodeId < rev.TotalNodeCount && Bitset.test rev.Reachable ob.SiteNodeId) then
            reachableAnchors.Add(ob.AnchorName)
    let smtOpt =
        if reachableAnchors.Count > 0 then
            let bytes = ClefCompilerService.ProjectService.emitReachableObligationsSmt2 rev false
            if bytes.Length > 0 then Some bytes else None
        else None
    { PortableMlir = mlirBytes
      ObligationsSmt2 = smtOpt
      ObligationAnchors = reachableAnchors.ToArray()
      UnsupportedDiagnostics = ws.UnsupportedDiagnostics.ToArray()
      ExternLibraries = ws.ExternLibraries.ToArray()
      Stats = stats
      UsesStdout = usesStdout
      PointerBits = platform.PointerBits
      ModuleName = moduleName }

/// Single-pass portable witnessed MLIR + two-sided obligation bundle for `Composer`.
let emitPortableMlirDetailed (res: CheckResult) (platform: PlatformProfile) (smt: inref<SmtElisionResult>) (moduleName: string) : PortableMlirBundle =
    let ws = MlirEmitterWorkspace(max 512 res.Revision.SyntaxNodeCount, max 4096 (int res.Stats.TotalSourceBytes * 4))
    emitPortableMlirDetailedWithWorkspace ws res platform &smt moduleName

/// Zero-copy FPHGIDX4 view metadata emitter (reads directly from `PhgRevisionBinary.PhgRevisionView`, 0 B open!).
let emitModuleHeaderFromView (w: MlirByteWriter) (view: inref<PhgRevisionBinary.PhgRevisionView>) : int =
    w.Reset()
    w.WriteAscii("// Fidelity.PHG FPHGIDX4 Zero-Copy Portable MLIR Module\n")
    w.WriteAscii("// nodes="); w.WriteInt(view.TotalNodeCount)
    w.WriteAscii(" edges="); w.WriteInt(view.Edges.Length)
    w.WriteAscii(" callables="); w.WriteInt(view.Callables.Length)
    w.WriteAscii(" decisions="); w.WriteInt(view.DecisionNodes.Length)
    w.WriteAscii(" obligations="); w.WriteInt(view.Obligations.Length)
    w.WriteAscii("\nmodule {\n}\n")
    w.Length
