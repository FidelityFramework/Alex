module Fidelity.PHG.Mlir.FarscapeDescriptors

open System
open System.Text
open ClefArena.SyntaxKinds
open ClefArena.ArenaBuilder
open Fidelity.PHG.PhgTypeStore
open Fidelity.PHG.PhgRevision

/// C ABI type classification read structurally from Farscape's quoted `BAREWire.Descriptors.TypeRef`.
[<Struct>]
type AbiTypeKind =
    | SignedInt of signedBits: int
    | UnsignedInt of unsignedBits: int
    | Float of floatBits: int
    | Pointer of ptrBits: int
    | Bool
    | Void
    | Named of namedType: string
    | Entry of entryContract: string
    | StructByValue of structId: int * totalBytes: int

/// Parameter crossing convention read structurally from `BAREWire.Descriptors.PassBy`.
[<Struct>]
type AbiPassBy =
    | Value
    | Reference
    | ReadOnlyReference
    | WriteOnlyReference
    | FixedEntrySentinel of sentinelName: string * sentinelValue: int64

[<Struct>]
type AbiParam =
    val Name: string
    val Type: AbiTypeKind
    val PassBy: AbiPassBy
    new(name, ty, passBy) = { Name = name; Type = ty; PassBy = passBy }

/// Structurally extracted `BAREWire.Descriptors.FunctionDescriptor` (zero reflection, zero BAREWire assembly ref).
type FarscapeFunctionDesc = {
    CName: string
    Parameters: AbiParam[]
    ReturnType: AbiTypeKind
    CallingConvention: string
    OwnershipTransfer: string
    DescriptorNodeG: int
}

/// Structurally extracted `BAREWire.Descriptors.CallbackInvocationContract` (`TypeRef.Entry` C callback ABI).
type FarscapeCallbackContract = {
    Binding: string
    Parameter: int
    Parameters: AbiParam[]
    ReturnType: AbiTypeKind
    CallingConvention: string
    DescriptorNodeG: int
}

/// How a borrowed read-only input buffer crosses the C boundary (`ReadOnlyBufferDescriptor.Extent`).
[<Struct>]
type ReadOnlyBufferExtentKind =
    | ExplicitCount of countParameter: int
    | UncountedNulTerminated

/// Structurally extracted `BAREWire.Descriptors.ReadOnlyBufferDescriptor`.
type FarscapeReadOnlyBufferDesc = {
    Binding: string
    Parameter: int
    Extent: ReadOnlyBufferExtentKind
    IsUtf8Text: bool
    DescriptorNodeG: int
}

/// How a borrowed foreign pointer result's byte length is determined (`BorrowedResultViewDescriptor.Extent`).
type BorrowedResultExtentKind =
    | BorrowedNulTerminated
    | BorrowedCompanionCall of companionBinding: string * argOrdinals: int[]

/// Structurally extracted `BAREWire.Descriptors.BorrowedResultViewDescriptor`.
type FarscapeBorrowedResultDesc = {
    Binding: string
    IsUtf8Text: bool
    Extent: BorrowedResultExtentKind
    Owner: int
    DescriptorNodeG: int
}

let shortBindingName (qualified: string) : string =
    let idx = qualified.LastIndexOf('.')
    if idx >= 0 && idx + 1 < qualified.Length then qualified.Substring(idx + 1) else qualified

let private spanEq (s: ReadOnlySpan<byte>) (lit: string) : bool =
    if s.Length <> lit.Length then false
    else
        let mutable i = 0
        let mutable ok = true
        while i < lit.Length && ok do
            if s.[i] <> byte lit.[i] then ok <- false
            i <- i + 1
        ok

let private unwrapParen (a: inref<ParseArena>) (nodeId: int) : int =
    let mutable cur = nodeId
    let mutable guard = 0
    while cur >= 0 && cur < a.NodeCount && guard < 16 && byte (a.Nodes.[cur].Header &&& 0xFF) = NodeKind.ExprParen && a.Nodes.[cur].Left >= 0 do
        cur <- a.Nodes.[cur].Left
        guard <- guard + 1
    cur

let private tryReadStringLit (a: inref<ParseArena>) (nodeId: int) : string option =
    let cur = unwrapParen &a nodeId
    if cur < 0 || cur >= a.NodeCount then None
    else
        let n = a.Nodes.[cur]
        let k = byte (n.Header &&& 0xFF)
        if k = NodeKind.ExprConst && n.Token >= 0 && n.Token < a.TokenCount then
            let s = Encoding.UTF8.GetString(a.TokenSpan(n.Token))
            if s.Length >= 2 && s.[0] = '"' && s.[s.Length - 1] = '"' then
                Some (s.Substring(1, s.Length - 2))
            else None
        else None

let rec private tryReadInt64Lit (a: inref<ParseArena>) (nodeId: int) : int64 option =
    let cur = unwrapParen &a nodeId
    if cur < 0 || cur >= a.NodeCount then None
    else
        let n = a.Nodes.[cur]
        let k = byte (n.Header &&& 0xFF)
        if k = NodeKind.ExprConst && n.Token >= 0 && n.Token < a.TokenCount then
            let mutable s = Encoding.UTF8.GetString(a.TokenSpan(n.Token)).Replace("_", "")
            while s.Length > 0 && (let c = s.[s.Length - 1] in c = 'L' || c = 'l' || c = 'u' || c = 'U' || c = 'y' || c = 's' || c = 'n') do
                s <- s.Substring(0, s.Length - 1)
            match Int64.TryParse(s) with
            | true, v -> Some v
            | _ -> None
        elif (k = NodeKind.ExprPrefix || k = NodeKind.ExprApp) && n.Left >= 0 then
            // Handle unary negation `-1` (`ExprPrefix` with `-` token, or `ExprApp(ExprIdent("-"), ExprConst(1))`)
            if k = NodeKind.ExprPrefix then
                let isNeg = n.Token >= 0 && n.Token < a.TokenCount && spanEq (a.TokenSpan(n.Token)) "-"
                if isNeg then
                    match tryReadInt64Lit &a n.Left with
                    | Some v -> Some (-v)
                    | None -> None
                else None
            elif n.Right >= 0 then
                let fnN = a.Nodes.[n.Left]
                let isNeg =
                    byte (fnN.Header &&& 0xFF) = NodeKind.ExprIdent &&
                    fnN.Token >= 0 && fnN.Token < a.TokenCount &&
                    (let sp = a.TokenSpan(fnN.Token) in spanEq sp "-" || spanEq sp "~-")
                if isNeg then
                    match tryReadInt64Lit &a n.Right with
                    | Some v -> Some (-v)
                    | None -> None
                else None
            else None
        else None

let private tryReadIdentTail (a: inref<ParseArena>) (nodeId: int) : string option =
    let cur = unwrapParen &a nodeId
    if cur < 0 || cur >= a.NodeCount then None
    else
        let n = a.Nodes.[cur]
        match byte (n.Header &&& 0xFF) with
        | NodeKind.ExprIdent when n.Token >= 0 && n.Token < a.TokenCount ->
            Some (Encoding.UTF8.GetString(a.TokenSpan(n.Token)))
        | NodeKind.ExprLongIdent when n.Right >= 1 ->
            let tok = a.Extra.[n.Left + n.Right - 1]
            if tok >= 0 && tok < a.TokenCount then Some (Encoding.UTF8.GetString(a.TokenSpan(tok)))
            else None
        | _ -> None

/// Extract `(library, symbol)` from `[<FidelityExtern("lib", "sym")>]` or `[<FidelityExtern("sym")>]`.
let tryExtractFidelityExtern (a: inref<ParseArena>) (attrsId: int) : struct (string * string) option =
    if attrsId < 0 || attrsId >= a.NodeCount then None
    else
        let an = a.Nodes.[attrsId]
        let mutable found : struct (string * string) option = None
        let mutable i = 0
        while i < an.Right && found.IsNone do
            let attrN = a.Extra.[an.Left + i]
            if attrN >= 0 && attrN < a.NodeCount then
                let nd = a.Nodes.[attrN]
                let idNode = nd.Left
                let isExt =
                    if idNode >= 0 && idNode < a.NodeCount then
                        let idn = a.Nodes.[idNode]
                        if byte (idn.Header &&& 0xFF) = NodeKind.ExprLongIdent && idn.Right >= 1 then
                            let t = a.Extra.[idn.Left + idn.Right - 1]
                            t >= 0 && t < a.TokenCount && spanEq (a.TokenSpan(t)) "FidelityExtern"
                        else false
                    elif nd.Token >= 0 && nd.Token < a.TokenCount then
                        spanEq (a.TokenSpan(nd.Token)) "FidelityExtern"
                    else false
                if isExt && nd.Right >= 0 && nd.Right < a.NodeCount then
                    let argNode = unwrapParen &a nd.Right
                    let an2 = a.Nodes.[argNode]
                    if byte (an2.Header &&& 0xFF) = NodeKind.ExprTuple && an2.Right >= 2 then
                        match tryReadStringLit &a a.Extra.[an2.Left], tryReadStringLit &a a.Extra.[an2.Left + 1] with
                        | Some lib, Some sym -> found <- Some (struct (lib, sym))
                        | None, Some sym -> found <- Some (struct ("", sym))
                        | _ -> ()
                    else
                        match tryReadStringLit &a argNode with
                        | Some sym -> found <- Some (struct ("", sym))
                        | None -> ()
            i <- i + 1
        found

let private tryParseTypeRef (a: inref<ParseArena>) (nodeId: int) : Result<AbiTypeKind, string> =
    let cur = unwrapParen &a nodeId
    if cur < 0 || cur >= a.NodeCount then Error "Missing TypeRef node"
    else
        let n = a.Nodes.[cur]
        let k = byte (n.Header &&& 0xFF)
        if k = NodeKind.ExprIdent || k = NodeKind.ExprLongIdent then
            match tryReadIdentTail &a cur with
            | Some "Bool" -> Ok AbiTypeKind.Bool
            | Some "Void" -> Ok AbiTypeKind.Void
            | Some other -> Error $"Unsupported nullary TypeRef '{other}'"
            | None -> Error "Unreadable TypeRef identifier"
        elif k = NodeKind.ExprApp && n.Left >= 0 && n.Right >= 0 then
            let head = tryReadIdentTail &a n.Left
            let arg = unwrapParen &a n.Right
            match head with
            | Some "Integer" ->
                let an = a.Nodes.[arg]
                if byte (an.Header &&& 0xFF) = NodeKind.ExprTuple && an.Right = 2 then
                    let signOpt = tryReadIdentTail &a a.Extra.[an.Left]
                    let bitsOpt = tryReadInt64Lit &a a.Extra.[an.Left + 1]
                    match signOpt, bitsOpt with
                    | Some "Signed", Some b when b > 0L && b <= 128L -> Ok (AbiTypeKind.SignedInt (int b))
                    | Some "Unsigned", Some b when b > 0L && b <= 128L -> Ok (AbiTypeKind.UnsignedInt (int b))
                    | _, Some b -> Error $"CCS8207: Invalid integer ABI bit width {b} in FunctionDescriptor"
                    | _ -> Error "Malformed Integer(Signedness, bits) in FunctionDescriptor"
                else Error "Expected tuple (Signed|Unsigned, bits) for Integer TypeRef"
            | Some "Float" ->
                match tryReadInt64Lit &a arg with
                | Some b when b = 16L || b = 32L || b = 64L || b = 128L -> Ok (AbiTypeKind.Float (int b))
                | Some b -> Error $"CCS8207: Invalid float ABI bit width {b} in FunctionDescriptor"
                | None -> Error "Expected bit width literal for Float TypeRef"
            | Some "Pointer" ->
                match tryReadInt64Lit &a arg with
                | Some b when b > 0L && b <= 128L -> Ok (AbiTypeKind.Pointer (int b))
                | Some b -> Error $"CCS8207: Invalid pointer ABI bit width {b} in FunctionDescriptor"
                | None -> Error "Expected bit width literal for Pointer TypeRef"
            | Some "Named" ->
                match tryReadStringLit &a arg with
                | Some s -> Ok (AbiTypeKind.Named s)
                | None -> Error "Expected string literal for Named TypeRef"
            | Some "Entry" ->
                match tryReadStringLit &a arg with
                | Some s -> Ok (AbiTypeKind.Entry s)
                | None -> Error "Expected string literal for Entry TypeRef"
            | Some other -> Error $"Unsupported TypeRef constructor '{other}'"
            | None -> Error "Unreadable TypeRef application head"
        else
            Error "Unsupported TypeRef syntax shape"

let private tryParsePassBy (a: inref<ParseArena>) (nodeId: int) : Result<AbiPassBy, string> =
    let cur = unwrapParen &a nodeId
    if cur < 0 || cur >= a.NodeCount then Error "Missing PassBy node"
    else
        let n = a.Nodes.[cur]
        let k = byte (n.Header &&& 0xFF)
        if k = NodeKind.ExprIdent || k = NodeKind.ExprLongIdent then
            match tryReadIdentTail &a cur with
            | Some "Value" -> Ok AbiPassBy.Value
            | Some "Reference" -> Ok AbiPassBy.Reference
            | Some "ReadOnlyReference" -> Ok AbiPassBy.ReadOnlyReference
            | Some other -> Error $"Unsupported PassBy '{other}'"
            | None -> Error "Unreadable PassBy identifier"
        elif k = NodeKind.ExprApp && n.Left >= 0 && n.Right >= 0 then
            match tryReadIdentTail &a n.Left with
            | Some "Fixed" ->
                let inner = unwrapParen &a n.Right
                if inner >= 0 && inner < a.NodeCount && byte (a.Nodes.[inner].Header &&& 0xFF) = NodeKind.ExprApp then
                    let inn = a.Nodes.[inner]
                    match tryReadIdentTail &a inn.Left with
                    | Some "EntrySentinel" ->
                        let tup = unwrapParen &a inn.Right
                        let tn = a.Nodes.[tup]
                        if byte (tn.Header &&& 0xFF) = NodeKind.ExprTuple && tn.Right = 2 then
                            match tryReadStringLit &a a.Extra.[tn.Left], tryReadInt64Lit &a a.Extra.[tn.Left + 1] with
                            | Some nm, Some v -> Ok (AbiPassBy.FixedEntrySentinel (nm, v))
                            | _ -> Error "Malformed EntrySentinel(name, value)"
                        else Error "Expected tuple (name, value) for EntrySentinel"
                    | Some other -> Error $"Unsupported FixedArgument '{other}'"
                    | None -> Error "Unreadable FixedArgument"
                else Error "Expected EntrySentinel inside PassBy.Fixed"
            | Some other -> Error $"Unsupported PassBy constructor '{other}'"
            | None -> Error "Unreadable PassBy application"
        else Error "Unsupported PassBy syntax shape"

let rec private flattenSeqElements (a: inref<ParseArena>) (nid: int) (depth: int) (outList: ResizeArray<int>) =
    if nid < 0 || nid >= a.NodeCount || depth > 64 then ()
    else
        let n = a.Nodes.[nid]
        match byte (n.Header &&& 0xFF) with
        | NodeKind.ExprSeq ->
            flattenSeqElements &a n.Left (depth + 1) outList
            flattenSeqElements &a n.Right (depth + 1) outList
        | NodeKind.ExprParen ->
            flattenSeqElements &a n.Left (depth + 1) outList
        | _ -> outList.Add(nid)

let private collectArrayElements (a: inref<ParseArena>) (arrNodeId: int) (outList: ResizeArray<int>) =
    let cur = unwrapParen &a arrNodeId
    if cur >= 0 && cur < a.NodeCount then
        let n = a.Nodes.[cur]
        let k = byte (n.Header &&& 0xFF)
        if k = NodeKind.ExprArray || k = NodeKind.ExprList then
            for i = 0 to n.Right - 1 do
                flattenSeqElements &a a.Extra.[n.Left + i] 0 outList

let private tryParseParamRecord (a: inref<ParseArena>) (recNodeId: int) : Result<AbiParam, string> =
    let cur = unwrapParen &a recNodeId
    if cur < 0 || cur >= a.NodeCount || byte (a.Nodes.[cur].Header &&& 0xFF) <> NodeKind.ExprRecord then
        Error "Expected ParameterInfo record inside Parameters array"
    else
        let rn = a.Nodes.[cur]
        let mutable nameOpt : string option = None
        let mutable tyRes : Result<AbiTypeKind, string> option = None
        let mutable passRes : Result<AbiPassBy, string> option = None
        for i = 0 to rn.Right - 1 do
            let fId = a.Extra.[rn.Left + i]
            if fId >= 0 && fId < a.NodeCount && byte (a.Nodes.[fId].Header &&& 0xFF) = NodeKind.ExprRecordField then
                let fn = a.Nodes.[fId]
                match tryReadIdentTail &a fn.Left with
                | Some "Name" -> nameOpt <- tryReadStringLit &a fn.Right
                | Some "Type" -> tyRes <- Some (tryParseTypeRef &a fn.Right)
                | Some "PassBy" -> passRes <- Some (tryParsePassBy &a fn.Right)
                | _ -> ()
        match nameOpt, tyRes, passRes with
        | Some nm, Some (Ok ty), Some (Ok pb) -> Ok (AbiParam(nm, ty, pb))
        | _, Some (Error e), _ -> Error e
        | _, _, Some (Error e) -> Error e
        | _ -> Error "Incomplete ParameterInfo record (requires Name, Type, PassBy)"

/// Structurally parse a sibling `<@ { CName = ...; Parameters = ...; ReturnType = ... } @>` FunctionDescriptor quotation.
/// Returns `None` if `rhsLocal` is not a quoted FunctionDescriptor record.
let tryParseFunctionDescriptor (a: inref<ParseArena>) (rhsLocal: int) (descNodeG: int) : Result<FarscapeFunctionDesc, string> option =
    let cur = unwrapParen &a rhsLocal
    if cur < 0 || cur >= a.NodeCount || byte (a.Nodes.[cur].Header &&& 0xFF) <> NodeKind.ExprQuote then None
    else
        let inner = unwrapParen &a a.Nodes.[cur].Left
        if inner < 0 || inner >= a.NodeCount || byte (a.Nodes.[inner].Header &&& 0xFF) <> NodeKind.ExprRecord then None
        else
            let rn = a.Nodes.[inner]
            let mutable hasCName = false
            let mutable cNameOpt : string option = None
            let mutable paramsNode = -1
            let mutable retNode = -1
            let mutable callConv = "CDecl"
            let mutable transfer = "Undeclared"
            for i = 0 to rn.Right - 1 do
                let fId = a.Extra.[rn.Left + i]
                if fId >= 0 && fId < a.NodeCount && byte (a.Nodes.[fId].Header &&& 0xFF) = NodeKind.ExprRecordField then
                    let fn = a.Nodes.[fId]
                    match tryReadIdentTail &a fn.Left with
                    | Some "CName" ->
                        hasCName <- true
                        cNameOpt <- tryReadStringLit &a fn.Right
                    | Some "Parameters" -> paramsNode <- fn.Right
                    | Some "ReturnType" -> retNode <- fn.Right
                    | Some "CallingConvention" ->
                        match tryReadIdentTail &a fn.Right with
                        | Some s -> callConv <- s
                        | None -> ()
                    | Some "OwnershipTransfer" ->
                        match tryReadIdentTail &a fn.Right with
                        | Some s -> transfer <- s
                        | None -> ()
                    | _ -> ()
            if not hasCName then None
            else
                match cNameOpt with
                | None -> Some (Error "CCS8208: FunctionDescriptor.CName must be a string literal")
                | Some cname ->
                    let elemNodes = ResizeArray<int>()
                    if paramsNode >= 0 then collectArrayElements &a paramsNode elemNodes
                    let parsedParams = Array.zeroCreate<AbiParam> elemNodes.Count
                    let mutable errOpt : string option = None
                    let mutable pi = 0
                    while pi < elemNodes.Count && errOpt.IsNone do
                        match tryParseParamRecord &a elemNodes.[pi] with
                        | Ok p -> parsedParams.[pi] <- p
                        | Error e -> errOpt <- Some e
                        pi <- pi + 1
                    match errOpt with
                    | Some e -> Some (Error e)
                    | None ->
                        if retNode < 0 then Some (Error $"CCS8208: FunctionDescriptor '{cname}' missing ReturnType")
                        else
                            match tryParseTypeRef &a retNode with
                            | Error e -> Some (Error e)
                            | Ok retTy ->
                                Some (Ok {
                                    CName = cname
                                    Parameters = parsedParams
                                    ReturnType = retTy
                                    CallingConvention = callConv
                                    OwnershipTransfer = transfer
                                    DescriptorNodeG = descNodeG
                                })

/// Validate a `[<FidelityExtern>]` binding against its sibling `FunctionDescriptor`:
/// verifies exact CName agreement and non-Fixed parameter arity correspondence.
let validateExternAgainstDescriptor (extSym: string) (clefParamCount: int) (desc: FarscapeFunctionDesc) : Result<unit, string> =
    if desc.CName <> extSym then
        Error $"CCS8208: FunctionDescriptor.CName '{desc.CName}' disagrees with FidelityExtern symbol '{extSym}'"
    else
        let mutable clefExpected = 0
        for i = 0 to desc.Parameters.Length - 1 do
            match desc.Parameters.[i].PassBy with
            | AbiPassBy.FixedEntrySentinel _ -> ()
            | _ -> clefExpected <- clefExpected + 1
        // Allow 0-arg Clef `unit` wrapper (`let f () : ...`) matching 0-param C descriptor!
        let unitMatchesEmpty = clefExpected = 0 && clefParamCount = 1
        if clefExpected <> clefParamCount && not unitMatchesEmpty then
            Error $"CCS8208: FunctionDescriptor '{extSym}' expects {clefExpected} non-fixed Clef argument(s), but binding declares {clefParamCount}"
        else
            Ok ()

/// Structurally parse `<@ { Binding = ...; Parameter = ...; Signature = { Parameters = ...; ReturnType = ... } } @>` CallbackInvocationContract.
let tryParseCallbackInvocationContract (a: inref<ParseArena>) (rhsLocal: int) (descNodeG: int) : Result<FarscapeCallbackContract, string> option =
    let cur = unwrapParen &a rhsLocal
    if cur < 0 || cur >= a.NodeCount || byte (a.Nodes.[cur].Header &&& 0xFF) <> NodeKind.ExprQuote then None
    else
        let inner = unwrapParen &a a.Nodes.[cur].Left
        if inner < 0 || inner >= a.NodeCount || byte (a.Nodes.[inner].Header &&& 0xFF) <> NodeKind.ExprRecord then None
        else
            let rn = a.Nodes.[inner]
            let mutable bindingOpt : string option = None
            let mutable paramOpt : int64 option = None
            let mutable sigNode = -1
            for i = 0 to rn.Right - 1 do
                let fId = a.Extra.[rn.Left + i]
                if fId >= 0 && fId < a.NodeCount && byte (a.Nodes.[fId].Header &&& 0xFF) = NodeKind.ExprRecordField then
                    let fn = a.Nodes.[fId]
                    match tryReadIdentTail &a fn.Left with
                    | Some "Binding" -> bindingOpt <- tryReadStringLit &a fn.Right
                    | Some "Parameter" -> paramOpt <- tryReadInt64Lit &a fn.Right
                    | Some "Signature" -> sigNode <- unwrapParen &a fn.Right
                    | _ -> ()
            if sigNode < 0 || bindingOpt.IsNone || paramOpt.IsNone then None
            elif sigNode >= a.NodeCount || byte (a.Nodes.[sigNode].Header &&& 0xFF) <> NodeKind.ExprRecord then
                Some (Error "CCS8208: CallbackInvocationContract.Signature must be an EntrySignature record")
            else
                let sn = a.Nodes.[sigNode]
                let mutable paramsNode = -1
                let mutable retNode = -1
                let mutable callConv = "CDecl"
                for i = 0 to sn.Right - 1 do
                    let fId = a.Extra.[sn.Left + i]
                    if fId >= 0 && fId < a.NodeCount && byte (a.Nodes.[fId].Header &&& 0xFF) = NodeKind.ExprRecordField then
                        let fn = a.Nodes.[fId]
                        match tryReadIdentTail &a fn.Left with
                        | Some "Parameters" -> paramsNode <- fn.Right
                        | Some "ReturnType" -> retNode <- fn.Right
                        | Some "CallingConvention" ->
                            match tryReadIdentTail &a fn.Right with
                            | Some s -> callConv <- s
                            | None -> ()
                        | _ -> ()
                let elemNodes = ResizeArray<int>()
                if paramsNode >= 0 then collectArrayElements &a paramsNode elemNodes
                let parsedParams = Array.zeroCreate<AbiParam> elemNodes.Count
                let mutable errOpt : string option = None
                let mutable pi = 0
                while pi < elemNodes.Count && errOpt.IsNone do
                    match tryParseParamRecord &a elemNodes.[pi] with
                    | Ok p -> parsedParams.[pi] <- p
                    | Error e -> errOpt <- Some e
                    pi <- pi + 1
                match errOpt with
                | Some e -> Some (Error e)
                | None ->
                    if retNode < 0 then Some (Error "CCS8208: CallbackInvocationContract.Signature missing ReturnType")
                    else
                        match tryParseTypeRef &a retNode with
                        | Error e -> Some (Error e)
                        | Ok retTy ->
                            Some (Ok {
                                Binding = bindingOpt.Value
                                Parameter = int paramOpt.Value
                                Parameters = parsedParams
                                ReturnType = retTy
                                CallingConvention = callConv
                                DescriptorNodeG = descNodeG
                            })

/// Structurally parse `<@ { Binding = ...; Parameter = ...; Extent = ExplicitCount n | UncountedNulTerminated; Content = ... } @>` ReadOnlyBufferDescriptor.
let tryParseReadOnlyBufferDescriptor (a: inref<ParseArena>) (rhsLocal: int) (descNodeG: int) : Result<FarscapeReadOnlyBufferDesc, string> option =
    let cur = unwrapParen &a rhsLocal
    if cur < 0 || cur >= a.NodeCount || byte (a.Nodes.[cur].Header &&& 0xFF) <> NodeKind.ExprQuote then None
    else
        let inner = unwrapParen &a a.Nodes.[cur].Left
        if inner < 0 || inner >= a.NodeCount || byte (a.Nodes.[inner].Header &&& 0xFF) <> NodeKind.ExprRecord then None
        else
            let rn = a.Nodes.[inner]
            let mutable bindingOpt : string option = None
            let mutable paramOpt : int64 option = None
            let mutable extentNode = -1
            let mutable hasRetention = false
            let mutable isUtf8 = true
            for i = 0 to rn.Right - 1 do
                let fId = a.Extra.[rn.Left + i]
                if fId >= 0 && fId < a.NodeCount && byte (a.Nodes.[fId].Header &&& 0xFF) = NodeKind.ExprRecordField then
                    let fn = a.Nodes.[fId]
                    match tryReadIdentTail &a fn.Left with
                    | Some "Binding" -> bindingOpt <- tryReadStringLit &a fn.Right
                    | Some "Parameter" -> paramOpt <- tryReadInt64Lit &a fn.Right
                    | Some "Extent" -> extentNode <- unwrapParen &a fn.Right
                    | Some "Retention" -> hasRetention <- true
                    | Some "Content" ->
                        match tryReadIdentTail &a fn.Right with
                        | Some "RawBytes" -> isUtf8 <- false
                        | _ -> isUtf8 <- true
                    | _ -> ()
            if not hasRetention || extentNode < 0 || bindingOpt.IsNone || paramOpt.IsNone then None
            else
                let en = a.Nodes.[extentNode]
                let ek = byte (en.Header &&& 0xFF)
                if (ek = NodeKind.ExprIdent || ek = NodeKind.ExprLongIdent) && tryReadIdentTail &a extentNode = Some "UncountedNulTerminated" then
                    Some (Ok { Binding = bindingOpt.Value; Parameter = int paramOpt.Value; Extent = ReadOnlyBufferExtentKind.UncountedNulTerminated; IsUtf8Text = isUtf8; DescriptorNodeG = descNodeG })
                elif ek = NodeKind.ExprApp && en.Left >= 0 && en.Right >= 0 && tryReadIdentTail &a en.Left = Some "ExplicitCount" then
                    match tryReadInt64Lit &a en.Right with
                    | Some cp when cp >= 0L ->
                        Some (Ok { Binding = bindingOpt.Value; Parameter = int paramOpt.Value; Extent = ReadOnlyBufferExtentKind.ExplicitCount (int cp); IsUtf8Text = isUtf8; DescriptorNodeG = descNodeG })
                    | _ -> Some (Error "CCS8208: ReadOnlyBufferDescriptor.Extent ExplicitCount requires non-negative parameter ordinal")
                else None

/// Structurally parse `<@ { Binding = ...; Content = ...; Extent = NulTerminated | CompanionCall(...); Owner = ... } @>` BorrowedResultViewDescriptor.
let tryParseBorrowedResultViewDescriptor (a: inref<ParseArena>) (rhsLocal: int) (descNodeG: int) : Result<FarscapeBorrowedResultDesc, string> option =
    let cur = unwrapParen &a rhsLocal
    if cur < 0 || cur >= a.NodeCount || byte (a.Nodes.[cur].Header &&& 0xFF) <> NodeKind.ExprQuote then None
    else
        let inner = unwrapParen &a a.Nodes.[cur].Left
        if inner < 0 || inner >= a.NodeCount || byte (a.Nodes.[inner].Header &&& 0xFF) <> NodeKind.ExprRecord then None
        else
            let rn = a.Nodes.[inner]
            let mutable bindingOpt : string option = None
            let mutable ownerOpt : int64 option = None
            let mutable extentNode = -1
            let mutable hasInvalidatedBy = false
            let mutable isUtf8 = true
            for i = 0 to rn.Right - 1 do
                let fId = a.Extra.[rn.Left + i]
                if fId >= 0 && fId < a.NodeCount && byte (a.Nodes.[fId].Header &&& 0xFF) = NodeKind.ExprRecordField then
                    let fn = a.Nodes.[fId]
                    match tryReadIdentTail &a fn.Left with
                    | Some "Binding" -> bindingOpt <- tryReadStringLit &a fn.Right
                    | Some "Owner" -> ownerOpt <- tryReadInt64Lit &a fn.Right
                    | Some "Extent" -> extentNode <- unwrapParen &a fn.Right
                    | Some "InvalidatedBy" -> hasInvalidatedBy <- true
                    | Some "Content" ->
                        match tryReadIdentTail &a fn.Right with
                        | Some "RawBytes" -> isUtf8 <- false
                        | _ -> isUtf8 <- true
                    | _ -> ()
            if not hasInvalidatedBy || extentNode < 0 || bindingOpt.IsNone || ownerOpt.IsNone then None
            else
                let en = a.Nodes.[extentNode]
                let ek = byte (en.Header &&& 0xFF)
                if (ek = NodeKind.ExprIdent || ek = NodeKind.ExprLongIdent) && tryReadIdentTail &a extentNode = Some "NulTerminated" then
                    Some (Ok { Binding = bindingOpt.Value; IsUtf8Text = isUtf8; Extent = BorrowedNulTerminated; Owner = int ownerOpt.Value; DescriptorNodeG = descNodeG })
                elif ek = NodeKind.ExprApp && en.Left >= 0 && en.Right >= 0 && tryReadIdentTail &a en.Left = Some "CompanionCall" then
                    let tup = unwrapParen &a en.Right
                    if tup >= 0 && tup < a.NodeCount && byte (a.Nodes.[tup].Header &&& 0xFF) = NodeKind.ExprTuple && a.Nodes.[tup].Right = 2 then
                        let tn = a.Nodes.[tup]
                        match tryReadStringLit &a a.Extra.[tn.Left] with
                        | Some compBind ->
                            let elems = ResizeArray<int>()
                            collectArrayElements &a a.Extra.[tn.Left + 1] elems
                            let ords = Array.zeroCreate<int> elems.Count
                            let mutable ok = true
                            for j = 0 to elems.Count - 1 do
                                match tryReadInt64Lit &a elems.[j] with
                                | Some v when v >= 0L -> ords.[j] <- int v
                                | _ -> ok <- false
                            if ok then
                                Some (Ok { Binding = bindingOpt.Value; IsUtf8Text = isUtf8; Extent = BorrowedCompanionCall (compBind, ords); Owner = int ownerOpt.Value; DescriptorNodeG = descNodeG })
                            else Some (Error "CCS8208: BorrowedResultViewDescriptor CompanionCall argument ordinals must be non-negative integers")
                        | None -> Some (Error "CCS8208: BorrowedResultViewDescriptor CompanionCall requires binding name string")
                    else Some (Error "CCS8208: BorrowedResultViewDescriptor CompanionCall requires (binding, [| args |]) tuple")
                else None

/// True if binding `bG` is a compile-time-only quoted descriptor declaration (`Expr<...>` / `<@ ... @>`),
/// which is read structurally by the compiler and never lowered as runtime code (`Bindings.fs:28-33`).
let isDescriptorQuoteBinding (a: inref<ParseArena>) (ts: PhgTypeStore) (rev: inref<PhgRevision>) (bG: int) : bool =
    let tyR = ts.Find(rev.NodeType.[bG])
    if ts.Kinds.[tyR] = PhgTypeKind.ExprQuote then true
    else
        let bn = a.Nodes.[rev.SyntaxOrigin.[bG]]
        if bn.Right >= 2 then
            let rhs = unwrapParen &a a.Extra.[bn.Left + 1]
            rhs >= 0 && rhs < a.NodeCount && byte (a.Nodes.[rhs].Header &&& 0xFF) = NodeKind.ExprQuote
        else false
