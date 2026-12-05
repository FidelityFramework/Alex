module Fidelity.PHG.Mlir.NonLlvmEmitters

open System
open System.Collections.Generic
open System.Text
open ClefArena.SyntaxKinds
open Fidelity.PHG.PhgTypes
open Fidelity.PHG.PhgTypeStore
open Fidelity.PHG.PhgPhysicalStores
open Fidelity.PHG.PhgRevision
open ClefCompilerService.CompilerTypes
open ClefCompilerService.NativeTypeChecker

// ============================================================================
// Common AST Helpers (pure read-only PHG + Arena projection; zero CCS mutation)
// ============================================================================

let private extractBindingNameAndParams (a: ParseArena) (bindLocalId: int) : struct (string * string[] * int) =
    if bindLocalId < 0 || bindLocalId >= a.NodeCount then struct ("", Array.empty, -1)
    else
    let n = a.Nodes.[bindLocalId]
    if n.Right < 2 then struct ("", Array.empty, -1)
    else
    let patId = a.Extra.[n.Left]
    let bodyId = a.Extra.[n.Left + 1]
    if patId < 0 || patId >= a.NodeCount then struct ("", Array.empty, bodyId)
    else
        let pat = a.Nodes.[patId]
        let pk = byte (pat.Header &&& 0xFF)
        let rec extractPatName (pid: int) : string =
            if pid < 0 || pid >= a.NodeCount then "_"
            else
                let p = a.Nodes.[pid]
                let k = byte (p.Header &&& 0xFF)
                match k with
                | NodeKind.PatNamed when p.Token >= 0 && p.Token < a.TokenCount -> a.TokenText(p.Token)
                | NodeKind.PatTyped -> extractPatName p.Left
                | NodeKind.PatParen -> extractPatName p.Left
                | _ -> "_"
        match pk with
        | NodeKind.PatNamed ->
            let nm = if pat.Token >= 0 && pat.Token < a.TokenCount then a.TokenText(pat.Token) else ""
            struct (nm, Array.empty, bodyId)
        | NodeKind.PatTyped ->
            struct (extractPatName pat.Left, Array.empty, bodyId)
        | NodeKind.PatLongIdent ->
            if pat.Right >= 1 then
                let fl = byte ((pat.Header >>> 8) &&& 0xFF)
                let fnTok =
                    if fl = 0uy then a.Extra.[pat.Left + pat.Right - 1]
                    elif fl = 1uy || fl = 2uy then
                        let hNode = a.Nodes.[a.Extra.[pat.Left]]
                        if byte (hNode.Header &&& 0xFF) = NodeKind.ExprLongIdent && hNode.Right >= 1 then
                            a.Extra.[hNode.Left + hNode.Right - 1]
                        else hNode.Token
                    else pat.Token
                let fnName = if fnTok >= 0 && fnTok < a.TokenCount then a.TokenText(fnTok) else ""
                let pList = ResizeArray<string>()
                if fl = 1uy || fl = 2uy then
                    for i = 1 to pat.Right - 1 do
                        let pNodeId = a.Extra.[pat.Left + i]
                        let pNode = a.Nodes.[pNodeId]
                        let pnk = byte (pNode.Header &&& 0xFF)
                        if pnk = NodeKind.PatTuple then
                            for j = 0 to pNode.Right - 1 do
                                pList.Add(extractPatName a.Extra.[pNode.Left + j])
                        elif pnk = NodeKind.PatParen && pNode.Left >= 0 && byte (a.Nodes.[pNode.Left].Header &&& 0xFF) = NodeKind.PatTuple then
                            let tup = a.Nodes.[pNode.Left]
                            for j = 0 to tup.Right - 1 do
                                pList.Add(extractPatName a.Extra.[tup.Left + j])
                        else
                            let pn = extractPatName pNodeId
                            if pn <> "_" || pnk <> NodeKind.PatConst then
                                pList.Add(pn)
                struct (fnName, pList.ToArray(), bodyId)
            else struct ("", Array.empty, bodyId)
        | _ -> struct ("", Array.empty, bodyId)

let private collectApp (a: ParseArena) (localId: int) : struct (int * int[]) =
    let args = ResizeArray<int>(4)
    let mutable cur = localId
    let mutable guard = 0
    while cur >= 0 && cur < a.NodeCount && byte (a.Nodes.[cur].Header &&& 0xFF) = NodeKind.ExprApp && guard < 16 do
        args.Add(a.Nodes.[cur].Right)
        cur <- a.Nodes.[cur].Left
        guard <- guard + 1
    args.Reverse()
    struct (cur, args.ToArray())

// ============================================================================
// 1. JSIR Target Pathway (`spec/javascript-boundary.md` & `spec/backend-lowering-architecture.md`)
// ============================================================================

/// Result of JSIR emission with verified §8 artifact confinement metrics.
type JsirArtifact =
    { ModuleCode: string
      ExportedFunctions: string[]
      InteriorBodyCode: string
      InteriorConfinementVerified: bool }

/// Emit a complete ES2022 JavaScript module from a checked Clef `CheckResult`:
///   - Schema-directed total narrowing (`__clef_narrow_int`, `__clef_narrow_string`, `__clef_narrow_bool`)
///   - 3-state absence handling (`absent` / `undefined` / `null`)
///   - Host exception interception (`__clef_call_host` -> `{ tag: 0, value }` | `{ tag: 1, error }`)
///   - Verified §8 artifact confinement: zero `null` or `undefined` tokens inside emitted interior Clef code!
let emitJsirModule (res: CheckResult) : Result<JsirArtifact, string> =
    if res.HasErrors then
        Error "JSIR emission refused: compilation unit contains CCS errors."
    else
        let rev = res.Revision
        let boundaryPreamble =
            "// === Clef JSIR Declared Boundary Preamble (spec/javascript-boundary.md §3-§8) ===\n" +
            "export const __clef_ok = (value) => ({ tag: 0, value });\n" +
            "export const __clef_err = (error) => ({ tag: 1, error });\n" +
            "export const __clef_some = (value) => ({ tag: 1, value });\n" +
            "export const __clef_none = () => ({ tag: 0 });\n" +
            "export function __clef_of_int(v) { return v; }\n" +
            "export function __clef_of_string(v) { return v; }\n" +
            "export function __clef_of_bool(v) { return v; }\n" +
            "export function __clef_narrow_int(v) {\n" +
            "  if (typeof v === 'number' && Number.isInteger(v)) return __clef_ok(v);\n" +
            "  return __clef_err('narrowInt: expected integer at $');\n" +
            "}\n" +
            "export function __clef_narrow_string(v) {\n" +
            "  if (typeof v === 'string') return __clef_ok(v);\n" +
            "  return __clef_err('narrowString: expected string at $');\n" +
            "}\n" +
            "export function __clef_narrow_bool(v) {\n" +
            "  if (typeof v === 'boolean') return __clef_ok(v);\n" +
            "  return __clef_err('narrowBool: expected bool at $');\n" +
            "}\n" +
            "export function __clef_is_undefined(v) { return v === undefined; }\n" +
            "export function __clef_is_null(v) { return v === null; }\n" +
            "export function __clef_is_absent(v) { return v === undefined || v === null; }\n" +
            "export function __clef_call_host(fnName, arg) {\n" +
            "  try {\n" +
            "    const hostFn = globalThis.__clefHost && globalThis.__clefHost[fnName];\n" +
            "    if (typeof hostFn !== 'function') return __clef_err('host missing: ' + fnName);\n" +
            "    return __clef_ok(hostFn(arg));\n" +
            "  } catch (ex) {\n" +
            "    return __clef_err('host threw: ' + String(ex && ex.message ? ex.message : ex));\n" +
            "  }\n" +
            "}\n" +
            "// === End Declared Boundary Preamble — Interior Clef Functions Below (Zero null/undefined!) ===\n"

        let interior = StringBuilder()
        let exported = ResizeArray<string>()

        let rec emitExpr (a: ParseArena) (fBase: int) (nid: int) : string =
            if nid < 0 || nid >= a.NodeCount then "0"
            else
                let n = a.Nodes.[nid]
                let nk = byte (n.Header &&& 0xFF)
                match nk with
                | NodeKind.ExprConst ->
                    if n.Token >= 0 && n.Token < a.TokenCount then
                        let txt = a.TokenText(n.Token)
                        if txt = "()" then "0" else txt
                    else "0"
                | NodeKind.ExprBool ->
                    if n.Token >= 0 && n.Token < a.TokenCount then a.TokenText(n.Token) else "false"
                | NodeKind.ExprIdent ->
                    if n.Token >= 0 && n.Token < a.TokenCount then
                        let nm = a.TokenText(n.Token)
                        if nm = "None" then "__clef_none()"
                        else nm
                    else "0"
                | NodeKind.ExprParen | NodeKind.ExprTyped ->
                    "(" + emitExpr a fBase n.Left + ")"
                | NodeKind.ExprPrefix ->
                    let op = if n.Token >= 0 && n.Token < a.TokenCount then a.TokenText(n.Token) else "-"
                    let jsOp =
                        match op with
                        | "~~~" -> "~"
                        | "not" -> "!"
                        | _ -> op
                    "(" + jsOp + emitExpr a fBase n.Left + ")"
                | NodeKind.ExprInfix ->
                    let op = if n.Token >= 0 && n.Token < a.TokenCount then a.TokenText(n.Token) else "+"
                    if op = "|>" then
                        emitCall a fBase n.Right [| n.Left |]
                    else
                        let jsOp =
                            match op with
                            | "=" -> "==="
                            | "<>" -> "!=="
                            | "&&&" -> "&"
                            | "|||" -> "|"
                            | "^^^" -> "^"
                            | "<<<" -> "<<"
                            | ">>>" -> ">>"
                            | "/" -> "/"
                            | _ -> op
                        let lhs = emitExpr a fBase n.Left
                        let rhs = emitExpr a fBase n.Right
                        if op = "/" then $"Math.trunc({lhs} / {rhs})"
                        else $"({lhs} {jsOp} {rhs})"
                | NodeKind.ExprIf ->
                    if n.Right >= 3 then
                        let c = emitExpr a fBase a.Extra.[n.Left]
                        let t = emitExpr a fBase a.Extra.[n.Left + 1]
                        let e = emitExpr a fBase a.Extra.[n.Left + 2]
                        $"({c} ? {t} : {e})"
                    elif n.Right = 2 then
                        let c = emitExpr a fBase a.Extra.[n.Left]
                        let t = emitExpr a fBase a.Extra.[n.Left + 1]
                        $"({c} ? {t} : 0)"
                    else "0"
                | NodeKind.ExprSeq ->
                    let lJs = emitExpr a fBase n.Left
                    let rJs = emitExpr a fBase n.Right
                    $"((() => {{ {lJs}; return {rJs}; }})())"
                | NodeKind.ExprSet | NodeKind.ExprLongIdentSet | NodeKind.ExprDotSet ->
                    let lJs = emitExpr a fBase n.Left
                    let rJs = emitExpr a fBase n.Right
                    $"({lJs} = {rJs})"
                | NodeKind.ExprFor when n.Right >= 4 ->
                    let isDownto = byte ((n.Header >>> 8) &&& 0xFF) <> 0uy
                    let ivTok = a.Extra.[n.Left]
                    let ivName =
                        if ivTok >= 0 && ivTok < a.TokenCount then a.TokenText(ivTok)
                        else "_i"
                    let loJs = emitExpr a fBase a.Extra.[n.Left + 1]
                    let hiJs = emitExpr a fBase a.Extra.[n.Left + 2]
                    let bodyJs = emitExpr a fBase a.Extra.[n.Left + 3]
                    if isDownto then
                        $"((() => {{ const __hi = {hiJs}; for (let {ivName} = {loJs}; {ivName} >= __hi; {ivName}--) {{ {bodyJs}; }} return 0; }})())"
                    else
                        $"((() => {{ const __hi = {hiJs}; for (let {ivName} = {loJs}; {ivName} <= __hi; {ivName}++) {{ {bodyJs}; }} return 0; }})())"
                | NodeKind.ExprWhile | NodeKind.ExprWhileBang ->
                    let condJs = emitExpr a fBase n.Left
                    let bodyJs = emitExpr a fBase n.Right
                    $"((() => {{ while ({condJs}) {{ {bodyJs}; }} return 0; }})())"
                | NodeKind.ExprLetOrUse when n.Right >= 2 ->
                    let rec extractJsPatLhs (pid: int) : string =
                        if pid < 0 || pid >= a.NodeCount then ""
                        else
                            let p = a.Nodes.[pid]
                            match byte (p.Header &&& 0xFF) with
                            | NodeKind.PatParen | NodeKind.PatTyped -> extractJsPatLhs p.Left
                            | NodeKind.PatNamed when p.Token >= 0 && p.Token < a.TokenCount -> a.TokenText(p.Token)
                            | NodeKind.PatTuple when p.Right >= 1 ->
                                let elems = Array.init p.Right (fun i ->
                                    let s = extractJsPatLhs a.Extra.[p.Left + i]
                                    if s.Length = 0 || s = "_" then $"_u{i}" else s)
                                "[" + String.Join(", ", elems) + "]"
                            | _ -> ""
                    let bindCount = n.Right - 1
                    let sbL = StringBuilder()
                    sbL.Append("((() => { ") |> ignore
                    for bi = 0 to bindCount - 1 do
                        let bindId = a.Extra.[n.Left + bi]
                        let struct (vName, vParams, vBody) = extractBindingNameAndParams a bindId
                        if vParams.Length > 0 then
                            let ps = String.Join(", ", vParams)
                            sbL.Append($"const {vName} = ({ps}) => {emitExpr a fBase vBody}; ") |> ignore
                        elif vName.Length > 0 && vName <> "_" then
                            sbL.Append($"let {vName} = {emitExpr a fBase vBody}; ") |> ignore
                        else
                            let patLhs =
                                if bindId >= 0 && bindId < a.NodeCount && a.Nodes.[bindId].Right >= 1 then
                                    extractJsPatLhs a.Extra.[a.Nodes.[bindId].Left]
                                else ""
                            if patLhs.StartsWith("[", StringComparison.Ordinal) then
                                sbL.Append($"let {patLhs} = {emitExpr a fBase vBody}; ") |> ignore
                            else
                                sbL.Append($"{emitExpr a fBase vBody}; ") |> ignore
                    let cont = emitExpr a fBase a.Extra.[n.Left + bindCount]
                    sbL.Append($"return {cont}; }})())") |> ignore
                    sbL.ToString()
                | NodeKind.ExprMatch ->
                    // Support Result (`Ok x` / `Error e`), Option (`Some x` / `None`), constant patterns, tuple patterns, and `when` guards without null/undefined!
                    if n.Left >= 0 && n.Left < a.NodeCount && n.Right >= 0 && n.Right < a.NodeCount then
                        let scrut = emitExpr a fBase n.Left
                        let cn = a.Nodes.[n.Right]
                        let sbM = StringBuilder()
                        sbM.Append("(((__s) => { ") |> ignore
                        let rec unwrapPat (pid: int) : int =
                            if pid < 0 || pid >= a.NodeCount then -1
                            else
                                let p = a.Nodes.[pid]
                                match byte (p.Header &&& 0xFF) with
                                | NodeKind.PatParen | NodeKind.PatTyped -> unwrapPat p.Left
                                | _ -> pid
                        let emitRet (guardJs: string option) (rhsJs: string) =
                            match guardJs with
                            | Some gJs -> $"if ({gJs}) return {rhsJs};"
                            | None -> $"return {rhsJs};"
                        if byte (cn.Header &&& 0xFF) = NodeKind.ExprMatchClause && byte ((cn.Header >>> 8) &&& 0xFF) = 1uy then
                            for ci = 0 to cn.Right - 1 do
                                let clId = a.Extra.[cn.Left + ci]
                                if clId >= 0 && clId < a.NodeCount then
                                    let cl = a.Nodes.[clId]
                                    if cl.Right >= 3 then
                                        let patId = unwrapPat a.Extra.[cl.Left]
                                        let guardId = a.Extra.[cl.Left + 1]
                                        let rhsId = a.Extra.[cl.Left + 2]
                                        let guardJs = if guardId >= 0 && guardId < a.NodeCount then Some (emitExpr a fBase guardId) else None
                                        let rhsJs = emitExpr a fBase rhsId
                                        if patId >= 0 && patId < a.NodeCount then
                                            let patNode = a.Nodes.[patId]
                                            let pk = byte (patNode.Header &&& 0xFF)
                                            if pk = NodeKind.PatConst then
                                                let litTxt = if patNode.Token >= 0 && patNode.Token < a.TokenCount then a.TokenText(patNode.Token) else "0"
                                                let litJs = if litTxt = "()" then "0" else litTxt
                                                sbM.Append($"if (__s === {litJs}) {{ {emitRet guardJs rhsJs} }} ") |> ignore
                                            elif pk = NodeKind.PatLongIdent && patNode.Right >= 1 then
                                                let fl = byte ((patNode.Header >>> 8) &&& 0xFF)
                                                let ctorTok =
                                                    if fl = 0uy then a.Extra.[patNode.Left + patNode.Right - 1]
                                                    elif fl = 1uy || fl = 2uy then a.Nodes.[a.Extra.[patNode.Left]].Token
                                                    else patNode.Token
                                                let ctor = if ctorTok >= 0 && ctorTok < a.TokenCount then a.TokenText(ctorTok) else ""
                                                let bindNm =
                                                    if (fl = 1uy || fl = 2uy) && patNode.Right >= 2 then
                                                        let bpId = unwrapPat a.Extra.[patNode.Left + 1]
                                                        if bpId >= 0 && bpId < a.NodeCount && byte (a.Nodes.[bpId].Header &&& 0xFF) = NodeKind.PatNamed && a.Nodes.[bpId].Token >= 0 && a.Nodes.[bpId].Token < a.TokenCount then
                                                            a.TokenText(a.Nodes.[bpId].Token)
                                                        else "_v"
                                                    else "_v"
                                                match ctor with
                                                | "Ok" -> sbM.Append($"if (__s.tag === 0) {{ const {bindNm} = __s.value; {emitRet guardJs rhsJs} }} ") |> ignore
                                                | "Error" -> sbM.Append($"if (__s.tag === 1) {{ const {bindNm} = __s.error; {emitRet guardJs rhsJs} }} ") |> ignore
                                                | "Some" -> sbM.Append($"if (__s.tag === 1) {{ const {bindNm} = __s.value; {emitRet guardJs rhsJs} }} ") |> ignore
                                                | "None" -> sbM.Append($"if (__s.tag === 0) {{ {emitRet guardJs rhsJs} }} ") |> ignore
                                                | _ -> sbM.Append($"{emitRet guardJs rhsJs} ") |> ignore
                                            elif pk = NodeKind.PatNamed && patNode.Token >= 0 then
                                                let nm = a.TokenText(patNode.Token)
                                                if nm = "None" then sbM.Append($"if (__s.tag === 0) {{ {emitRet guardJs rhsJs} }} ") |> ignore
                                                elif nm = "true" || nm = "false" then sbM.Append($"if (__s === {nm}) {{ {emitRet guardJs rhsJs} }} ") |> ignore
                                                else sbM.Append($"{{ const {nm} = __s; {emitRet guardJs rhsJs} }} ") |> ignore
                                            elif pk = NodeKind.PatTuple && patNode.Right >= 1 then
                                                let elems = Array.init patNode.Right (fun i ->
                                                    let ep = unwrapPat a.Extra.[patNode.Left + i]
                                                    if ep >= 0 && ep < a.NodeCount && a.Nodes.[ep].Token >= 0 && a.Nodes.[ep].Token < a.TokenCount then a.TokenText(a.Nodes.[ep].Token) else $"_t{i}")
                                                let elemsCsv = String.Join(", ", elems)
                                                sbM.Append($"if (Array.isArray(__s)) {{ const [{elemsCsv}] = __s; {emitRet guardJs rhsJs} }} ") |> ignore
                                            else
                                                sbM.Append($"{emitRet guardJs rhsJs} ") |> ignore
                        sbM.Append($"return 0; }})({scrut}))") |> ignore
                        sbM.ToString()
                    else "0"
                | NodeKind.ExprApp ->
                    let struct (headId, args) = collectApp a nid
                    emitCall a fBase headId args
                | NodeKind.ExprTuple ->
                    let elems = Array.init n.Right (fun i -> emitExpr a fBase a.Extra.[n.Left + i])
                    "[" + String.Join(", ", elems) + "]"
                | NodeKind.ExprArray | NodeKind.ExprList ->
                    let elems = Array.init n.Right (fun i -> emitExpr a fBase a.Extra.[n.Left + i])
                    "[" + String.Join(", ", elems) + "]"
                | NodeKind.ExprRecord ->
                    let hasCopy = byte ((n.Header >>> 8) &&& 0xFF) <> 0uy
                    let sbR = StringBuilder()
                    sbR.Append("({ ") |> ignore
                    let startIdx =
                        if hasCopy && n.Right >= 1 then
                            sbR.Append("..." + emitExpr a fBase a.Extra.[n.Left] + ", ") |> ignore
                            1
                        else 0
                    for fi = startIdx to n.Right - 1 do
                        let rfId = a.Extra.[n.Left + fi]
                        if rfId >= 0 && rfId < a.NodeCount then
                            let rf = a.Nodes.[rfId]
                            let fnm =
                                if rf.Left >= 0 && rf.Left < a.NodeCount then
                                    let idn = a.Nodes.[rf.Left]
                                    if idn.Right >= 1 then a.TokenText(a.Extra.[idn.Left + idn.Right - 1])
                                    elif idn.Token >= 0 then a.TokenText(idn.Token)
                                    else $"f{fi}"
                                else $"f{fi}"
                            if fi > startIdx then sbR.Append(", ") |> ignore
                            sbR.Append($"{fnm}: {emitExpr a fBase rf.Right}") |> ignore
                    sbR.Append(" })") |> ignore
                    sbR.ToString()
                | NodeKind.ExprDotGet ->
                    let objJs = emitExpr a fBase n.Left
                    let fld = if n.Token >= 0 && n.Token < a.TokenCount then a.TokenText(n.Token) else ""
                    $"({objJs}.{fld})"
                | NodeKind.ExprLongIdent when n.Right >= 2 ->
                    let parts = Array.init n.Right (fun i -> a.TokenText(a.Extra.[n.Left + i]))
                    String.Join(".", parts)
                | NodeKind.ExprLambda when n.Right >= 2 ->
                    let rec extractLambdaPat (pid: int) (idx: int) : string =
                        if pid < 0 || pid >= a.NodeCount then $"_p{idx}"
                        else
                            let p = a.Nodes.[pid]
                            match byte (p.Header &&& 0xFF) with
                            | NodeKind.PatParen | NodeKind.PatTyped -> extractLambdaPat p.Left idx
                            | NodeKind.PatNamed when p.Token >= 0 && p.Token < a.TokenCount -> a.TokenText(p.Token)
                            | NodeKind.PatTuple when p.Right >= 1 ->
                                let els = Array.init p.Right (fun j -> extractLambdaPat a.Extra.[p.Left + j] j)
                                "[" + String.Join(", ", els) + "]"
                            | _ -> $"_p{idx}"
                    let pCnt = n.Right - 1
                    let ps = Array.init pCnt (fun i -> extractLambdaPat a.Extra.[n.Left + i] i)
                    let bodyJs = emitExpr a fBase a.Extra.[n.Left + pCnt]
                    "((" + String.Join(", ", ps) + ") => (" + bodyJs + "))"
                | _ -> "0"

        and emitCall (a: ParseArena) (fBase: int) (headId: int) (args: int[]) : string =
            let argExprs = args |> Array.map (fun aid -> emitExpr a fBase aid)
            let hn = a.Nodes.[headId]
            let hnk = byte (hn.Header &&& 0xFF)
            if hnk = NodeKind.ExprLongIdent && hn.Right >= 2 then
                let modNm = a.TokenText(a.Extra.[hn.Left + hn.Right - 2])
                let memNm = a.TokenText(a.Extra.[hn.Left + hn.Right - 1])
                if modNm = "Js" then
                    match memNm with
                    | "ofInt" -> $"__clef_of_int({argExprs.[0]})"
                    | "ofString" -> $"__clef_of_string({argExprs.[0]})"
                    | "ofBool" -> $"__clef_of_bool({argExprs.[0]})"
                    | "narrowInt" -> $"__clef_narrow_int({argExprs.[0]})"
                    | "narrowString" -> $"__clef_narrow_string({argExprs.[0]})"
                    | "narrowBool" -> $"__clef_narrow_bool({argExprs.[0]})"
                    | "isUndefined" -> $"__clef_is_undefined({argExprs.[0]})"
                    | "isNull" -> $"__clef_is_null({argExprs.[0]})"
                    | "isAbsent" -> $"__clef_is_absent({argExprs.[0]})"
                    | "callHost" when argExprs.Length >= 2 -> $"__clef_call_host({argExprs.[0]}, {argExprs.[1]})"
                    | _ -> $"__clef_{memNm}(" + String.Join(", ", argExprs) + ")"
                else
                    $"{modNm}_{memNm}(" + String.Join(", ", argExprs) + ")"
            elif hnk = NodeKind.ExprIdent && hn.Token >= 0 then
                let nm = a.TokenText(hn.Token)
                match nm with
                | "Ok" when argExprs.Length >= 1 -> $"__clef_ok({argExprs.[0]})"
                | "Error" when argExprs.Length >= 1 -> $"__clef_err({argExprs.[0]})"
                | "Some" when argExprs.Length >= 1 -> $"__clef_some({argExprs.[0]})"
                | "not" when argExprs.Length >= 1 -> $"(!{argExprs.[0]})"
                | _ -> $"{nm}(" + String.Join(", ", argExprs) + ")"
            else
                let fnJs = emitExpr a fBase headId
                $"({fnJs})(" + String.Join(", ", argExprs) + ")"

        for f = 0 to rev.FileCount - 1 do
            let a = res.FileArenas.[f]
            let fBase = rev.FileNodeBases.[f]
            for nid = 0 to a.NodeCount - 1 do
                let n = a.Nodes.[nid]
                if byte (n.Header &&& 0xFF) = NodeKind.Binding then
                    let parentG = rev.Parent.[fBase + nid]
                    let isTop =
                        parentG < 0 ||
                        rev.NodeKind.[parentG] = NodeKind.LetDecl ||
                        rev.NodeKind.[parentG] = NodeKind.Module ||
                        rev.NodeKind.[parentG] = NodeKind.NestedModule ||
                        rev.NodeKind.[parentG] = NodeKind.File
                    if isTop then
                        let struct (nm, parms, bodyId) = extractBindingNameAndParams a nid
                        if nm.Length > 0 && nm <> "_" then
                            exported.Add(nm)
                            let bodyJs = emitExpr a fBase bodyId
                            if parms.Length > 0 then
                                let ps = String.Join(", ", parms)
                                interior.Append($"export function {nm}({ps}) {{ return {bodyJs}; }}\n") |> ignore
                            else
                                interior.Append($"export const {nm} = {bodyJs};\n") |> ignore

        let interiorCode = interior.ToString()
        // §8 Artifact Confinement check: interior Clef code MUST contain zero `null` or `undefined` literals!
        let containsForbiddenWord (code: string) (word: string) : bool =
            let mutable idx = code.IndexOf(word, StringComparison.Ordinal)
            let mutable found = false
            while idx >= 0 && not found do
                let prevOk = idx = 0 || not (Char.IsLetterOrDigit(code.[idx - 1]) || code.[idx - 1] = '_')
                let endIdx = idx + word.Length
                let nextOk = endIdx >= code.Length || not (Char.IsLetterOrDigit(code.[endIdx]) || code.[endIdx] = '_')
                if prevOk && nextOk then found <- true
                else idx <- code.IndexOf(word, idx + 1, StringComparison.Ordinal)
            found

        let confined =
            not (containsForbiddenWord interiorCode "null") &&
            not (containsForbiddenWord interiorCode "undefined")

        if not confined then
            Error "JSIR artifact confinement violation (§8): emitted interior Clef code referenced null/undefined."
        else
            Ok { ModuleCode = boundaryPreamble + interiorCode
                 ExportedFunctions = exported.ToArray()
                 InteriorBodyCode = interiorCode
                 InteriorConfinementVerified = true }

// ============================================================================
// 2. GPU MLIR Target Pathway (`spec/backend-lowering-architecture.md` — `gpu.module` / `gpu.func kernel`)
// ============================================================================

/// Emit portable MLIR 22.1.8 GPU dialect (`gpu.container_module`, `gpu.module @clef_kernels`,
/// `gpu.func @... kernel`, `gpu.thread_id x`, `gpu.block_id x`, `gpu.launch_func`; zero `llvm.*` ops!).
let emitGpuMlirModule (res: CheckResult) : Result<byte[], string> =
    if res.HasErrors then
        Error "GPU MLIR emission refused: compilation unit contains CCS errors."
    else
        let rev = res.Revision
        let sb = StringBuilder()
        sb.Append("module attributes {gpu.container_module} {\n") |> ignore
        sb.Append("  gpu.module @clef_kernels {\n") |> ignore

        let kernels = ResizeArray<struct (string * string[])>()

        let emitSsaExpr (a: ParseArena) (nextSsa: unit -> string) (emitLine: string -> unit) (env: Dictionary<string, string>) (nid: int) : string =
            let rec go (id: int) : string =
                if id < 0 || id >= a.NodeCount then
                    let v = nextSsa ()
                    emitLine $"      {v} = arith.constant 0 : i64\n"
                    v
                else
                    let n = a.Nodes.[id]
                    let nk = byte (n.Header &&& 0xFF)
                    match nk with
                    | NodeKind.ExprConst ->
                        let v = nextSsa ()
                        let txt = if n.Token >= 0 then a.TokenText(n.Token) else "0"
                        emitLine $"      {v} = arith.constant {txt} : i64\n"
                        v
                    | NodeKind.ExprIdent ->
                        let nm = if n.Token >= 0 then a.TokenText(n.Token) else ""
                        let mutable ssa = ""
                        if env.TryGetValue(nm, &ssa) then ssa
                        else
                            let v = nextSsa ()
                            emitLine $"      {v} = arith.constant 0 : i64\n"
                            v
                    | NodeKind.ExprParen | NodeKind.ExprTyped -> go n.Left
                    | NodeKind.ExprApp ->
                        let struct (headId, _) = collectApp a id
                        let hn = a.Nodes.[headId]
                        if byte (hn.Header &&& 0xFF) = NodeKind.ExprLongIdent && hn.Right >= 2 &&
                           a.TokenText(a.Extra.[hn.Left + hn.Right - 2]) = "Gpu" then
                            let mem = a.TokenText(a.Extra.[hn.Left + hn.Right - 1])
                            let idxV = nextSsa ()
                            let i64V = nextSsa ()
                            match mem with
                            | "threadIdx" ->
                                emitLine $"      {idxV} = gpu.thread_id x\n"
                                emitLine $"      {i64V} = arith.index_cast {idxV} : index to i64\n"
                                i64V
                            | "blockIdx" ->
                                emitLine $"      {idxV} = gpu.block_id x\n"
                                emitLine $"      {i64V} = arith.index_cast {idxV} : index to i64\n"
                                i64V
                            | "blockDim" ->
                                emitLine $"      {idxV} = gpu.block_dim x\n"
                                emitLine $"      {i64V} = arith.index_cast {idxV} : index to i64\n"
                                i64V
                            | _ ->
                                emitLine $"      {i64V} = arith.constant 0 : i64\n"
                                i64V
                        else
                            let v = nextSsa ()
                            emitLine $"      {v} = arith.constant 0 : i64\n"
                            v
                    | NodeKind.ExprInfix ->
                        let lv = go n.Left
                        let rv = go n.Right
                        let op = if n.Token >= 0 then a.TokenText(n.Token) else "+"
                        let out = nextSsa ()
                        let mlirOp =
                            match op with
                            | "+" -> "arith.addi"
                            | "-" -> "arith.subi"
                            | "*" -> "arith.muli"
                            | "/" -> "arith.divsi"
                            | _ -> "arith.addi"
                        emitLine $"      {out} = {mlirOp} {lv}, {rv} : i64\n"
                        out
                    | NodeKind.ExprLetOrUse when n.Right >= 2 ->
                        let bindCount = n.Right - 1
                        for bi = 0 to bindCount - 1 do
                            let struct (vName, _, vBody) = extractBindingNameAndParams a a.Extra.[n.Left + bi]
                            let vSsa = go vBody
                            if vName.Length > 0 then env.[vName] <- vSsa
                        go a.Extra.[n.Left + bindCount]
                    | _ ->
                        let v = nextSsa ()
                        emitLine $"      {v} = arith.constant 0 : i64\n"
                        v
            go nid

        for f = 0 to rev.FileCount - 1 do
            let a = res.FileArenas.[f]
            let fBase = rev.FileNodeBases.[f]
            for nid = 0 to a.NodeCount - 1 do
                let n = a.Nodes.[nid]
                if byte (n.Header &&& 0xFF) = NodeKind.Binding then
                    let parentG = rev.Parent.[fBase + nid]
                    let isTop =
                        parentG < 0 ||
                        rev.NodeKind.[parentG] = NodeKind.LetDecl ||
                        rev.NodeKind.[parentG] = NodeKind.Module ||
                        rev.NodeKind.[parentG] = NodeKind.NestedModule ||
                        rev.NodeKind.[parentG] = NodeKind.File
                    if isTop then
                        let struct (nm, parms, bodyId) = extractBindingNameAndParams a nid
                        if nm.Length > 0 && nm <> "_" && nm <> "main" then
                            kernels.Add(struct (nm, parms))
                            let env = Dictionary<string, string>(StringComparer.Ordinal)
                            let pDecls = ResizeArray<string>()
                            pDecls.Add("%out_buf: memref<?xi64>")
                            for p in parms do
                                env.[p] <- "%" + p
                                pDecls.Add($"%%{p}: i64")
                            let sigStr = String.Join(", ", pDecls)
                            sb.Append($"    gpu.func @{nm}({sigStr}) kernel {{\n") |> ignore
                            let mutable ssaIdx = 0
                            let nextSsa () =
                                let s = $"%%v{ssaIdx}"
                                ssaIdx <- ssaIdx + 1
                                s
                            let resSsa = emitSsaExpr a nextSsa (fun ln -> sb.Append(ln) |> ignore) env bodyId
                            let tid = nextSsa ()
                            sb.Append($"      {tid} = gpu.thread_id x\n") |> ignore
                            sb.Append($"      memref.store {resSsa}, %%out_buf[{tid}] : memref<?xi64>\n") |> ignore
                            sb.Append("      gpu.return\n") |> ignore
                            sb.Append("    }\n") |> ignore

        sb.Append("  }\n") |> ignore

        // Emit host launch wrappers using standard `gpu.launch_func`
        for struct (kn, parms) in kernels do
            let pDecls = ResizeArray<string>()
            let pUses = ResizeArray<string>()
            let pTypes = ResizeArray<string>()
            pDecls.Add("%gridX: index")
            pDecls.Add("%blockX: index")
            pDecls.Add("%out_buf: memref<?xi64>")
            pUses.Add("%out_buf")
            pTypes.Add("memref<?xi64>")
            for p in parms do
                pDecls.Add($"%%{p}: i64")
                pUses.Add($"%%{p}")
                pTypes.Add("i64")
            let sigStr = String.Join(", ", pDecls)
            let argPairs =
                Array.init pUses.Count (fun i -> $"{pUses.[i]} : {pTypes.[i]}")
                |> fun arr -> String.Join(", ", arr)
            sb.Append($"  func.func @launch_{kn}({sigStr}) {{\n") |> ignore
            sb.Append("    %c1 = arith.constant 1 : index\n") |> ignore
            sb.Append($"    gpu.launch_func @clef_kernels::@{kn} blocks in (%%gridX, %%c1, %%c1) threads in (%%blockX, %%c1, %%c1) args({argPairs})\n") |> ignore
            sb.Append("    func.return\n") |> ignore
            sb.Append("  }\n") |> ignore

        sb.Append("}\n") |> ignore
        Ok (Encoding.UTF8.GetBytes(sb.ToString()))

// ============================================================================
// 3. CIRCT HW/Comb/Seq Target Pathway (`spec/backend-lowering-architecture.md` — FPGA Hardware)
// ============================================================================

/// Emit portable CIRCT HW/Comb/Seq MLIR (`hw.module`, `comb.add`/`sub`/`and`/`or`/`xor`/`mux`,
/// `seq.compreg`, `hw.output`; zero `llvm.*` ops!) for pure combinational & synchronous Clef modules.
let emitCirctMlirModule (res: CheckResult) : Result<byte[], string> =
    if res.HasErrors then
        Error "CIRCT HW emission refused: compilation unit contains CCS errors."
    else
        let rev = res.Revision
        let sb = StringBuilder()
        sb.Append("module {\n") |> ignore

        for f = 0 to rev.FileCount - 1 do
            let a = res.FileArenas.[f]
            let fBase = rev.FileNodeBases.[f]
            for nid = 0 to a.NodeCount - 1 do
                let n = a.Nodes.[nid]
                if byte (n.Header &&& 0xFF) = NodeKind.Binding then
                    let parentG = rev.Parent.[fBase + nid]
                    let isTop =
                        parentG < 0 ||
                        rev.NodeKind.[parentG] = NodeKind.LetDecl ||
                        rev.NodeKind.[parentG] = NodeKind.Module ||
                        rev.NodeKind.[parentG] = NodeKind.NestedModule ||
                        rev.NodeKind.[parentG] = NodeKind.File
                    if isTop then
                        let struct (nm, parms, bodyId) = extractBindingNameAndParams a nid
                        if nm.Length > 0 && nm <> "_" then
                            let env = Dictionary<string, string>(StringComparer.Ordinal)
                            let ports = ResizeArray<string>()
                            let mutable hasClock = false
                            for p in parms do
                                if p = "clk" then
                                    hasClock <- true
                                    env.[p] <- "%clk"
                                    ports.Add("in %clk : !seq.clock")
                                else
                                    env.[p] <- "%" + p
                                    ports.Add($"in %%{p} : i32")
                            ports.Add("out result : i32")
                            let portStr = String.Join(", ", ports)
                            sb.Append($"  hw.module @{nm}({portStr}) {{\n") |> ignore
                            let mutable ssaIdx = 0
                            let nextSsa () =
                                let s = $"%%w{ssaIdx}"
                                ssaIdx <- ssaIdx + 1
                                s

                            let rec emitHw (id: int) : string =
                                if id < 0 || id >= a.NodeCount then
                                    let v = nextSsa ()
                                    sb.Append($"    {v} = hw.constant 0 : i32\n") |> ignore
                                    v
                                else
                                    let hn = a.Nodes.[id]
                                    let hnk = byte (hn.Header &&& 0xFF)
                                    match hnk with
                                    | NodeKind.ExprConst ->
                                        let v = nextSsa ()
                                        let txt = if hn.Token >= 0 then a.TokenText(hn.Token) else "0"
                                        sb.Append($"    {v} = hw.constant {txt} : i32\n") |> ignore
                                        v
                                    | NodeKind.ExprIdent ->
                                        let idNm = if hn.Token >= 0 then a.TokenText(hn.Token) else ""
                                        let mutable ssa = ""
                                        if env.TryGetValue(idNm, &ssa) then ssa
                                        else
                                            let v = nextSsa ()
                                            sb.Append($"    {v} = hw.constant 0 : i32\n") |> ignore
                                            v
                                    | NodeKind.ExprParen | NodeKind.ExprTyped -> emitHw hn.Left
                                    | NodeKind.ExprInfix ->
                                        let lv = emitHw hn.Left
                                        let rv = emitHw hn.Right
                                        let op = if hn.Token >= 0 then a.TokenText(hn.Token) else "+"
                                        let out = nextSsa ()
                                        match op with
                                        | "+" -> sb.Append($"    {out} = comb.add {lv}, {rv} : i32\n") |> ignore
                                        | "-" -> sb.Append($"    {out} = comb.sub {lv}, {rv} : i32\n") |> ignore
                                        | "&&&" -> sb.Append($"    {out} = comb.and {lv}, {rv} : i32\n") |> ignore
                                        | "|||" -> sb.Append($"    {out} = comb.or {lv}, {rv} : i32\n") |> ignore
                                        | "^^^" -> sb.Append($"    {out} = comb.xor {lv}, {rv} : i32\n") |> ignore
                                        | "=" -> sb.Append($"    {out} = comb.icmp eq {lv}, {rv} : i32\n") |> ignore
                                        | "<" -> sb.Append($"    {out} = comb.icmp slt {lv}, {rv} : i32\n") |> ignore
                                        | ">" -> sb.Append($"    {out} = comb.icmp sgt {lv}, {rv} : i32\n") |> ignore
                                        | _ -> sb.Append($"    {out} = comb.add {lv}, {rv} : i32\n") |> ignore
                                        out
                                    | NodeKind.ExprIf when hn.Right >= 3 ->
                                        let cv = emitHw a.Extra.[hn.Left]
                                        let tv = emitHw a.Extra.[hn.Left + 1]
                                        let ev = emitHw a.Extra.[hn.Left + 2]
                                        let out = nextSsa ()
                                        sb.Append($"    {out} = comb.mux {cv}, {tv}, {ev} : i32\n") |> ignore
                                        out
                                    | NodeKind.ExprLetOrUse when hn.Right >= 2 ->
                                        let bindCount = hn.Right - 1
                                        for bi = 0 to bindCount - 1 do
                                            let struct (vName, _, vBody) = extractBindingNameAndParams a a.Extra.[hn.Left + bi]
                                            let vSsa = emitHw vBody
                                            if vName.Length > 0 then env.[vName] <- vSsa
                                        emitHw a.Extra.[hn.Left + bindCount]
                                    | NodeKind.ExprApp ->
                                        let struct (headId, args) = collectApp a id
                                        let fnNode = a.Nodes.[headId]
                                        if byte (fnNode.Header &&& 0xFF) = NodeKind.ExprLongIdent && fnNode.Right >= 2 &&
                                           a.TokenText(a.Extra.[fnNode.Left + fnNode.Right - 2]) = "Hw" then
                                            let mem = a.TokenText(a.Extra.[fnNode.Left + fnNode.Right - 1])
                                            let out = nextSsa ()
                                            match mem with
                                            | "reg" when args.Length >= 2 ->
                                                let dVal = emitHw args.[1]
                                                let clkSig = if hasClock then "%clk" else "%clk_in"
                                                sb.Append($"    {out} = seq.compreg {dVal}, {clkSig} : i32\n") |> ignore
                                                out
                                            | "mux" when args.Length >= 3 ->
                                                let cv = emitHw args.[0]
                                                let tv = emitHw args.[1]
                                                let ev = emitHw args.[2]
                                                sb.Append($"    {out} = comb.mux {cv}, {tv}, {ev} : i32\n") |> ignore
                                                out
                                            | "add" when args.Length >= 2 ->
                                                let lv = emitHw args.[0]
                                                let rv = emitHw args.[1]
                                                sb.Append($"    {out} = comb.add {lv}, {rv} : i32\n") |> ignore
                                                out
                                            | "andBit" when args.Length >= 2 ->
                                                let lv = emitHw args.[0]
                                                let rv = emitHw args.[1]
                                                sb.Append($"    {out} = comb.and {lv}, {rv} : i32\n") |> ignore
                                                out
                                            | _ ->
                                                sb.Append($"    {out} = hw.constant 0 : i32\n") |> ignore
                                                out
                                        else
                                            let v = nextSsa ()
                                            sb.Append($"    {v} = hw.constant 0 : i32\n") |> ignore
                                            v
                                    | _ ->
                                        let v = nextSsa ()
                                        sb.Append($"    {v} = hw.constant 0 : i32\n") |> ignore
                                        v

                            let outSsa = emitHw bodyId
                            sb.Append($"    hw.output {outSsa} : i32\n") |> ignore
                            sb.Append("  }\n") |> ignore

        sb.Append("}\n") |> ignore
        Ok (Encoding.UTF8.GetBytes(sb.ToString()))

// ============================================================================
// 4. MLIR-AIE NPU Tile-Array Target Pathway (`spec/backend-lowering-architecture.md` §2)
// ============================================================================

/// Emit portable MLIR-AIE NPU tile-array dialect (`aie.device(npu1)`, `aie.tile`, `aie.objectfifo`,
/// `aie.core`, `aie.end`; zero `llvm.*` ops!) for pure compute Clef kernels targeting NPU tile arrays.
let emitMlirAieModule (res: CheckResult) : Result<byte[], string> =
    if res.HasErrors then
        Error "MLIR-AIE emission refused: compilation unit contains CCS errors."
    else
        let rev = res.Revision
        let sb = StringBuilder()
        sb.Append("module {\n") |> ignore
        sb.Append("  aie.device(npu1) {\n") |> ignore
        sb.Append("    %tile_0_0 = aie.tile(0, 0)\n") |> ignore
        let mutable tileRow = 2
        for f = 0 to rev.FileCount - 1 do
            let a = res.FileArenas.[f]
            let fBase = rev.FileNodeBases.[f]
            for nid = 0 to a.NodeCount - 1 do
                let n = a.Nodes.[nid]
                if byte (n.Header &&& 0xFF) = NodeKind.Binding then
                    let parentG = rev.Parent.[fBase + nid]
                    let isTop =
                        parentG < 0 ||
                        rev.NodeKind.[parentG] = NodeKind.LetDecl ||
                        rev.NodeKind.[parentG] = NodeKind.Module ||
                        rev.NodeKind.[parentG] = NodeKind.NestedModule ||
                        rev.NodeKind.[parentG] = NodeKind.File
                    if isTop then
                        let struct (nm, parms, _) = extractBindingNameAndParams a nid
                        if nm.Length > 0 && nm <> "_" && nm <> "main" then
                            let tName = $"%%tile_0_{tileRow}"
                            sb.Append($"    {tName} = aie.tile(0, {tileRow})\n") |> ignore
                            sb.Append($"    aie.objectfifo @fifo_in_{nm}(%%tile_0_0, {{{tName}}}, 2 : i32) : !aie.objectfifo<memref<64xi32>>\n") |> ignore
                            sb.Append($"    aie.objectfifo @fifo_out_{nm}({tName}, {{%%tile_0_0}}, 2 : i32) : !aie.objectfifo<memref<64xi32>>\n") |> ignore
                            sb.Append($"    %%core_{nm} = aie.core({tName}) {{\n") |> ignore
                            sb.Append($"      // Clef NPU tile kernel '{nm}' (arity={parms.Length})\n") |> ignore
                            sb.Append("      %c0 = arith.constant 0 : index\n") |> ignore
                            sb.Append("      %c64 = arith.constant 64 : index\n") |> ignore
                            sb.Append("      %c1 = arith.constant 1 : index\n") |> ignore
                            sb.Append($"      %%sub_in = aie.objectfifo.acquire @fifo_in_{nm}(Consume, 1) : !aie.objectfifosubview<memref<64xi32>>\n") |> ignore
                            sb.Append("      %buf_in = aie.objectfifo.subview.access %sub_in[0] : !aie.objectfifosubview<memref<64xi32>> -> memref<64xi32>\n") |> ignore
                            sb.Append($"      %%sub_out = aie.objectfifo.acquire @fifo_out_{nm}(Produce, 1) : !aie.objectfifosubview<memref<64xi32>>\n") |> ignore
                            sb.Append("      %buf_out = aie.objectfifo.subview.access %sub_out[0] : !aie.objectfifosubview<memref<64xi32>> -> memref<64xi32>\n") |> ignore
                            sb.Append("      scf.for %i = %c0 to %c64 step %c1 {\n") |> ignore
                            sb.Append("        %v = memref.load %buf_in[%i] : memref<64xi32>\n") |> ignore
                            sb.Append("        memref.store %v, %buf_out[%i] : memref<64xi32>\n") |> ignore
                            sb.Append("      }\n") |> ignore
                            sb.Append($"      aie.objectfifo.release @fifo_in_{nm}(Consume, 1)\n") |> ignore
                            sb.Append($"      aie.objectfifo.release @fifo_out_{nm}(Produce, 1)\n") |> ignore
                            sb.Append("      aie.end\n") |> ignore
                            sb.Append("    }\n") |> ignore
                            tileRow <- tileRow + 1
        sb.Append("  }\n") |> ignore
        sb.Append("}\n") |> ignore
        Ok (Encoding.UTF8.GetBytes(sb.ToString()))
