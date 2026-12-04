module Fidelity.PHG.Mlir.MlirByteWriter

open System
open System.Buffers.Text
open System.Runtime.CompilerServices
open Fidelity.PHG.PhgTypeStore
open Fidelity.PHG.PhgPhysicalStores
open ClefCompilerService.CompilerTypes

/// Zero-allocation, workspace-pooled streaming UTF-8 MLIR 22.1.8 text writer.
/// Emits portable MLIR (`builtin.module`, `func`, `arith`, `scf`, `cf`, `memref`, `index`)
/// directly into a contiguous `byte[]` buffer — zero `sprintf`, zero `StringBuilder`, zero `MLIROp` heap lists!
[<Sealed>]
type MlirByteWriter(?initialBytes: int) =
    let mutable buf = GC.AllocateUninitializedArray<byte>(max 4096 (defaultArg initialBytes 16384))
    let mutable pos = 0

    member _.Buffer = buf
    member _.Length = pos
    member _.Reset() = pos <- 0

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.AsSpan() : ReadOnlySpan<byte> = ReadOnlySpan<byte>(buf, 0, pos)

    member _.ToExactBytes() : byte[] =
        let dst = GC.AllocateUninitializedArray<byte> pos
        if pos > 0 then Buffer.BlockCopy(buf, 0, dst, 0, pos)
        dst

    [<MethodImpl(MethodImplOptions.NoInlining)>]
    member private _.Grow(extra: int) =
        let mutable cap = max (pos + extra) (buf.Length * 2)
        let next = GC.AllocateUninitializedArray<byte> cap
        if pos > 0 then Buffer.BlockCopy(buf, 0, next, 0, pos)
        buf <- next

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.Ensure(extra: int) =
        if pos + extra > buf.Length then this.Grow(extra)

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.WriteByte(b: byte) =
        this.Ensure(1)
        buf.[pos] <- b
        pos <- pos + 1

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.WriteAscii(lit: string) =
        let n = lit.Length
        this.Ensure(n)
        if n >= 8 then
            let mutable written = 0
            System.Text.Ascii.FromUtf16(lit.AsSpan(), Span<byte>(buf, pos, n), &written) |> ignore
        else
            let b = buf
            let p = pos
            for i = 0 to n - 1 do
                b.[p + i] <- byte lit.[i]
        pos <- pos + n

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.WriteSpan(s: ReadOnlySpan<byte>) =
        let n = s.Length
        if n > 0 then
            this.Ensure(n)
            s.CopyTo(Span<byte>(buf, pos, n))
            pos <- pos + n

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.WriteIndent(level: int) =
        let n = level * 2
        if n > 0 then
            this.Ensure(n)
            Span<byte>(buf, pos, n).Fill(' 'B)
            pos <- pos + n

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.WriteInt(v: int) =
        this.Ensure(12)
        if uint32 v < 10u then
            buf.[pos] <- byte (48 + v)
            pos <- pos + 1
        elif uint32 v < 100u then
            buf.[pos] <- byte (48 + v / 10)
            buf.[pos + 1] <- byte (48 + v % 10)
            pos <- pos + 2
        elif uint32 v < 1000u then
            let q = v / 10
            buf.[pos] <- byte (48 + q / 10)
            buf.[pos + 1] <- byte (48 + q % 10)
            buf.[pos + 2] <- byte (48 + v % 10)
            pos <- pos + 3
        elif uint32 v < 10000u then
            let q1 = v / 10
            let q2 = q1 / 10
            buf.[pos] <- byte (48 + q2 / 10)
            buf.[pos + 1] <- byte (48 + q2 % 10)
            buf.[pos + 2] <- byte (48 + q1 % 10)
            buf.[pos + 3] <- byte (48 + v % 10)
            pos <- pos + 4
        else
            let mutable written = 0
            if Utf8Formatter.TryFormat(v, Span<byte>(buf, pos, buf.Length - pos), &written) then
                pos <- pos + written

    member this.WriteInt64(v: int64) =
        if v >= 0L && v < 10000L then
            this.WriteInt(int v)
        else
            this.Ensure(24)
            let mutable written = 0
            if Utf8Formatter.TryFormat(v, Span<byte>(buf, pos, buf.Length - pos), &written) then
                pos <- pos + written

    /// Write an MLIR-valid floating-point literal (always includes decimal or exponent so MLIR parses as float!).
    member this.WriteFloat64(v: float) =
        this.Ensure(32)
        let mutable written = 0
        if Double.IsNaN v || Double.IsInfinity v then
            this.WriteAscii("0.0")
        elif Utf8Formatter.TryFormat(v, Span<byte>(buf, pos, buf.Length - pos), &written, System.Buffers.StandardFormat('e', 6uy)) then
            pos <- pos + written
        else
            this.WriteAscii("0.0")

    /// Write an SSA identifier `%v<id>`.
    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.WriteSsa(ssaId: int) =
        this.Ensure(14)
        buf.[pos] <- '%'B
        buf.[pos + 1] <- 'v'B
        pos <- pos + 2
        this.WriteInt(ssaId)

    /// Write a valid MLIR bare symbol identifier (`[A-Za-z_][A-Za-z0-9_$.]*`), escaping apostrophes/operators.
    member this.WriteEscapedSymbol(span: ReadOnlySpan<byte>) =
        if span.Length = 0 then
            this.WriteAscii("anon")
        else
            let first = span.[0]
            let validFirst =
                (first >= 'a'B && first <= 'z'B) || (first >= 'A'B && first <= 'Z'B) || first = '_'B
            if not validFirst then this.WriteByte('_'B)
            for i = 0 to span.Length - 1 do
                let c = span.[i]
                if (c >= 'a'B && c <= 'z'B) || (c >= 'A'B && c <= 'Z'B) ||
                   (c >= '0'B && c <= '9'B) || c = '_'B || c = '.'B || c = '$'B then
                    this.WriteByte(c)
                elif c = '\''B then
                    this.WriteAscii("_p")
                else
                    this.WriteByte('_'B)

    /// Write canonical portable MLIR type for a `PhgTypeStore` `TypeId` using declared `PlatformProfile` widths.
    /// Zero `!llvm` dialect types are ever emitted (preserving ALEX004 portability!).
    member this.WriteMlirType(ts: PhgTypeStore, layouts: PhgLayoutStore, platform: PlatformProfile, tyId: int) =
        let r = ts.Find(tyId)
        let regBits = if platform.IsValid then platform.RegisterBits else 64
        let tk = ts.Kinds.[r]
        match tk with
        | PhgTypeKind.Bool -> this.WriteAscii("i1")
        | PhgTypeKind.Int8 | PhgTypeKind.UInt8 -> this.WriteAscii("i8")
        | PhgTypeKind.Int16 | PhgTypeKind.UInt16 -> this.WriteAscii("i16")
        | PhgTypeKind.Int32 | PhgTypeKind.UInt32 | PhgTypeKind.Char | PhgTypeKind.Unit | PhgTypeKind.Void | PhgTypeKind.Enum ->
            this.WriteAscii("i32")
        | PhgTypeKind.Int64 | PhgTypeKind.UInt64 -> this.WriteAscii("i64")
        | PhgTypeKind.Int | PhgTypeKind.UInt ->
            this.WriteByte('i'B)
            this.WriteInt(regBits)
        | PhgTypeKind.NativeInt | PhgTypeKind.UNativeInt | PhgTypeKind.CHandle | PhgTypeKind.FnPtr -> this.WriteAscii("index")
        | PhgTypeKind.Float32 -> this.WriteAscii("f32")
        | PhgTypeKind.Float64 | PhgTypeKind.Decimal -> this.WriteAscii("f64")
        | PhgTypeKind.Measure ->
            this.WriteMlirType(ts, layouts, platform, ts.Data0.[r])
        | PhgTypeKind.String | PhgTypeKind.ByteArray ->
            this.WriteAscii("memref<?xi8>")
        | PhgTypeKind.Array | PhgTypeKind.ReadOnlyView ->
            let elemTy = ts.Data0.[r]
            let ek = ts.KindOf(elemTy)
            if isNumericKind ek || ek = PhgTypeKind.Bool || ek = PhgTypeKind.Char || ek = PhgTypeKind.Unit then
                this.WriteAscii("memref<?x")
                this.WriteMlirType(ts, layouts, platform, elemTy)
                this.WriteByte('>'B)
            else
                this.WriteAscii("memref<?xi8>")
        | PhgTypeKind.ExprQuote ->
            this.WriteAscii("i32")
        | PhgTypeKind.Record | PhgTypeKind.Union | PhgTypeKind.Tuple | PhgTypeKind.Option | PhgTypeKind.Result | PhgTypeKind.List | PhgTypeKind.Seq ->
            this.WriteAscii("memref<?xi8>")
        | PhgTypeKind.ByRef | PhgTypeKind.NativePtr ->
            let inner = ts.Data0.[r]
            let ik = ts.KindOf(inner)
            if isNumericKind ik || ik = PhgTypeKind.Bool then
                this.WriteAscii("memref<")
                this.WriteMlirType(ts, layouts, platform, inner)
                this.WriteByte('>'B)
            else
                this.WriteAscii("memref<?xi8>")
        | PhgTypeKind.Fun ->
            // Portable closure/function carrier represented as byte buffer descriptor or register word
            this.WriteByte('i'B)
            this.WriteInt(regBits)
        | _ ->
            // Unresolved/polymorphic fallback uses declared platform register word
            this.WriteByte('i'B)
            this.WriteInt(regBits)

/// Enforce ALEX004 portability invariant in O(N) with zero allocations:
/// portable MLIR emitted by `PhgMlirEmitter` must contain zero `llvm.` operations or `!llvm.` types.
let verifyPortableMlir (mlir: ReadOnlySpan<byte>) : Result<unit, string> =
    let n = mlir.Length
    let mutable i = 0
    let mutable inStr = false
    let mutable inComment = false
    let mutable err : string option = None
    while i < n && err.IsNone do
        let b = mlir.[i]
        if inComment then
            if b = '\n'B then inComment <- false
            i <- i + 1
        elif inStr then
            if b = '\\'B && i + 1 < n then i <- i + 2
            elif b = '"'B then inStr <- false; i <- i + 1
            else i <- i + 1
        else
            if b = '/'B && i + 1 < n && mlir.[i + 1] = '/'B then
                inComment <- true; i <- i + 2
            elif b = '"'B then
                inStr <- true; i <- i + 1
            elif b = '!'B && i + 5 < n &&
                 mlir.[i + 1] = 'l'B && mlir.[i + 2] = 'l'B && mlir.[i + 3] = 'v'B && mlir.[i + 4] = 'm'B &&
                 (mlir.[i + 5] = '.'B || mlir.[i + 5] = '<'B) then
                err <- Some "ALEX004: Portable MLIR contains forbidden !llvm type"
            elif b = 'l'B && i + 4 < n &&
                 mlir.[i + 1] = 'l'B && mlir.[i + 2] = 'v'B && mlir.[i + 3] = 'm'B && mlir.[i + 4] = '.'B &&
                 (i = 0 || (let p = mlir.[i - 1] in not ((p >= 'a'B && p <= 'z'B) || (p >= 'A'B && p <= 'Z'B) || (p >= '0'B && p <= '9'B) || p = '_'B))) then
                err <- Some "ALEX004: Portable MLIR contains forbidden llvm.* operation"
            else
                i <- i + 1
    match err with
    | Some msg -> Error msg
    | None -> Ok ()
