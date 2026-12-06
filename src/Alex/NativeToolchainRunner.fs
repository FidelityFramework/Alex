namespace Fidelity.PHG.Mlir

open System
open System.Diagnostics
open System.IO
open System.Runtime.InteropServices
open System.Text

[<Struct>]
type NativeTools =
    { MlirOptPath: string
      MlirTranslatePath: string
      OptPath: string
      LldLinkPath: string
      LlvmCDllPath: string
      MlirCDllPath: string option
      Kernel32LibPath: string }

[<Struct>]
type NativeRunResult =
    { ExitCode: int
      Stdout: string
      Stderr: string }

module private LlvmCBridge =

    [<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
    type private VoidFn = delegate of unit -> unit

    [<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
    type private ContextCreateFn = delegate of unit -> nativeint

    [<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
    type private DisposePtrFn = delegate of nativeint -> unit

    [<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
    type private CreateMemBufCopyFn = delegate of nativeint * unativeint * nativeint -> nativeint

    [<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
    type private ParseIRFn = delegate of nativeint * nativeint * byref<nativeint> * byref<nativeint> -> int

    [<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
    type private GetTargetFromTripleFn = delegate of nativeint * byref<nativeint> * byref<nativeint> -> int

    [<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
    type private CreateTargetMachineFn = delegate of nativeint * nativeint * nativeint * nativeint * int * int * int -> nativeint

    [<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
    type private SetTargetFn = delegate of nativeint * nativeint -> unit

    [<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
    type private EmitToFileFn = delegate of nativeint * nativeint * nativeint * int * byref<nativeint> -> int

    let private syncObj = obj ()
    let mutable private loadedHandle = nativeint 0
    let mutable private x86Initialized = false
    let mutable private armInitialized = false
    let mutable private ctxCreateFn : ContextCreateFn = Unchecked.defaultof<_>
    let mutable private ctxDisposeFn : DisposePtrFn = Unchecked.defaultof<_>
    let mutable private modDisposeFn : DisposePtrFn = Unchecked.defaultof<_>
    let mutable private tmDisposeFn : DisposePtrFn = Unchecked.defaultof<_>
    let mutable private msgDisposeFn : DisposePtrFn = Unchecked.defaultof<_>
    let mutable private createBufFn : CreateMemBufCopyFn = Unchecked.defaultof<_>
    let mutable private parseIRFn : ParseIRFn = Unchecked.defaultof<_>
    let mutable private getTargetFn : GetTargetFromTripleFn = Unchecked.defaultof<_>
    let mutable private createTmFn : CreateTargetMachineFn = Unchecked.defaultof<_>
    let mutable private setTargetFn : SetTargetFn = Unchecked.defaultof<_>
    let mutable private emitFileFn : EmitToFileFn = Unchecked.defaultof<_>

    let private callVoid (h: nativeint) (name: string) =
        let fp = NativeLibrary.GetExport(h, name)
        let fn = Marshal.GetDelegateForFunctionPointer<VoidFn>(fp)
        fn.Invoke()

    let private getFn<'T> (h: nativeint) (name: string) =
        Marshal.GetDelegateForFunctionPointer<'T>(NativeLibrary.GetExport(h, name))

    let private ensureLoaded (dllPath: string) (needArm: bool) : nativeint =
        lock syncObj (fun () ->
            if loadedHandle = nativeint 0 then
                loadedHandle <- NativeLibrary.Load(dllPath)
                ctxCreateFn <- getFn<ContextCreateFn> loadedHandle "LLVMContextCreate"
                ctxDisposeFn <- getFn<DisposePtrFn> loadedHandle "LLVMContextDispose"
                modDisposeFn <- getFn<DisposePtrFn> loadedHandle "LLVMDisposeModule"
                tmDisposeFn <- getFn<DisposePtrFn> loadedHandle "LLVMDisposeTargetMachine"
                msgDisposeFn <- getFn<DisposePtrFn> loadedHandle "LLVMDisposeMessage"
                createBufFn <- getFn<CreateMemBufCopyFn> loadedHandle "LLVMCreateMemoryBufferWithMemoryRangeCopy"
                parseIRFn <- getFn<ParseIRFn> loadedHandle "LLVMParseIRInContext"
                getTargetFn <- getFn<GetTargetFromTripleFn> loadedHandle "LLVMGetTargetFromTriple"
                createTmFn <- getFn<CreateTargetMachineFn> loadedHandle "LLVMCreateTargetMachine"
                setTargetFn <- getFn<SetTargetFn> loadedHandle "LLVMSetTarget"
                emitFileFn <- getFn<EmitToFileFn> loadedHandle "LLVMTargetMachineEmitToFile"
            if not x86Initialized then
                callVoid loadedHandle "LLVMInitializeX86TargetInfo"
                callVoid loadedHandle "LLVMInitializeX86Target"
                callVoid loadedHandle "LLVMInitializeX86TargetMC"
                callVoid loadedHandle "LLVMInitializeX86AsmPrinter"
                callVoid loadedHandle "LLVMInitializeX86AsmParser"
                x86Initialized <- true
            if needArm && not armInitialized then
                callVoid loadedHandle "LLVMInitializeARMTargetInfo"
                callVoid loadedHandle "LLVMInitializeARMTarget"
                callVoid loadedHandle "LLVMInitializeARMTargetMC"
                callVoid loadedHandle "LLVMInitializeARMAsmPrinter"
                armInitialized <- true
            loadedHandle)

    let preload (dllPath: string) : unit =
        ensureLoaded dllPath false |> ignore

    let emitObjectFile (dllPath: string) (llvmIr: string) (triple: string) (cpu: string) (objPath: string) : Result<unit, string> =
        try
            let isArm = triple.StartsWith("thumb", StringComparison.OrdinalIgnoreCase) || triple.StartsWith("arm", StringComparison.OrdinalIgnoreCase)
            let _ = ensureLoaded dllPath isArm
            let ctxCreate = ctxCreateFn
            let ctxDispose = ctxDisposeFn
            let modDispose = modDisposeFn
            let tmDispose = tmDisposeFn
            let msgDispose = msgDisposeFn
            let createBuf = createBufFn
            let parseIR = parseIRFn
            let getTarget = getTargetFn
            let createTm = createTmFn
            let setTarget = setTargetFn
            let emitFile = emitFileFn

            let irBytes = Encoding.UTF8.GetBytes(llvmIr)
            let bufNamePtr = Marshal.StringToCoTaskMemUTF8("phg_module.ll")
            let triplePtr = Marshal.StringToCoTaskMemUTF8(triple)
            let cpuPtr = Marshal.StringToCoTaskMemUTF8(cpu)
            let featPtr = Marshal.StringToCoTaskMemUTF8("")
            let objPathPtr = Marshal.StringToCoTaskMemUTF8(objPath)
            let irPinned = GCHandle.Alloc(irBytes, GCHandleType.Pinned)
            let ctx = ctxCreate.Invoke()
            let mutable modPtr = nativeint 0
            let mutable tmPtr = nativeint 0
            try
                let memBuf = createBuf.Invoke(irPinned.AddrOfPinnedObject(), unativeint irBytes.Length, bufNamePtr)
                let mutable errPtr = nativeint 0
                let parseRc = parseIR.Invoke(ctx, memBuf, &modPtr, &errPtr)
                if parseRc <> 0 then
                    let msg = if errPtr <> nativeint 0 then Marshal.PtrToStringUTF8(errPtr) else "LLVMParseIRInContext failed"
                    if errPtr <> nativeint 0 then msgDispose.Invoke(errPtr)
                    Error (sprintf "LLVMParseIRInContext: %s" msg)
                else
                    setTarget.Invoke(modPtr, triplePtr)
                    let mutable targetPtr = nativeint 0
                    errPtr <- nativeint 0
                    let targetRc = getTarget.Invoke(triplePtr, &targetPtr, &errPtr)
                    if targetRc <> 0 then
                        let msg = if errPtr <> nativeint 0 then Marshal.PtrToStringUTF8(errPtr) else "LLVMGetTargetFromTriple failed"
                        if errPtr <> nativeint 0 then msgDispose.Invoke(errPtr)
                        Error (sprintf "LLVMGetTargetFromTriple: %s" msg)
                    else
                        // LLVMCodeGenLevelNone=0, LLVMRelocDefault=0, LLVMCodeModelDefault=0
                        tmPtr <- createTm.Invoke(targetPtr, triplePtr, cpuPtr, featPtr, 0, 0, 0)
                        if tmPtr = nativeint 0 then
                            Error "LLVMCreateTargetMachine returned null"
                        else
                            errPtr <- nativeint 0
                            // LLVMObjectFile = 1
                            let emitRc = emitFile.Invoke(tmPtr, modPtr, objPathPtr, 1, &errPtr)
                            if emitRc <> 0 then
                                let msg = if errPtr <> nativeint 0 then Marshal.PtrToStringUTF8(errPtr) else "LLVMTargetMachineEmitToFile failed"
                                if errPtr <> nativeint 0 then msgDispose.Invoke(errPtr)
                                Error (sprintf "LLVMTargetMachineEmitToFile: %s" msg)
                            else
                                Ok ()
            finally
                if tmPtr <> nativeint 0 then tmDispose.Invoke(tmPtr)
                if modPtr <> nativeint 0 then modDispose.Invoke(modPtr)
                if ctx <> nativeint 0 then ctxDispose.Invoke(ctx)
                irPinned.Free()
                Marshal.FreeCoTaskMem(bufNamePtr)
                Marshal.FreeCoTaskMem(triplePtr)
                Marshal.FreeCoTaskMem(cpuPtr)
                Marshal.FreeCoTaskMem(featPtr)
                Marshal.FreeCoTaskMem(objPathPtr)
        with ex ->
            Error (sprintf "LLVM-C bridge exception: %s" ex.Message)

/// Optional in-process upstream MLIR-C lowering seam (`MLIR-C.dll` / `libMLIR.so`).
/// Strictly preserves single-flattening and the no-C rule: never requires a custom C/C++ shim;
/// falls back cleanly to overlapped `mlir-opt | mlir-translate` when no upstream MLIR-C library is present.
module private MlirCBridge =
    [<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
    type private LowerMlirFn =
        delegate of nativeint * int * int * byref<nativeint> * byref<int> * byref<nativeint> -> int

    [<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
    type private FreeBufFn = delegate of nativeint -> unit

    let private loadGate = obj ()
    let mutable private cachedPath = ""
    let mutable private cachedFns : (LowerMlirFn * FreeBufFn) option = None

    let private tryLoad (dllPath: string) =
        lock loadGate (fun () ->
            if cachedPath = dllPath then cachedFns
            else
                cachedPath <- dllPath
                cachedFns <- None
                let mutable lib = nativeint 0
                if NativeLibrary.TryLoad(dllPath, &lib) then
                    let mutable lowerPtr = nativeint 0
                    let mutable freePtr = nativeint 0
                    if NativeLibrary.TryGetExport(lib, "composer_mlir_lower_to_llvm_ir", &lowerPtr) &&
                       NativeLibrary.TryGetExport(lib, "composer_mlir_free_buffer", &freePtr) then
                        let lowerFn = Marshal.GetDelegateForFunctionPointer<LowerMlirFn>(lowerPtr)
                        let freeFn = Marshal.GetDelegateForFunctionPointer<FreeBufFn>(freePtr)
                        cachedFns <- Some (lowerFn, freeFn)
                cachedFns)

    let tryLowerToLlvmIr (dllPath: string) (mlirBytes: byte[]) (pointerBits: int) : Result<string, string> option =
        match tryLoad dllPath with
        | None -> None
        | Some (lowerFn, freeFn) ->
            let pinned = GCHandle.Alloc(mlirBytes, GCHandleType.Pinned)
            try
                let mutable outPtr = nativeint 0
                let mutable outLen = 0
                let mutable errPtr = nativeint 0
                let rc = lowerFn.Invoke(pinned.AddrOfPinnedObject(), mlirBytes.Length, pointerBits, &outPtr, &outLen, &errPtr)
                if rc = 0 && outPtr <> nativeint 0 && outLen > 0 then
                    try
                        let buf = GC.AllocateUninitializedArray<byte> outLen
                        Marshal.Copy(outPtr, buf, 0, outLen)
                        Some (Ok (Encoding.UTF8.GetString(buf)))
                    finally
                        freeFn.Invoke(outPtr)
                else
                    let msg =
                        if errPtr <> nativeint 0 then
                            try Marshal.PtrToStringUTF8(errPtr) |> Option.ofObj |> Option.defaultValue "MLIR-C bridge error"
                            finally freeFn.Invoke(errPtr)
                        else $"MLIR-C bridge exited {rc}"
                    Some (Error msg)
            finally
                pinned.Free()

module NativeToolchainRunner =

    let private runProcessBytes (exePath: string) (args: string) (stdinBytes: byte[]) (timeoutMs: int) : Result<byte[] * string, string> =
        try
            let psi = ProcessStartInfo(exePath, args)
            psi.UseShellExecute <- false
            psi.CreateNoWindow <- true
            psi.RedirectStandardInput <- true
            psi.RedirectStandardOutput <- true
            psi.RedirectStandardError <- true
            use proc = new Process()
            proc.StartInfo <- psi
            if not (proc.Start()) then
                Error $"Failed to start {exePath}"
            else
                use msOut = new MemoryStream()
                let outTask = proc.StandardOutput.BaseStream.CopyToAsync(msOut)
                let errTask = proc.StandardError.ReadToEndAsync()
                if stdinBytes.Length > 0 then
                    proc.StandardInput.BaseStream.Write(stdinBytes, 0, stdinBytes.Length)
                proc.StandardInput.BaseStream.Flush()
                proc.StandardInput.Close()
                if not (proc.WaitForExit(timeoutMs)) then
                    try proc.Kill(true) with _ -> ()
                    Error $"Process timed out after {timeoutMs} ms: {exePath} {args}"
                else
                    outTask.Wait()
                    errTask.Wait()
                    let stderr = errTask.Result
                    if proc.ExitCode <> 0 then
                        Error $"{Path.GetFileName(exePath)} exited {proc.ExitCode}: {stderr}"
                    else
                        Ok (msOut.ToArray(), stderr)
        with ex ->
            Error $"Process error ({exePath}): {ex.Message}"

    let private runExecutableCapture (exePath: string) (args: string) (timeoutMs: int) : Result<NativeRunResult, string> =
        try
            let psi = ProcessStartInfo(exePath, args)
            psi.UseShellExecute <- false
            psi.CreateNoWindow <- true
            psi.RedirectStandardOutput <- true
            psi.RedirectStandardError <- true
            use proc = new Process()
            proc.StartInfo <- psi
            if not (proc.Start()) then
                Error $"Failed to launch {exePath}"
            else
                let outTask = proc.StandardOutput.ReadToEndAsync()
                let errTask = proc.StandardError.ReadToEndAsync()
                if not (proc.WaitForExit(timeoutMs)) then
                    try proc.Kill(true) with _ -> ()
                    Error $"Executable timed out after {timeoutMs} ms: {exePath}"
                else
                    outTask.Wait()
                    errTask.Wait()
                    Ok { ExitCode = proc.ExitCode; Stdout = outTask.Result; Stderr = errTask.Result }
        with ex ->
            Error $"Execution error ({exePath}): {ex.Message}"

    let private findFirstSubdir (root: string) (prefix: string) : string option =
        if not (Directory.Exists(root)) then None
        else
            Directory.GetDirectories(root, prefix + "*")
            |> Array.sortDescending
            |> Array.tryHead

    let private findKernel32Lib () : string =
        let kitsRoot = @"C:\Program Files (x86)\Windows Kits\10\Lib"
        if not (Directory.Exists(kitsRoot)) then ""
        else
            Directory.GetDirectories(kitsRoot)
            |> Array.sortDescending
            |> Array.tryPick (fun verDir ->
                let cand = Path.Combine(verDir, "um", "x64", "kernel32.Lib")
                if File.Exists(cand) then Some cand
                else
                    let candLower = Path.Combine(verDir, "um", "x64", "kernel32.lib")
                    if File.Exists(candLower) then Some candLower else None)
            |> Option.defaultValue ""

    let private toWslPath (winPath: string) : string =
        let full = Path.GetFullPath(winPath).Replace('\\', '/')
        if full.Length >= 2 && full.[1] = ':' then
            let drive = Char.ToLowerInvariant(full.[0])
            sprintf "/mnt/%c%s" drive (full.Substring(2))
        else full

    let private discoverSync = obj ()
    let mutable private cachedToolchainEnv : string option = None
    let mutable private cachedToolchainResult : Result<NativeTools, string> option = None

    /// Discover pinned Composer MLIR 22.1.8, LLVM 23.1.3, and Windows SDK kernel32.Lib binaries (cached per process).
    let discoverToolchain () : Result<NativeTools, string> =
        let envOverride = Environment.GetEnvironmentVariable("COMPOSER_TOOLCHAIN_DIR") |> Option.ofObj |> Option.defaultValue ""
        lock discoverSync (fun () ->
            match cachedToolchainEnv, cachedToolchainResult with
            | Some prev, Some res when prev = envOverride -> res
            | _ ->
                let isWin = RuntimeInformation.IsOSPlatform(OSPlatform.Windows)
                let ext = if isWin then ".exe" else ""
                let dllName = if isWin then "LLVM-C.dll" else "libLLVM.so"
                let root =
                    if not (String.IsNullOrWhiteSpace(envOverride)) then envOverride
                    elif isWin then
                        Path.Combine(Environment.GetFolderPath(Environment.SpecialFolder.LocalApplicationData), "Composer", "toolchains")
                    else
                        Path.Combine(Environment.GetFolderPath(Environment.SpecialFolder.UserProfile), ".local", "toolchains")
                let res =
                    match findFirstSubdir root "mlir-", findFirstSubdir root "llvm-" with
                    | Some mlirDir, Some llvmDir ->
                        let mlirOpt = Path.Combine(mlirDir, "bin", "mlir-opt" + ext)
                        let mlirTranslate = Path.Combine(mlirDir, "bin", "mlir-translate" + ext)
                        let optPath = Path.Combine(llvmDir, "bin", "opt" + ext)
                        let lldLink = Path.Combine(llvmDir, "bin", (if isWin then "lld-link.exe" else "ld.lld"))
                        let llvmCDll = Path.Combine(llvmDir, (if isWin then "bin" else "lib"), dllName)
                        let mlirCDllOpt =
                            let envMlirC = Environment.GetEnvironmentVariable("COMPOSER_MLIR_C_DLL")
                            if not (String.IsNullOrWhiteSpace(envMlirC)) && File.Exists(envMlirC) then Some envMlirC
                            else
                                let upstreamName = if isWin then "MLIR-C.dll" else "libMLIR.so"
                                let cand = Path.Combine(mlirDir, (if isWin then "bin" else "lib"), upstreamName)
                                if File.Exists(cand) then Some cand else None
                        if not (File.Exists(mlirOpt)) then Error $"mlir-opt not found at {mlirOpt}"
                        elif not (File.Exists(mlirTranslate)) then Error $"mlir-translate not found at {mlirTranslate}"
                        elif not (File.Exists(lldLink)) then Error $"lld-link not found at {lldLink}"
                        elif not (File.Exists(llvmCDll)) then Error $"{dllName} not found at {llvmCDll}"
                        else
                            Ok { MlirOptPath = mlirOpt
                                 MlirTranslatePath = mlirTranslate
                                 OptPath = optPath
                                 LldLinkPath = lldLink
                                 LlvmCDllPath = llvmCDll
                                 MlirCDllPath = mlirCDllOpt
                                 Kernel32LibPath = if isWin then findKernel32Lib () else "" }
                    | _ ->
                        Error $"Pinned mlir-*/llvm-* toolchains not found under {root}"
                cachedToolchainEnv <- Some envOverride
                cachedToolchainResult <- Some res
                res)

    /// Preload `LLVM-C.dll` and initialize X86 targets once (ideal for warm resident daemons).
    let preloadLlvmC (tools: NativeTools) : unit =
        LlvmCBridge.preload tools.LlvmCDllPath

    /// Exact Composer MLIR 22.1.8 portable-to-LLVM lowering pass pipeline.
    let buildMlirPassPipeline (pointerBits: int) : string =
        let idx = if pointerBits = 32 then 32 else 64
        $"--pass-pipeline=\"builtin.module(finalize-memref-to-llvm{{index-bitwidth={idx}}},expand-strided-metadata,convert-scf-to-cf,convert-cf-to-llvm,convert-index-to-llvm{{index-bitwidth={idx}}},convert-arith-to-llvm{{index-bitwidth={idx}}},finalize-memref-to-llvm{{index-bitwidth={idx}}},convert-func-to-llvm{{index-bitwidth={idx}}},reconcile-unrealized-casts,canonicalize)\""

    /// Run `mlir-opt` with the full portable-to-LLVM pass pipeline (verifies dialect legality + lowering).
    let verifyAndLowerMlir (tools: NativeTools) (mlirBytes: byte[]) (pointerBits: int) : Result<byte[], string> =
        let args = buildMlirPassPipeline pointerBits
        match runProcessBytes tools.MlirOptPath args mlirBytes 30000 with
        | Ok (outBytes, _) -> Ok outBytes
        | Error err -> Error err

    /// Overlap `mlir-opt` and `mlir-translate --mlir-to-llvmir` concurrently, piping `mlir-opt` stdout
    /// directly into `mlir-translate` stdin in memory (zero temp disk I/O + overlapped OS process startup!).
    let lowerMlirToLlvmIrOverlapped (tools: NativeTools) (mlirBytes: byte[]) (pipelineArg: string) : Result<string, string> =
        try
            let optPsi = ProcessStartInfo(tools.MlirOptPath)
            optPsi.ArgumentList.Add(pipelineArg)
            optPsi.UseShellExecute <- false
            optPsi.CreateNoWindow <- true
            optPsi.RedirectStandardInput <- true
            optPsi.RedirectStandardOutput <- true
            optPsi.RedirectStandardError <- true

            let trPsi = ProcessStartInfo(tools.MlirTranslatePath)
            trPsi.ArgumentList.Add("--mlir-to-llvmir")
            trPsi.UseShellExecute <- false
            trPsi.CreateNoWindow <- true
            trPsi.RedirectStandardInput <- true
            trPsi.RedirectStandardOutput <- true
            trPsi.RedirectStandardError <- true

            use optProc = new Process()
            optProc.StartInfo <- optPsi
            use trProc = new Process()
            trProc.StartInfo <- trPsi

            if not (optProc.Start()) then
                Error $"Failed to start {tools.MlirOptPath}"
            elif not (trProc.Start()) then
                try optProc.Kill(true) with _ -> ()
                Error $"Failed to start {tools.MlirTranslatePath}"
            else
                use irOut = new MemoryStream(max 8192 (mlirBytes.Length * 2))
                let trOutTask = trProc.StandardOutput.BaseStream.CopyToAsync(irOut)
                let optErrTask = optProc.StandardError.ReadToEndAsync()
                let trErrTask = trProc.StandardError.ReadToEndAsync()

                // Pipe mlir-opt stdout -> mlir-translate stdin concurrently while feeding mlirBytes to mlir-opt stdin
                let pipeTask =
                    System.Threading.Tasks.Task.Run(fun () ->
                        try
                            optProc.StandardOutput.BaseStream.CopyTo(trProc.StandardInput.BaseStream)
                            trProc.StandardInput.BaseStream.Flush()
                        with _ -> ()
                        try trProc.StandardInput.Close() with _ -> ())

                if mlirBytes.Length > 0 then
                    optProc.StandardInput.BaseStream.Write(mlirBytes, 0, mlirBytes.Length)
                optProc.StandardInput.BaseStream.Flush()
                optProc.StandardInput.Close()

                let optOk = optProc.WaitForExit(30000)
                if not optOk then
                    try optProc.Kill(true) with _ -> ()
                    try trProc.Kill(true) with _ -> ()
                    Error "mlir-opt timed out after 30000 ms"
                else
                    pipeTask.Wait(30000) |> ignore
                    let trOk = trProc.WaitForExit(30000)
                    if not trOk then
                        try trProc.Kill(true) with _ -> ()
                        Error "mlir-translate timed out after 30000 ms"
                    else
                        trOutTask.Wait()
                        optErrTask.Wait()
                        trErrTask.Wait()
                        if optProc.ExitCode <> 0 then
                            Error $"mlir-opt failed ({optProc.ExitCode}): {optErrTask.Result}"
                        elif trProc.ExitCode <> 0 then
                            Error $"mlir-translate failed ({trProc.ExitCode}): {trErrTask.Result}"
                        else
                            Ok (Encoding.UTF8.GetString(irOut.GetBuffer(), 0, int irOut.Length))
        with ex ->
            Error $"Overlapped MLIR lowering failed: {ex.Message}"

    /// Lower portable MLIR -> LLVM dialect via in-process `MLIR-C` bridge when available,
    /// falling back cleanly to overlapped `mlir-opt | mlir-translate --mlir-to-llvmir`.
    /// Fix upstream MLIR `GenericAtomicRMWOpLowering` defect where the initial seed load
    /// feeding a `cmpxchg` loop is emitted as a non-atomic `load` (which is a C11/TSan data race
    /// against concurrent `cmpxchg`/`atomicrmw` on the same pointer). Upgrade it to
    /// `load atomic <ty>, ptr <p> monotonic, align <natural>` when `<p>` is targeted by `cmpxchg`.
    let private fixGenericAtomicRmwSeedLoads (llvmIr: string) : string =
        if not (llvmIr.Contains("cmpxchg ")) then llvmIr
        else
            let cmpxchgPtrs = System.Collections.Generic.HashSet<string>(StringComparer.Ordinal)
            for m in System.Text.RegularExpressions.Regex.Matches(llvmIr, @"cmpxchg\s+ptr\s+([^\s,]+),") do
                cmpxchgPtrs.Add(m.Groups.[1].Value) |> ignore
            if cmpxchgPtrs.Count = 0 then llvmIr
            else
                System.Text.RegularExpressions.Regex.Replace(
                    llvmIr,
                    @"(\s+%[^\s=]+\s+=\s+)load\s+(i8|i16|i32|i64),\s+ptr\s+([^\s,]+),\s+align\s+(\d+)",
                    fun m ->
                        let ptrName = m.Groups.[3].Value
                        if cmpxchgPtrs.Contains(ptrName) then
                            let ty = m.Groups.[2].Value
                            let natAlign = match ty with "i64" -> 8 | "i32" -> 4 | "i16" -> 2 | _ -> 1
                            let curAlign = try int m.Groups.[4].Value with _ -> natAlign
                            let useAlign = max natAlign curAlign
                            $"{m.Groups.[1].Value}load atomic {ty}, ptr {ptrName} monotonic, align {useAlign}"
                        else
                            m.Value)

    let lowerMlirToLlvmIr (tools: NativeTools) (mlirBytes: byte[]) (pointerBits: int) : Result<string, string> =
        let idx = if pointerBits = 32 then 32 else 64
        let rawRes =
            match tools.MlirCDllPath |> Option.bind (fun dll -> MlirCBridge.tryLowerToLlvmIr dll mlirBytes idx) with
            | Some res -> res
            | None ->
                let pipelineArg =
                    $"--pass-pipeline=builtin.module(finalize-memref-to-llvm{{index-bitwidth={idx}}},expand-strided-metadata,convert-scf-to-cf,convert-cf-to-llvm{{index-bitwidth={idx}}},convert-index-to-llvm{{index-bitwidth={idx}}},convert-arith-to-llvm{{index-bitwidth={idx}}},finalize-memref-to-llvm{{index-bitwidth={idx}}},convert-func-to-llvm{{index-bitwidth={idx}}},reconcile-unrealized-casts,canonicalize)"
                lowerMlirToLlvmIrOverlapped tools mlirBytes pipelineArg
        match rawRes with
        | Ok ir -> Ok (fixGenericAtomicRmwSeedLoads ir)
        | Error e -> Error e

    let private stdoutDecl64 = "declare i32 @__phg_write_stdout(ptr, ptr, i64, i64, i64, i64)"
    let private stderrDecl64 = "declare i32 @__phg_write_stderr(ptr, ptr, i64, i64, i64, i64)"
    let private mallocDecl64 = "declare ptr @malloc(i64)"
    let private mallocDecl32 = "declare ptr @malloc(i32)"

    let private win32HeapMalloc64Stub =
        "declare ptr @GetProcessHeap()\n" +
        "declare ptr @HeapAlloc(ptr, i32, i64)\n" +
        "define ptr @malloc(i64 %n) {\n" +
        "  %h = call ptr @GetProcessHeap()\n" +
        "  %isZero = icmp eq i64 %n, 0\n" +
        "  %sz = select i1 %isZero, i64 8, i64 %n\n" +
        "  %p = call ptr @HeapAlloc(ptr %h, i32 8, i64 %sz)\n" +
        "  ret ptr %p\n" +
        "}"

    let private win32HeapFreeStub =
        "declare i32 @HeapFree(ptr, i32, ptr)\n" +
        "define void @free(ptr %p) {\n" +
        "  %isNull = icmp eq ptr %p, null\n" +
        "  br i1 %isNull, label %done, label %do_free\n" +
        "do_free:\n" +
        "  %h = call ptr @GetProcessHeap()\n" +
        "  %ok = call i32 @HeapFree(ptr %h, i32 0, ptr %p)\n" +
        "  br label %done\n" +
        "done:\n" +
        "  ret void\n" +
        "}"

    let private bumpMalloc64Stub =
        "@__phg_bump_buf = internal global [262144 x i8] zeroinitializer, align 16\n" +
        "@__phg_bump_pos = internal global i64 0, align 8\n" +
        "define ptr @malloc(i64 %n) {\n" +
        "  %cur = load i64, ptr @__phg_bump_pos\n" +
        "  %n7 = add i64 %n, 7\n" +
        "  %aligned = and i64 %n7, -8\n" +
        "  %next = add i64 %cur, %aligned\n" +
        "  store i64 %next, ptr @__phg_bump_pos\n" +
        "  %ptr = getelementptr inbounds [262144 x i8], ptr @__phg_bump_buf, i64 0, i64 %cur\n" +
        "  ret ptr %ptr\n" +
        "}"

    let private bumpMalloc32Stub =
        "@__phg_bump_buf = internal global [16384 x i8] zeroinitializer, align 8\n" +
        "@__phg_bump_pos = internal global i32 0, align 4\n" +
        "define ptr @malloc(i32 %n) {\n" +
        "  %cur = load i32, ptr @__phg_bump_pos\n" +
        "  %n7 = add i32 %n, 7\n" +
        "  %aligned = and i32 %n7, -8\n" +
        "  %next = add i32 %cur, %aligned\n" +
        "  store i32 %next, ptr @__phg_bump_pos\n" +
        "  %ptr = getelementptr inbounds [16384 x i8], ptr @__phg_bump_buf, i32 0, i32 %cur\n" +
        "  ret ptr %ptr\n" +
        "}"

    let private win32StdoutStub =
        "declare ptr @GetStdHandle(i32)\n" +
        "declare i32 @WriteFile(ptr, ptr, i32, ptr, ptr)\n" +
        "define i32 @__phg_write_stdout(ptr %alloc, ptr %aligned, i64 %off, i64 %sz, i64 %stride, i64 %len) {\n" +
        "  %h = call ptr @GetStdHandle(i32 -11)\n" +
        "  %len32 = trunc i64 %len to i32\n" +
        "  %written = alloca i32, align 4\n" +
        "  %ok = call i32 @WriteFile(ptr %h, ptr %aligned, i32 %len32, ptr %written, ptr null)\n" +
        "  ret i32 %ok\n" +
        "}"

    let private win32StderrStub (needDecls: bool) =
        (if needDecls then "declare ptr @GetStdHandle(i32)\ndeclare i32 @WriteFile(ptr, ptr, i32, ptr, ptr)\n" else "") +
        "define i32 @__phg_write_stderr(ptr %alloc, ptr %aligned, i64 %off, i64 %sz, i64 %stride, i64 %len) {\n" +
        "  %h = call ptr @GetStdHandle(i32 -12)\n" +
        "  %p = getelementptr i8, ptr %aligned, i64 %off\n" +
        "  %len32 = trunc i64 %len to i32\n" +
        "  %written = alloca i32, align 4\n" +
        "  %ok = call i32 @WriteFile(ptr %h, ptr %p, i32 %len32, ptr %written, ptr null)\n" +
        "  ret i32 %ok\n" +
        "}"

    let private linuxStdoutStub =
        "define i32 @__phg_write_stdout(ptr %alloc, ptr %aligned, i64 %off, i64 %sz, i64 %stride, i64 %len) {\n" +
        "  %p = getelementptr i8, ptr %aligned, i64 %off\n" +
        "  %ret = call i64 asm sideeffect \"syscall\", \"={rax},{rax},{rdi},{rsi},{rdx},~{rcx},~{r11},~{memory}\"(i64 1, i64 1, ptr %p, i64 %len)\n" +
        "  %r32 = trunc i64 %ret to i32\n" +
        "  ret i32 %r32\n" +
        "}"

    let private linuxStderrStub =
        "define i32 @__phg_write_stderr(ptr %alloc, ptr %aligned, i64 %off, i64 %sz, i64 %stride, i64 %len) {\n" +
        "  %p = getelementptr i8, ptr %aligned, i64 %off\n" +
        "  %ret = call i64 asm sideeffect \"syscall\", \"={rax},{rax},{rdi},{rsi},{rdx},~{rcx},~{r11},~{memory}\"(i64 1, i64 2, ptr %p, i64 %len)\n" +
        "  %r32 = trunc i64 %ret to i32\n" +
        "  ret i32 %r32\n" +
        "}"

    let private linuxStartStub =
        "\ndefine void @_start() {\n" +
        "  %rc = call i32 @main()\n" +
        "  %rc64 = sext i32 %rc to i64\n" +
        "  call void asm sideeffect \"syscall\", \"{rax},{rdi},~{rcx},~{r11},~{memory}\"(i64 231, i64 %rc64)\n" +
        "  unreachable\n" +
        "}\n"

    /// Realize portable boundary helpers below the portable MLIR witness boundary:
    /// - `@__phg_null_fn_<id>()` -> `ret ptr null` (nullable C callback `None`)
    /// - `@__phg_view_from_raw(addr, len)` -> zero-copy `memref<?xi8>` descriptor over foreign memory (0 alloc, 0 memcpy)
    /// - `@__phg_cstr_try_zero_copy(memref<?xi8>)` -> zero-copy C string pointer if NUL-terminated at `aligned[off + len]`
    let patchNullFnStubs (llvmIr: string) : string =
        let mutable ir = llvmIr
        if ir.Contains("@__phg_null_fn_") then
            ir <- System.Text.RegularExpressions.Regex.Replace(
                ir,
                @"declare\s+ptr\s+(@__phg_null_fn_\d+)\(\)",
                "define ptr $1() {\n  ret ptr null\n}")
        if ir.Contains("@__phg_view_from_raw(") then
            let viewDecl64 = "declare { ptr, ptr, i64, [1 x i64], [1 x i64] } @__phg_view_from_raw(i64, i64)"
            if ir.Contains(viewDecl64) then
                let viewDef64 =
                    "define { ptr, ptr, i64, [1 x i64], [1 x i64] } @__phg_view_from_raw(i64 %addr, i64 %len) {\n" +
                    "  %p = inttoptr i64 %addr to ptr\n" +
                    "  %s0 = insertvalue { ptr, ptr, i64, [1 x i64], [1 x i64] } poison, ptr %p, 0\n" +
                    "  %s1 = insertvalue { ptr, ptr, i64, [1 x i64], [1 x i64] } %s0, ptr %p, 1\n" +
                    "  %s2 = insertvalue { ptr, ptr, i64, [1 x i64], [1 x i64] } %s1, i64 0, 2\n" +
                    "  %s3 = insertvalue { ptr, ptr, i64, [1 x i64], [1 x i64] } %s2, i64 %len, 3, 0\n" +
                    "  %s4 = insertvalue { ptr, ptr, i64, [1 x i64], [1 x i64] } %s3, i64 1, 4, 0\n" +
                    "  ret { ptr, ptr, i64, [1 x i64], [1 x i64] } %s4\n" +
                    "}"
                ir <- ir.Replace(viewDecl64, viewDef64)
        if ir.Contains("@__phg_free_raw(") then
            let freeRawDecl64 = "declare void @__phg_free_raw(i64)"
            if ir.Contains(freeRawDecl64) then
                let needFreeDecl = not (ir.Contains("declare void @free(ptr)")) && not (ir.Contains("define void @free("))
                let freeRawDef64 =
                    (if needFreeDecl then "declare void @free(ptr)\n" else "") +
                    "define void @__phg_free_raw(i64 %addr) {\n" +
                    "  %p = inttoptr i64 %addr to ptr\n" +
                    "  call void @free(ptr %p)\n" +
                    "  ret void\n" +
                    "}"
                ir <- ir.Replace(freeRawDecl64, freeRawDef64)
        if ir.Contains("@__phg_c_argv_at(") then
            let argvDecl64 = "declare { ptr, ptr, i64, [1 x i64], [1 x i64] } @__phg_c_argv_at(i64, i64)"
            if ir.Contains(argvDecl64) then
                let argvDef64 =
                    "define { ptr, ptr, i64, [1 x i64], [1 x i64] } @__phg_c_argv_at(i64 %argvAddr, i64 %idx) {\n" +
                    "entry:\n" +
                    "  %argvPtr = inttoptr i64 %argvAddr to ptr\n" +
                    "  %slot = getelementptr ptr, ptr %argvPtr, i64 %idx\n" +
                    "  %cstr = load ptr, ptr %slot, align 8\n" +
                    "  %isNull = icmp eq ptr %cstr, null\n" +
                    "  br i1 %isNull, label %empty, label %scan\n" +
                    "empty:\n" +
                    "  %e0 = insertvalue { ptr, ptr, i64, [1 x i64], [1 x i64] } poison, ptr null, 0\n" +
                    "  %e1 = insertvalue { ptr, ptr, i64, [1 x i64], [1 x i64] } %e0, ptr null, 1\n" +
                    "  %e2 = insertvalue { ptr, ptr, i64, [1 x i64], [1 x i64] } %e1, i64 0, 2\n" +
                    "  %e3 = insertvalue { ptr, ptr, i64, [1 x i64], [1 x i64] } %e2, i64 0, 3, 0\n" +
                    "  %e4 = insertvalue { ptr, ptr, i64, [1 x i64], [1 x i64] } %e3, i64 1, 4, 0\n" +
                    "  ret { ptr, ptr, i64, [1 x i64], [1 x i64] } %e4\n" +
                    "scan:\n" +
                    "  %len = phi i64 [ 0, %entry ], [ %lenNext, %scanCont ]\n" +
                    "  %cp = getelementptr i8, ptr %cstr, i64 %len\n" +
                    "  %ch = load i8, ptr %cp, align 1\n" +
                    "  %done = icmp eq i8 %ch, 0\n" +
                    "  br i1 %done, label %retBlk, label %scanCont\n" +
                    "scanCont:\n" +
                    "  %lenNext = add i64 %len, 1\n" +
                    "  br label %scan\n" +
                    "retBlk:\n" +
                    "  %s0 = insertvalue { ptr, ptr, i64, [1 x i64], [1 x i64] } poison, ptr %cstr, 0\n" +
                    "  %s1 = insertvalue { ptr, ptr, i64, [1 x i64], [1 x i64] } %s0, ptr %cstr, 1\n" +
                    "  %s2 = insertvalue { ptr, ptr, i64, [1 x i64], [1 x i64] } %s1, i64 0, 2\n" +
                    "  %s3 = insertvalue { ptr, ptr, i64, [1 x i64], [1 x i64] } %s2, i64 %len, 3, 0\n" +
                    "  %s4 = insertvalue { ptr, ptr, i64, [1 x i64], [1 x i64] } %s3, i64 1, 4, 0\n" +
                    "  ret { ptr, ptr, i64, [1 x i64], [1 x i64] } %s4\n" +
                    "}"
                ir <- ir.Replace(argvDecl64, argvDef64)
        if ir.Contains("@__phg_cstr_try_zero_copy(") then
            let cstrDecl64 = "declare i64 @__phg_cstr_try_zero_copy(ptr, ptr, i64, i64, i64)"
            if ir.Contains(cstrDecl64) then
                let cstrDef64 =
                    "define i64 @__phg_cstr_try_zero_copy(ptr %alloc, ptr %aligned, i64 %off, i64 %len, i64 %stride) {\n" +
                    "entry:\n" +
                    "  %base = getelementptr i8, ptr %aligned, i64 %off\n" +
                    "  br label %scan\n" +
                    "scan:\n" +
                    "  %i = phi i64 [ 0, %entry ], [ %inext, %cont ]\n" +
                    "  %atEnd = icmp sge i64 %i, %len\n" +
                    "  br i1 %atEnd, label %checkTerm, label %checkByte\n" +
                    "checkByte:\n" +
                    "  %bp = getelementptr i8, ptr %base, i64 %i\n" +
                    "  %bv = load i8, ptr %bp, align 1\n" +
                    "  %hasInnerNul = icmp eq i8 %bv, 0\n" +
                    "  br i1 %hasInnerNul, label %reject, label %cont\n" +
                    "cont:\n" +
                    "  %inext = add i64 %i, 1\n" +
                    "  br label %scan\n" +
                    "checkTerm:\n" +
                    "  %endp = getelementptr i8, ptr %base, i64 %len\n" +
                    "  %term = load i8, ptr %endp, align 1\n" +
                    "  %isNul = icmp eq i8 %term, 0\n" +
                    "  %addr = ptrtoint ptr %base to i64\n" +
                    "  %res = select i1 %isNul, i64 %addr, i64 0\n" +
                    "  ret i64 %res\n" +
                    "reject:\n" +
                    "  ret i64 0\n" +
                    "}"
                ir <- ir.Replace(cstrDecl64, cstrDef64)
        ir

    let private patchFreestandingStubs (llvmIr: string) (isWin: bool) (is32: bool) : struct (string * bool) =
        let mutable ir = patchNullFnStubs llvmIr
        let mutable needsKernel32 = false
        if ir.Contains("declare void @abort()") then
            ir <- ir.Replace("declare void @abort()", "define void @abort() {\n  unreachable\n}")
        if ir.Contains("@puts(") then
            ir <- System.Text.RegularExpressions.Regex.Replace(ir, @"declare[^\r\n]*@puts\([^\r\n]*\)", "define i32 @puts(ptr %s) {\n  ret i32 0\n}")
        let hasWinHeap = isWin && not is32 && ir.Contains(mallocDecl64)
        if hasWinHeap then
            ir <- ir.Replace(mallocDecl64, win32HeapMalloc64Stub)
            needsKernel32 <- true
            if ir.Contains("declare void @free(ptr)") then
                ir <- ir.Replace("declare void @free(ptr)", win32HeapFreeStub)
        else
            if ir.Contains("declare void @free(ptr)") then
                ir <- ir.Replace("declare void @free(ptr)", "define void @free(ptr %p) {\n  ret void\n}")
            if not is32 && ir.Contains(mallocDecl64) then
                ir <- ir.Replace(mallocDecl64, bumpMalloc64Stub)
            elif is32 && ir.Contains(mallocDecl32) then
                ir <- ir.Replace(mallocDecl32, bumpMalloc32Stub)
        let mutable declaredGetStdHandle = false
        if isWin && ir.Contains(stdoutDecl64) then
            ir <- ir.Replace(stdoutDecl64, win32StdoutStub)
            needsKernel32 <- true
            declaredGetStdHandle <- true
        elif not isWin && not is32 && ir.Contains(stdoutDecl64) then
            ir <- ir.Replace(stdoutDecl64, linuxStdoutStub)
        if isWin && ir.Contains(stderrDecl64) then
            ir <- ir.Replace(stderrDecl64, win32StderrStub (not declaredGetStdHandle))
            needsKernel32 <- true
            declaredGetStdHandle <- true
        elif not isWin && not is32 && ir.Contains(stderrDecl64) then
            ir <- ir.Replace(stderrDecl64, linuxStderrStub)
        let timeNowDecl = "declare i64 @__phg_time_now_ms()"
        if isWin && ir.Contains(timeNowDecl) then
            let stub =
                "declare void @GetSystemTimeAsFileTime(ptr)\n" +
                "define i64 @__phg_time_now_ms() {\n" +
                "  %ft = alloca i64, align 8\n" +
                "  call void @GetSystemTimeAsFileTime(ptr %ft)\n" +
                "  %t = load i64, ptr %ft, align 8\n" +
                "  %adj = sub i64 %t, 116444736000000000\n" +
                "  %ms = sdiv i64 %adj, 10000\n" +
                "  ret i64 %ms\n" +
                "}"
            ir <- ir.Replace(timeNowDecl, stub)
            needsKernel32 <- true
        let timeUtcDecl = "declare i64 @__phg_time_utc_offset_sec()"
        if isWin && ir.Contains(timeUtcDecl) then
            let stub =
                "declare i32 @GetTimeZoneInformation(ptr)\n" +
                "define i64 @__phg_time_utc_offset_sec() {\n" +
                "  %tzi = alloca [172 x i8], align 4\n" +
                "  %rc = call i32 @GetTimeZoneInformation(ptr %tzi)\n" +
                "  %bias = load i32, ptr %tzi, align 4\n" +
                "  %b64 = sext i32 %bias to i64\n" +
                "  %neg = sub i64 0, %b64\n" +
                "  %sec = mul i64 %neg, 60\n" +
                "  ret i64 %sec\n" +
                "}"
            ir <- ir.Replace(timeUtcDecl, stub)
            needsKernel32 <- true
        let sleepDecl = "declare i32 @__phg_sys_nanosleep(i64)"
        if isWin && ir.Contains(sleepDecl) then
            let stub =
                "declare void @Sleep(i32)\n" +
                "define i32 @__phg_sys_nanosleep(i64 %ns) {\n" +
                "  %ms64 = sdiv i64 %ns, 1000000\n" +
                "  %ms32 = trunc i64 %ms64 to i32\n" +
                "  call void @Sleep(i32 %ms32)\n" +
                "  ret i32 0\n" +
                "}"
            ir <- ir.Replace(sleepDecl, stub)
            needsKernel32 <- true
        let stdinDecl = "declare i64 @__phg_read_stdin(ptr, ptr, i64, i64, i64, i64)"
        if isWin && ir.Contains(stdinDecl) then
            let gsDecl = if declaredGetStdHandle then "" else "declare ptr @GetStdHandle(i32)\n"
            let stub =
                gsDecl +
                "declare i32 @ReadFile(ptr, ptr, i32, ptr, ptr)\n" +
                "define i64 @__phg_read_stdin(ptr %alloc, ptr %aligned, i64 %off, i64 %sz, i64 %stride, i64 %maxLen) {\n" +
                "  %h = call ptr @GetStdHandle(i32 -10)\n" +
                "  %pos = alloca i64, align 8\n" +
                "  store i64 0, ptr %pos, align 8\n" +
                "  %ch = alloca i8, align 1\n" +
                "  %got = alloca i32, align 4\n" +
                "  br label %loop\n" +
                "loop:\n" +
                "  %p = load i64, ptr %pos, align 8\n" +
                "  %full = icmp sge i64 %p, %maxLen\n" +
                "  br i1 %full, label %done, label %read1\n" +
                "read1:\n" +
                "  store i32 0, ptr %got, align 4\n" +
                "  %ok = call i32 @ReadFile(ptr %h, ptr %ch, i32 1, ptr %got, ptr null)\n" +
                "  %g = load i32, ptr %got, align 4\n" +
                "  %ok0 = icmp eq i32 %ok, 0\n" +
                "  %g0 = icmp eq i32 %g, 0\n" +
                "  %eof = or i1 %ok0, %g0\n" +
                "  br i1 %eof, label %done, label %check\n" +
                "check:\n" +
                "  %b = load i8, ptr %ch, align 1\n" +
                "  %isNl = icmp eq i8 %b, 10\n" +
                "  br i1 %isNl, label %done, label %notNl\n" +
                "notNl:\n" +
                "  %isCr = icmp eq i8 %b, 13\n" +
                "  br i1 %isCr, label %loop, label %store\n" +
                "store:\n" +
                "  %dst = getelementptr inbounds i8, ptr %aligned, i64 %p\n" +
                "  store i8 %b, ptr %dst, align 1\n" +
                "  %np = add i64 %p, 1\n" +
                "  store i64 %np, ptr %pos, align 8\n" +
                "  br label %loop\n" +
                "done:\n" +
                "  %final = load i64, ptr %pos, align 8\n" +
                "  ret i64 %final\n" +
                "}"
            ir <- ir.Replace(stdinDecl, stub)
            needsKernel32 <- true
        if isWin then
            ir <- ir + "\n@_fltused = global i32 1\ndefine void @__chkstk() {\n  ret void\n}\n"
        struct (ir, needsKernel32)

    /// Emit a native Windows x86_64 COFF `.obj` file directly from LLVM IR via in-process `LLVM-C.dll`.
    let emitWindowsObjectFile (tools: NativeTools) (llvmIr: string) (objPath: string) : Result<unit, string> =
        LlvmCBridge.emitObjectFile tools.LlvmCDllPath llvmIr "x86_64-pc-windows-msvc" "generic" objPath

    /// Compile LLVM IR to a standalone zero-CRT Windows x86_64 PE executable via `LLVM-C.dll` + `lld-link.exe`,
    /// execute it, and return both exact OS `ExitCode` and captured `Stdout`/`Stderr`.
    let compileAndRunWindowsEx (tools: NativeTools) (llvmIr: string) (workDir: string) : Result<NativeRunResult, string> =
        if not (RuntimeInformation.IsOSPlatform(OSPlatform.Windows)) then
            Error "compileAndRunWindowsEx targets Windows x86_64 PE executables"
        else
            let tempDir =
                if String.IsNullOrWhiteSpace(workDir) then
                    Path.Combine(Path.GetTempPath(), "phg_win_" + Guid.NewGuid().ToString("N"))
                else workDir
            let createdDir = not (Directory.Exists(tempDir))
            if createdDir then Directory.CreateDirectory(tempDir) |> ignore
            let objPath = Path.Combine(tempDir, "module.obj")
            let exePath = Path.Combine(tempDir, "module.exe")
            try
                let struct (patchedIr, needsKernel32) = patchFreestandingStubs llvmIr true false
                if needsKernel32 && String.IsNullOrWhiteSpace(tools.Kernel32LibPath) then
                    Error "Windows SDK x64 kernel32.Lib not found for @__phg_write_stdout"
                else
                    match LlvmCBridge.emitObjectFile tools.LlvmCDllPath patchedIr "x86_64-pc-windows-msvc" "generic" objPath with
                    | Error e -> Error e
                    | Ok () ->
                        let extraLibs = if needsKernel32 then sprintf " \"%s\"" tools.Kernel32LibPath else ""
                        let linkArgs = sprintf "/entry:main /subsystem:console /nodefaultlib /stack:1048576,1048576 /out:\"%s\" \"%s\"%s" exePath objPath extraLibs
                        match runProcessBytes tools.LldLinkPath linkArgs Array.empty 30000 with
                        | Error e -> Error e
                        | Ok _ -> runExecutableCapture exePath "" 15000
            finally
                try
                    if File.Exists(objPath) then File.Delete(objPath)
                    if File.Exists(exePath) then File.Delete(exePath)
                    if createdDir && Directory.Exists(tempDir) then Directory.Delete(tempDir, true)
                with _ -> ()

    /// Compile LLVM IR to a native x86_64 Windows PE executable and return its OS process ExitCode.
    let compileAndRunNative (tools: NativeTools) (llvmIr: string) (workDir: string) : Result<int, string> =
        match compileAndRunWindowsEx tools llvmIr workDir with
        | Ok r -> Ok r.ExitCode
        | Error e -> Error e

    /// Compile LLVM IR to a freestanding zero-libc static Linux x86_64 ELF binary via `LLVM-C.dll` + WSL `ld.lld`,
    /// execute it directly inside WSL2, and return exact `ExitCode` + `Stdout`.
    let compileAndRunLinuxElf (tools: NativeTools) (llvmIr: string) (workDir: string) : Result<NativeRunResult, string> =
        let tempDir =
            if String.IsNullOrWhiteSpace(workDir) then
                Path.Combine(Path.GetTempPath(), "phg_elf_" + Guid.NewGuid().ToString("N"))
            else workDir
        let createdDir = not (Directory.Exists(tempDir))
        if createdDir then Directory.CreateDirectory(tempDir) |> ignore
        let objPath = Path.Combine(tempDir, "module.o")
        let elfPath = Path.Combine(tempDir, "module.elf")
        try
            let struct (baseIr, _) = patchFreestandingStubs llvmIr false false
            let patchedIr = baseIr + linuxStartStub
            match LlvmCBridge.emitObjectFile tools.LlvmCDllPath patchedIr "x86_64-unknown-linux-gnu" "generic" objPath with
            | Error e -> Error e
            | Ok () ->
                let wslObj = toWslPath objPath
                let wslElf = toWslPath elfPath
                let linkCmd = sprintf "-d Ubuntu -- bash -lc '~/.local/toolchains/llvm-23.1.3/bin/ld.lld -static -e _start -o \"%s\" \"%s\" && chmod +x \"%s\"'" wslElf wslObj wslElf
                match runProcessBytes "wsl.exe" linkCmd Array.empty 30000 with
                | Error e -> Error (sprintf "WSL ld.lld failed: %s" e)
                | Ok _ ->
                    let runCmd = sprintf "-d Ubuntu -- bash -lc '\"%s\"'" wslElf
                    runExecutableCapture "wsl.exe" runCmd 15000
        finally
            try
                if File.Exists(objPath) then File.Delete(objPath)
                if File.Exists(elfPath) then File.Delete(elfPath)
                if createdDir && Directory.Exists(tempDir) then Directory.Delete(tempDir, true)
            with _ -> ()

    /// Patch MLIR-lowered LLVM IR with Linux hosted stdout/stderr/null-fn stubs for dynamic ELF linking.
    let prepareLinuxHostedIr (llvmIr: string) : string =
        let mutable patchedIr = patchNullFnStubs llvmIr
        if patchedIr.Contains(stdoutDecl64) then
            patchedIr <- patchedIr.Replace(stdoutDecl64, linuxStdoutStub)
        if patchedIr.Contains(stderrDecl64) then
            patchedIr <- patchedIr.Replace(stderrDecl64, linuxStderrStub)
        patchedIr

    /// Build a standalone dynamically-linked Linux x86_64 ELF binary at `outElfPath` via `LLVM-C.dll` + WSL `ld.lld`
    /// (zero `clang` driver for Clef IR; supports optional extra `.o` files for C FFI fixtures and `-l<lib>` links).
    let buildLinuxDynamicElf (tools: NativeTools) (llvmIr: string) (libs: string[]) (extraObjs: string[]) (outElfPath: string) : Result<unit, string> =
        let outDir = Path.GetDirectoryName(Path.GetFullPath(outElfPath))
        if not (String.IsNullOrEmpty outDir) then Directory.CreateDirectory(outDir) |> ignore
        let objPath = outElfPath + ".o"
        try
            let patchedIr = prepareLinuxHostedIr llvmIr
            match LlvmCBridge.emitObjectFile tools.LlvmCDllPath patchedIr "x86_64-unknown-linux-gnu" "generic" objPath with
            | Error e -> Error e
            | Ok () ->
                let wslObj = toWslPath objPath
                let wslElf = toWslPath outElfPath
                let extraFlags =
                    let sb = StringBuilder()
                    for eo in extraObjs do
                        if not (String.IsNullOrWhiteSpace eo) then
                            sb.Append(" \"").Append(toWslPath eo).Append('"') |> ignore
                    sb.ToString()
                let libFlags =
                    let sb = StringBuilder()
                    let seen = System.Collections.Generic.HashSet<string>(StringComparer.Ordinal)
                    for lib in libs do
                        if not (String.IsNullOrWhiteSpace lib) && lib <> "c" && seen.Add(lib) then
                            sb.Append(" -l").Append(lib) |> ignore
                    sb.Append(" -lc") |> ignore
                    sb.ToString()
                let linkCmd =
                    sprintf "-d Ubuntu -- bash -lc '~/.local/toolchains/llvm-23.1.3/bin/ld.lld --dynamic-linker=/lib64/ld-linux-x86-64.so.2 -L/lib/x86_64-linux-gnu -L/usr/lib/x86_64-linux-gnu /usr/lib/x86_64-linux-gnu/crt1.o /usr/lib/x86_64-linux-gnu/crti.o \"%s\"%s%s /usr/lib/x86_64-linux-gnu/crtn.o -o \"%s\" && chmod +x \"%s\"'"
                        wslObj extraFlags libFlags wslElf wslElf
                match runProcessBytes "wsl.exe" linkCmd Array.empty 30000 with
                | Error e -> Error (sprintf "WSL dynamic ld.lld failed: %s" e)
                | Ok _ -> Ok ()
        finally
            try if File.Exists(objPath) then File.Delete(objPath) with _ -> ()

    /// Compile and run a dynamically-linked Linux x86_64 ELF binary with CLI arguments in WSL2.
    let compileAndRunLinuxDynamicElfWithArgs (tools: NativeTools) (llvmIr: string) (libs: string[]) (cliArgs: string[]) (workDir: string) : Result<NativeRunResult, string> =
        let tempDir =
            if String.IsNullOrWhiteSpace(workDir) then
                Path.Combine(Path.GetTempPath(), "phg_dynelf_" + Guid.NewGuid().ToString("N"))
            else workDir
        let createdDir = not (Directory.Exists(tempDir))
        if createdDir then Directory.CreateDirectory(tempDir) |> ignore
        let elfPath = Path.Combine(tempDir, "module.elf")
        try
            match buildLinuxDynamicElf tools llvmIr libs Array.empty elfPath with
            | Error e -> Error e
            | Ok () ->
                let wslElf = toWslPath elfPath
                let argStr =
                    let sb = StringBuilder()
                    for a in cliArgs do
                        let escaped = a.Replace("'", "'\"'\"'")
                        sb.Append(" '").Append(escaped).Append('\'') |> ignore
                    sb.ToString()
                let runCmd = sprintf "-d Ubuntu -- bash -lc '\"%s\"%s'" wslElf argStr
                runExecutableCapture "wsl.exe" runCmd 15000
        finally
            try
                if File.Exists(elfPath) then File.Delete(elfPath)
                if createdDir && Directory.Exists(tempDir) then Directory.Delete(tempDir, true)
            with _ -> ()

    /// Compile LLVM IR to a hosted dynamically-linked Linux x86_64 ELF binary via `LLVM-C.dll` + WSL `ld.lld`
    /// against real system shared libraries (e.g. `libc`, `libsqlite3.so`, zero `clang`!), execute it in WSL2,
    /// and return exact `ExitCode` + `Stdout`.
    let compileAndRunLinuxDynamicElf (tools: NativeTools) (llvmIr: string) (libs: string[]) (workDir: string) : Result<NativeRunResult, string> =
        compileAndRunLinuxDynamicElfWithArgs tools llvmIr libs Array.empty workDir

    /// Compile 32-bit LLVM IR (`index-bitwidth=32`, `PlatformProfile.Mcu32`) to a real bare-metal
    /// ARM Cortex-M33 (`thumbv8m.main-none-eabihf`) ELF32 object file and verify ELF32 + `EM_ARM` header.
    let compileArmCortexM33Object (tools: NativeTools) (llvmIr: string) (workDir: string) : Result<byte[], string> =
        let tempDir =
            if String.IsNullOrWhiteSpace(workDir) then
                Path.Combine(Path.GetTempPath(), "phg_arm_" + Guid.NewGuid().ToString("N"))
            else workDir
        let createdDir = not (Directory.Exists(tempDir))
        if createdDir then Directory.CreateDirectory(tempDir) |> ignore
        let objPath = Path.Combine(tempDir, "cortex_m33.o")
        try
            let struct (patchedIr, _) = patchFreestandingStubs llvmIr false true
            match LlvmCBridge.emitObjectFile tools.LlvmCDllPath patchedIr "thumbv8m.main-none-eabihf" "cortex-m33" objPath with
            | Error e -> Error e
            | Ok () ->
                let bytes = File.ReadAllBytes(objPath)
                if bytes.Length < 52 then
                    Error $"ARM ELF object too short ({bytes.Length} bytes)"
                elif bytes.[0] <> 0x7Fuy || bytes.[1] <> byte 'E' || bytes.[2] <> byte 'L' || bytes.[3] <> byte 'F' then
                    Error "Invalid ELF magic in Cortex-M33 object"
                elif bytes.[4] <> 1uy then
                    Error $"Expected ELFCLASS32 (1), got {bytes.[4]}"
                elif bytes.[5] <> 1uy then
                    Error $"Expected little-endian ELFDATA2LSB (1), got {bytes.[5]}"
                else
                    let eMachine = int bytes.[18] ||| (int bytes.[19] <<< 8)
                    if eMachine <> 40 then
                        Error $"Expected e_machine = EM_ARM (40), got {eMachine}"
                    else
                        Ok bytes
        finally
            try
                if File.Exists(objPath) then File.Delete(objPath)
                if createdDir && Directory.Exists(tempDir) then Directory.Delete(tempDir, true)
            with _ -> ()

    let private cvc5Sync = obj ()
    let mutable private persistentCvc5Enabled = false
    let mutable private cvc5Proc : Process option = None
    let private cvc5Sentinel = "__PHG_CVC5_DONE__"
    let private cvc5SentinelCmd = Encoding.UTF8.GetBytes("\n(echo \"__PHG_CVC5_DONE__\")\n")

    let private stopCvc5Unlocked () =
        match cvc5Proc with
        | Some p ->
            cvc5Proc <- None
            try
                if not p.HasExited then
                    try
                        let exitCmd = "(exit)\n"B
                        p.StandardInput.BaseStream.Write(exitCmd, 0, exitCmd.Length)
                        p.StandardInput.BaseStream.Flush()
                        p.StandardInput.Close()
                    with _ -> ()
                    if not (p.WaitForExit(500)) then
                        try p.Kill(true) with _ -> ()
            with _ -> ()
            try p.Dispose() with _ -> ()
        | None -> ()

    let private tryFindNativeWinCvc5 () : string option =
        let localApp = Environment.GetFolderPath(Environment.SpecialFolder.LocalApplicationData)
        let cands =
            [| if not (String.IsNullOrEmpty localApp) then
                   Path.Combine(localApp, "Composer", "toolchains", "cvc5-1.3.0", "bin", "cvc5.exe")
               @"C:\tools\cvc5\cvc5-1.3.0\bin\cvc5.exe"
               @"C:\tools\cvc5\bin\cvc5.exe" |]
        cands |> Array.tryFind File.Exists

    let private resolveCvc5Command () : string * string =
        if RuntimeInformation.IsOSPlatform(OSPlatform.Windows) then
            match tryFindNativeWinCvc5 () with
            | Some nativeExe -> nativeExe, "--lang=smt2"
            | None -> "wsl.exe", "-d Ubuntu -- bash -lc '~/.local/toolchains/cvc5-1.3.0/bin/cvc5 --lang=smt2'"
        else
            let p = Path.Combine(Environment.GetFolderPath(Environment.SpecialFolder.UserProfile), ".local", "toolchains", "cvc5-1.3.0", "bin", "cvc5")
            p, "--lang=smt2"

    let private ensureCvc5Unlocked () : Result<Process, string> =
        match cvc5Proc with
        | Some p when not p.HasExited -> Ok p
        | _ ->
            stopCvc5Unlocked ()
            let exe, args = resolveCvc5Command ()
            try
                let psi = ProcessStartInfo(exe, args)
                psi.UseShellExecute <- false
                psi.CreateNoWindow <- true
                psi.RedirectStandardInput <- true
                psi.RedirectStandardOutput <- true
                psi.RedirectStandardError <- true
                let p = new Process()
                p.StartInfo <- psi
                if not (p.Start()) then
                    p.Dispose()
                    Error (sprintf "Failed to start persistent cvc5 (%s)" exe)
                else
                    // Drain stderr asynchronously so it never blocks the pipe
                    p.BeginErrorReadLine()
                    cvc5Proc <- Some p
                    Ok p
            with ex ->
                Error (sprintf "Persistent cvc5 start error: %s" ex.Message)

    /// Enable persistent warm `cvc5-1.3.0` stdin/stdout session (used by resident build daemons).
    let enablePersistentCvc5 () : unit =
        lock cvc5Sync (fun () -> persistentCvc5Enabled <- true)

    /// Pre-warm the persistent `cvc5-1.3.0` worker process (sends a no-op echo round-trip).
    let warmupCvc5Persistent () : Result<unit, string> =
        lock cvc5Sync (fun () ->
            persistentCvc5Enabled <- true
            match ensureCvc5Unlocked () with
            | Error e -> Error e
            | Ok p ->
                try
                    p.StandardInput.BaseStream.Write(cvc5SentinelCmd, 0, cvc5SentinelCmd.Length)
                    p.StandardInput.BaseStream.Flush()
                    let mutable doneFlag = false
                    while not doneFlag do
                        let line = p.StandardOutput.ReadLine()
                        if isNull line then
                            stopCvc5Unlocked ()
                            doneFlag <- true
                        elif line.Trim().Trim('"') = cvc5Sentinel then
                            doneFlag <- true
                    Ok ()
                with ex ->
                    stopCvc5Unlocked ()
                    Error (sprintf "Persistent cvc5 warmup failed: %s" ex.Message))

    /// Cleanly shut down any persistent warm `cvc5` worker process.
    let shutdownCvc5Persistent () : unit =
        lock cvc5Sync (fun () ->
            persistentCvc5Enabled <- false
            stopCvc5Unlocked ())

    /// Verify Phase 3 `PhgSmtEmitter` SMT-LIB2 output via persistent warm `cvc5-1.3.0` stdin/stdout session.
    let verifySmtWithCvc5Persistent (smtBytes: byte[]) : Result<string[], string> =
        if smtBytes.Length = 0 then Ok Array.empty
        else
            lock cvc5Sync (fun () ->
                match ensureCvc5Unlocked () with
                | Error e -> Error e
                | Ok p ->
                    try
                        p.StandardInput.BaseStream.Write(smtBytes, 0, smtBytes.Length)
                        p.StandardInput.BaseStream.Write(cvc5SentinelCmd, 0, cvc5SentinelCmd.Length)
                        p.StandardInput.BaseStream.Flush()
                        let results = ResizeArray<string>()
                        let mutable doneFlag = false
                        let mutable eofError = false
                        while not doneFlag do
                            let line = p.StandardOutput.ReadLine()
                            if isNull line then
                                eofError <- true
                                doneFlag <- true
                            else
                                let trimmed = line.Trim()
                                if trimmed.Trim('"') = cvc5Sentinel then
                                    doneFlag <- true
                                elif trimmed.Length > 0 then
                                    results.Add(trimmed)
                        if eofError then
                            stopCvc5Unlocked ()
                            Error "Persistent cvc5 worker terminated unexpectedly"
                        else
                            Ok (results.ToArray())
                    with ex ->
                        stopCvc5Unlocked ()
                        Error (sprintf "Persistent cvc5 query failed: %s" ex.Message))

    /// Verify Phase 3 `PhgSmtEmitter` SMT-LIB2 output using pinned `cvc5-1.3.0`
    /// (automatically uses the persistent warm worker when enabled by a resident daemon).
    let verifySmtWithCvc5 (smtBytes: byte[]) : Result<string[], string> =
        if persistentCvc5Enabled then
            verifySmtWithCvc5Persistent smtBytes
        else
            let exe, args = resolveCvc5Command ()
            match runProcessBytes exe args smtBytes 30000 with
            | Error e -> Error e
            | Ok (outBytes, _) ->
                let txt = Encoding.UTF8.GetString(outBytes)
                let lines =
                    txt.Split([| '\r'; '\n' |], StringSplitOptions.RemoveEmptyEntries)
                    |> Array.map (fun s -> s.Trim())
                Ok lines
