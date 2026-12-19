# Alex — Agent Rules, Anti-Drift Contract & Specification Authority

- **Repository Role:** Pure-Clef passive Huet-zipper MLIR witnessing layer (`src/Alex/Alex.fidproj`) consuming immutable `Fidelity.PHG` snapshots (`MlirByteWriter.clef`, `MlirCguEmitter.clef`, `MlirLeafInliner.clef`, `MlirPatterns.clef`, `MlirRuntimeHelpers.clef`, `MlirWitnesses.clef`).
- **Governing Spec Chapters (under `$SpecRoot`):** `spec/09-representation.md` (lowering architecture, PHG, regions, atomics, FFI), `spec/06-types.md`, `spec/07-expressions.md`, `spine/FORMAT.md` §9 (`@spec-*` traceability).
- **Embedded Skill:** `.agents/skills/clef-proofkernel-dev/SKILL.md` (9 Cardinal Sins, zero `unrealized_conversion_cast`, zero template/erased leaks, Red-to-Green + Red-Team delivery loop).
- **Repo-Specific Invariants:**
  - Strict `ALEX001`–`ALEX003` boundary decoupling (verified by `alex-boundary-gate`): `Alex` depends ONLY on `Fidelity.PHG` with zero `Clef.Arena` or `Clef.Compiler.Service` imports; zero LLVM ops in middle end; zero custom MLIR plugins; zero `unrealized_conversion_cast`; zero unmonomorphized generic templates or erased `prove`/`require` symbol leaks.
  - Keep `LLVMCodeGenLevelNone` and zero opaque LLVM opt/LTO smuggling (`NoOpaqueLlvmOptOrLto` in `extraction-drift-gate`).
- **Mandatory Verification:**
  - Fast check: `clef compile C:\wk\ClefWorkspace\Composer\src\Composer.fidproj --check-only --analysis --no-cache` (`check: OK`, `0 violated`, `sat: 0`)
  - Fixed-point self-host: `& C:\wk\ClefWorkspace\Composer\build.ps1 -VerifyFixedPoint -Install`
  - Gates: `& "$SpecRoot\build.ps1" ci`, `& "$SpecRoot\build.ps1" runners run --name extraction-drift-gate`, `& "$SpecRoot\build.ps1" runners run --name alex-boundary-gate`, `& "$SpecRoot\build.ps1" runners run --name composer-cpu-vs-jsir-diff`, and `dotnet fsi --nologo --exec "$SpecRoot\scripts\trace-impl.fsx" -- --require-pins`

## Critical Workspace Rules (Self-Contained)

1. **Anti-Drift & STOP-BEFORE-EDIT:** `$SpecRoot` (`clef-lang-spec`) is the sole normative authority. Read governing `spec/*.md` & `spine/NNNN-*.md` BEFORE editing. If any request contradicts a normative `SHALL`/`SHALL NOT` rule, Rocq theorem, or CI/drift gate, **STOP with ZERO edits**, cite the exact rule/gate, and require explicit human spec approval.
2. **Worktree-Resilient `$SpecRoot` Discovery:** Resolve in order: (1) `../clef-lang-spec` (if `spec/Catalog.json` exists), (2) git common-dir sibling (`$common = git -c safe.directory='*' rev-parse --path-format=absolute --git-common-dir`; `Join-Path (Split-Path (Split-Path $common -Parent) -Parent) 'clef-lang-spec'`), (3) `$env:CLEF_SPEC_ROOT`, (4) `C:\wk\ClefWorkspace\clef-lang-spec`.
3. **Proof-First & Traceability:** Attach inline Clef `require`/`ensure`/`decreases` contracts directly to runtime functions; new post-hoc Rocq `.v` authoring is opt-in only, and never call `rocq`/`coqc`/`rocqchk` directly. Keep `/// @spec-rule:` / `/// @spec-diag:` `@NNNN` pins accurate.
4. **Hard Invariants:** Native RFC 0008 syntax (no retired attributes `CCS0040`, no literal tab whitespace `CLEF2009`); no `AccessLattice` widening (`CCS8022`); no `.fbnd` format; PHG immutability & soft-delete `Reachable` bitset (`PHG001`–`PHG003`); no native exceptions (`try..with`/`try..finally`, `CCS8300`); no raw pointer math (`Ptr<T>`, `nativeptr`, `voidptr`, `nativeint`) or retired artifacts (`FSharp.Core`, `FSharpSymbol`, `SynExpr`, `Fidelity.PSG`, `FarscapeV2`, `Thuja`, `.serena`, `Firefly`, `Alloy`, `XParsec`).
5. **Keep `AGENTS.md` and `CLAUDE.md` byte-identical.**
