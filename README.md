# Alex

Passive portable-MLIR witnessing middle end for the Clef compiler. Alex observes a single published `Fidelity.PHG` revision and emits target-independent portable MLIR with zero compiler references and zero LLVM dialect lowering.

## Specification & Proofs

- **Normative Specification:** [`../clef-lang-spec/spec/backend-lowering-architecture.md`](../clef-lang-spec/spec/backend-lowering-architecture.md)
- **Mechanized Proofs:** `ClefSpec.Phg.PhgInvariants`, `ClefSpec.EndToEnd.WorkspaceBridge` ([`../clef-lang-spec/theories/`](../clef-lang-spec/theories/))
- **Agent Rules:** [`AGENTS.md`](AGENTS.md)

## Build & Verify

```powershell
clef compile src/Alex/Alex.fidproj --check-only
& ..\clef-lang-spec\build.ps1 runners run --name alex-boundary-gate
& ..\clef-lang-spec\build.ps1 runners run --name composer-selfhost-fixedpoint
```