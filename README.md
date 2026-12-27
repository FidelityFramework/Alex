# Alex

Alex is the thin, passive middle end of the Fidelity Framework. Its pure-Clef library ([`src/Alex/Alex.fidproj`](src/Alex/Alex.fidproj)) traverses an immutable, settled `Fidelity.PHG` revision and witnesses it into generalized portable operational MLIR dialects (`func`, `scf`, `arith`, `memref`, `index`) alongside companion proof-dialect operations. Composer then verifies post-flattening that every settled invariant holds on the lowered operational MLIR before any backend leg runs target-specific lowering (`LLVM`, `GPU`, `MLIR-AIE`, `CIRCT`/`VHDL`, `JSIR`).

## Architectural Role

- **Strictly passive witnessing (`ALEX001` through `ALEX004`):** Alex depends only on `Fidelity.PHG`. It performs zero type inference, zero width or representation selection, zero compiler-service queries, zero LLVM dialect emission, and zero MLIR-to-MLIR rewriting. Any fact Alex lacks belongs upstream in Baker and `Fidelity.PHG`.
- **Dual witnessing without emitter trust:** Lowering the settled PHG into generalized operational MLIR together with companion proof-dialect operations enables immediate post-flattening re-discharge directly against the lowered operational IR (`Obligation_Residency_Design` §5), rather than trusting the emitter or bypassing the middle end.
- **Current self-hosted state:** Operational MLIR witnessing is implemented across the six pure-Clef modules below; porting and generalizing companion proof-dialect emission from the earlier prototype to match the full invariant surface of the realigned front-end proof kernel is actively tracked under [Milestone #50: Proofs to the boundary](https://forge.brdpt.dev/FidelityFramework/Alex/milestone/50).

## Module Layout

| File | Responsibility |
|---|---|
| [`src/Alex/MlirByteWriter.clef`](src/Alex/MlirByteWriter.clef) | Byte-buffer MLIR serialization and exhaustive type/width encoding |
| [`src/Alex/MlirLeafInliner.clef`](src/Alex/MlirLeafInliner.clef) | Passive reads of settled PHG ownership provenance and guarded algebraic witnesses |
| [`src/Alex/MlirPatterns.clef`](src/Alex/MlirPatterns.clef) | Composable structural MLIR patterns over settled PHG forms |
| [`src/Alex/MlirWitnesses.clef`](src/Alex/MlirWitnesses.clef) | Huet-zipper traversal witnessing settled PHG nodes into portable operational MLIR |
| [`src/Alex/MlirRuntimeHelpers.clef`](src/Alex/MlirRuntimeHelpers.clef) | Runtime helper declarations matching settled PHG calling and allocation contracts |
| [`src/Alex/MlirCguEmitter.clef`](src/Alex/MlirCguEmitter.clef) | Codegen-unit assembly, C-ABI forwarding wrappers, and top-level MLIR emission |

## Specification, Wiki, and Proofs

- **Normative Specification:** [backend-lowering-architecture.md](https://forge.brdpt.dev/FidelityFramework/clef-lang-spec/src/branch/main/spec/backend-lowering-architecture.md)
- **Alex Wiki:** [Home](https://forge.brdpt.dev/FidelityFramework/Alex/wiki/Home) and [Companion Proof Witnessing and Pure Clef Architecture](https://forge.brdpt.dev/FidelityFramework/Alex/wiki/Companion-Proof-Witnessing-and-Pure-Clef-Architecture)
- **Active Proof-Witnessing Milestone:** [Proofs to the boundary (#50)](https://forge.brdpt.dev/FidelityFramework/Alex/milestone/50)
- **Mechanized Proofs:** `ClefSpec.Phg.PhgInvariants`, `ClefSpec.EndToEnd.WorkspaceBridge`
- **Agent Rules:** [`AGENTS.md`](AGENTS.md)

## Check the Project

```sh
clef compile src/Alex/Alex.fidproj --check-only
```

The project check is separate from the Alex boundary (`alex-boundary-gate`), extraction-drift (`extraction-drift-gate`), and Composer fixed-point gates. See [`AGENTS.md`](AGENTS.md) for the required verification runners.
