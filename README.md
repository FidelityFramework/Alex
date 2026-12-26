# Alex

Alex translates a published `Fidelity.PHG` revision into portable MLIR for the Clef compiler. Its [Clef project](src/Alex/Alex.fidproj) consumes the facts settled by the compiler service. Composer handles target-specific lowering.

## Specification & Proofs

- **Normative Specification:** [backend-lowering-architecture.md](https://forge.brdpt.dev/FidelityFramework/clef-lang-spec/src/branch/main/spec/backend-lowering-architecture.md)
- **Mechanized Proofs:** `ClefSpec.Phg.PhgInvariants`, `ClefSpec.EndToEnd.WorkspaceBridge`
- **Agent Rules:** [`AGENTS.md`](AGENTS.md)

## Check the project

```sh
clef compile src/Alex/Alex.fidproj --check-only
```

The project check is separate from the Alex boundary and Composer fixed-point gates. See [AGENTS.md](AGENTS.md) for the required gates. Running them requires a compatible specification checkout with the referenced verification runners.
