[GAT Stacks Lean](../README.md) · [Kähler–Ricci Flow](README.md) · [Proofs by subject](https://ricciflow.org/threetheorems/lean-proofs/#lean-kahler-ricci-flow)

# Kähler–Ricci Flow in Lean

Ricci flow evolves a real Riemannian metric. To view the evolving metrics as Kähler forms we need to know that the original complex structure still works.

## Kähler metrics under the flow

<a name="lean-preservation-theorem"></a>

### [Preservation of the Kähler condition](https://ricciflow.org/threetheorems/foundations/kahler-ricci-flow/kahler-preservation.html#preservation-theorem)

**Complete Lean formalization**

Yuan Liao with assistance from Claude, building on code by Bennett Chow and Peng Lu

For a Ricci flow on a compact complex manifold that starts at a Kähler metric, the metric at every later time in the interval is Kähler for the original complex structure.

[GitHub repository](https://github.com/bennett-chow/calabi-yau-by-kahler-ricci-flow/tree/29ff62099043df6dced2cea0a1863d1fe751d156) · [Paper](https://arxiv.org/abs/2611.12800) · [Theorem in Lean](https://github.com/bennett-chow/calabi-yau-by-kahler-ricci-flow/blob/29ff62099043df6dced2cea0a1863d1fe751d156/RicciFlow/Geometry/Flow/RicciFlow/KahlerPreservationAssembly.lean#L936) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#kahler-preservation) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/kahler-ricci-flow/kahler-preservation.html#lean-preservation-theorem)

- [`kahlerPreservation`](https://github.com/bennett-chow/calabi-yau-by-kahler-ricci-flow/blob/29ff62099043df6dced2cea0a1863d1fe751d156/RicciFlow/Geometry/Flow/RicciFlow/KahlerPreservationAssembly.lean#L936) in `KahlerPreservationAssembly.lean`
- [`KahlerPreservation`](https://github.com/bennett-chow/calabi-yau-by-kahler-ricci-flow/blob/29ff62099043df6dced2cea0a1863d1fe751d156/RicciFlow/Geometry/Kahler/PreservationDefects.lean#L100) in `PreservationDefects.lean`

## Earlier work

Bennett Chow and Yuan Liao wrote the mathematical argument for Calabi–Yau by Kähler–Ricci flow. Yuan Liao carried out the Claude-assisted formalization. Bennett Chow and Peng Lu contributed earlier analysis, heat equation and geometry code. See the [authors’ record](https://github.com/bennett-chow/calabi-yau-by-kahler-ricci-flow/blob/29ff62099043df6dced2cea0a1863d1fe751d156/README.md#credits) for the origin of the module headers and the roles of DifferentialGeometry and Mathlib.

We thank the Lean and Mathlib communities and the maintainers of these libraries. See [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/).

## Verify locally

Each link identifies a source revision. In a fresh checkout with Git and Elan, use the recorded toolchain and dependencies. Choose the module containing the declaration above. These are instructions for reproducing a build. This guide reports no new build or kernel check.

### calabi-yau-by-kahler-ricci-flow

```sh
git clone https://github.com/bennett-chow/calabi-yau-by-kahler-ricci-flow.git
cd calabi-yau-by-kahler-ricci-flow
git checkout --detach 29ff62099043df6dced2cea0a1863d1fe751d156
lake build +RicciFlow.Geometry.Flow.RicciFlow.KahlerPreservationAssembly
lake build +RicciFlow.Geometry.Kahler.PreservationDefects
```
