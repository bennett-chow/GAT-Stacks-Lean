[GAT Stacks Lean](../README.md) · [Lower-Dimensional Geometric Topology](README.md) · [Proofs by subject](https://ricciflow.org/threetheorems/lean-proofs/#lean-lower-dimensional-geometric-topology)

# Lower-Dimensional Geometric Topology in Lean

How does a topological three-manifold give rise to a finite simplicial complex? A piecewise linear atlas supplies the transition maps needed to triangulate.

## Triangulations

<a name="lean-finite-triangulation"></a>

### [Triangulating a closed three-manifold](https://ricciflow.org/threetheorems/foundations/degree-under-finite-covers/smooth-triangulation.html#statement)

**Selected results formalized in Lean**

GAT Stacks contributors, using Yuan Liao’s work on Moise’s theorem

For a nonempty compact topological three-manifold the source gives a finite combinatorial triangulation with sphere links. The reading also describes incidences around edges and faces.

[GitHub repository](https://github.com/bennett-chow/GAT-Stacks-Lean/tree/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/Readings) · [Results in Lean](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/Readings/foundations/smooth-starting-metric/lean/ThreeManifoldCharts.lean#L133) · [Verify locally](https://ricciflow.org/threetheorems/foundations/smooth-starting-metric/lean/three-manifold-charts.html#run) · [Code credits](https://ricciflow.org/acknowledgments/#project-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/degree-under-finite-covers/smooth-triangulation.html#lean-finite-triangulation)

- [`finite_triangulation`](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/Readings/foundations/smooth-starting-metric/lean/ThreeManifoldCharts.lean#L133) in `ThreeManifoldCharts.lean`

## Earlier work

The Codex-assisted Stacks file uses Yuan Liao’s development of Moise’s theorem. The [guide to the triangulation](https://ricciflow.org/threetheorems/foundations/smooth-starting-metric/lean/three-manifold-charts.html#triangulation) traces the construction to its piecewise linear sources.

We thank the Lean and Mathlib communities and the maintainers of these libraries. See [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/).

## Verify locally

Each link identifies a source revision. In a fresh checkout with Git and Elan, use the recorded toolchain and dependencies. Choose the module containing the declaration above. These are instructions for reproducing a build. This guide reports no new build or kernel check.

Use the [three-manifold guide](https://ricciflow.org/threetheorems/foundations/smooth-starting-metric/lean/three-manifold-charts.html#run) for the separate source file, its dependency and the axiom checks.
