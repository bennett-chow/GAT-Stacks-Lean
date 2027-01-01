[GAT Stacks Lean](../README.md) · [Lower-Dimensional Geometric Topology in Stacks](https://ricciflow.org/sitemap/#lower-dimensional-geometric-topology) · [Acknowledgments](https://ricciflow.org/acknowledgments/#indices)

# Lower-Dimensional Geometric Topology

[Results in Lean](results.md) · Triangulations.

## Lean sources

A topological manifold need not come equipped with a smooth structure. The dimension matters to the existence question.

### Moise’s theorem on smooth structures

**Complete Lean formalization**  
Yuan Liao

Every compact Hausdorff topological three-manifold without boundary admits a smooth structure on its given topology. The formalization follows Moise’s work on geometric topology.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/fd2f07fba4c6c102ba626c59153ad98da8f0d442) · [Theorem in Lean](https://github.com/qinz1yang/differential-geometry/blob/fd2f07fba4c6c102ba626c59153ad98da8f0d442/DifferentialGeometry/Topology/PiecewiseLinear/Moise352Producer.lean#L33) · [Statement in Stacks](https://ricciflow.org/threetheorems/lean-proofs/complete.html#moise)

### Early work on the Moise theorem

**Historical source**  
Bennett Chow and the DifferentialGeometry contributors

These supporting modules concern convex sets, piecewise linear maps and topology. Yuan Liao carried out the subsequent formalization of the smoothability theorem for compact three-manifolds without boundary.

[GitHub repository](../projects/EarlyMoise/README.md) · [Source in Lean](../projects/EarlyMoise/DifferentialGeometry/Analysis/Convex/Polyhedral.lean) · [Earlier work](../projects/EarlyMoise/README.md#earlier-work)

### An early Poincaré statement

**Statement only**  
Bennett Chow, with Claude assistance

The proposed conclusion is a homeomorphism with the three-sphere. This file leaves the proof unfinished. See the separate completed Hamilton–Perelman formalization.

[GitHub repository](../projects/PCSetup/README.md) · [Source in Lean](../projects/PCSetup/PCLean/Main/Poincare.lean) · [Earlier work](../projects/PCSetup/README.md#earlier-work)

### Smoothability and intersection forms

**Selected results formalized in Lean**  
Bennett Chow and Peng Lu, with supporting code by the DifferentialGeometry and Tau Ceti contributors

Assuming Donaldson diagonalization and the spin 11/8 conjecture, a smoothing of a closed simply connected topological four-manifold forces its intersection form onto the given list. The full converse remains open here.

[GitHub repository](../projects/Smoothability/README.md) · [Source in Lean](../projects/Smoothability/Continuation/AdmissibleIntersectionForms/Classification.lean#L44) · [Earlier work](../projects/Smoothability/README.md#earlier-work)

[Source credits and versions](../projects/CREDITS.md)
