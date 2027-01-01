[GAT Stacks Lean](../../README.md) · [Geometric Analysis](../../geometric-analysis/README.md) · [Source credits](../CREDITS.md)

# Hodge decomposition and index formulas

**Selected results formalized in Lean**  
Ayush Khaitan and Bennett Chow

On a compact Riemannian manifold without boundary a smooth form splits into harmonic, exact and coexact parts. This library also contains the four-dimensional Euler and signature formulas.

[Read the Lean source](IndexTheory/Hodge/SmoothHodgeTheorem.lean)

## Earlier work

This edition draws on the DifferentialGeometry contributors’ work on [covariant derivatives of alternating tensors](IndexTheory/Analysis/GaussianColumnResidualBoundDeg.lean#L5). Through DifferentialGeometry, this edition imports [homology code](HirzebruchSignature/evidence/lean/TopologyProbe.lean#L1) from the CanonicalTopology project of Ayush Khaitan and its contributors.

[DifferentialGeometry source notices](https://github.com/qinz1yang/differential-geometry/blob/7db0890ae8b8a4803caf7d81b52bf70c072591c5/NOTICE) · [Related work](../CREDITS.md#topology-and-index-theory) · [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/)

## Source edition

The recorded toolchain is [leanprover/lean4:v4.35.0-rc3](lean-toolchain). The [Lake manifest](lake-manifest.json) gives the dependency versions. The [source hashes](SHA256SUMS) identify this copy. See the [scope and credits](../CREDITS.md) for upstream work and licensing. This publication adds no new proof verification.
