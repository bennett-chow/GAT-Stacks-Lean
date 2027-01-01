[GAT Stacks Lean](../../README.md) · [Geometric Analysis](../../geometric-analysis/README.md) · [Source credits](../CREDITS.md)

# Euler characteristic and curvature

**Selected results formalized in Lean**  
IndexTheory contributors, including Ayush Khaitan and Bennett Chow

The closed formula expresses the Euler characteristic as a curvature integral. Applying such a formula on a noncompact end requires control of the boundary contribution.

[Read the Lean source](IndexTheory/Geometry/ClosedChernGaussBonnet.lean)

## Earlier work

This edition draws on the DifferentialGeometry contributors’ work on [pullbacks of exterior forms](IndexTheory/Geometry/AngularNumeratorOne.lean#L6). Through DifferentialGeometry, this edition imports [homology code](HirzebruchSignature/evidence/lean/TopologyProbe.lean#L1) from the CanonicalTopology project of Ayush Khaitan and its contributors.

[DifferentialGeometry source notices](https://github.com/qinz1yang/differential-geometry/blob/fd2f07fba4c6c102ba626c59153ad98da8f0d442/NOTICE) · [Related work](../CREDITS.md#topology-and-index-theory) · [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/)

## Source edition

The recorded toolchain is [leanprover/lean4:v4.35.0-rc3](lean-toolchain). The [Lake manifest](lake-manifest.json) gives the dependency versions. The [source hashes](SHA256SUMS) identify this copy. See the [scope and credits](../CREDITS.md) for upstream work and licensing. This publication adds no new proof verification.
