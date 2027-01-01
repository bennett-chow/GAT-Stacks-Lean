[GAT Stacks Lean](../../README.md) · [Gauge Theory](../../gauge-theory/README.md) · [Source credits](../CREDITS.md)

# Donaldson diagonalization

**Selected results formalized in Lean**  
Bennett Chow and Ayush Khaitan

For a closed oriented simply connected smooth four-manifold with definite form, the project assembles diagonalization from the analytic estimates. Ayush Khaitan supplied the smooth Gårding estimate.

[Read the Lean source](IndexTheory/Index/S02aAyush.lean#L31)

## Earlier work

The [free module argument](IndexTheory/Donaldson/PIDFree.lean) is a port of the Tau Ceti contributors’ [proof over a principal ideal domain](https://github.com/TauCetiProject/TauCeti/blob/ded517d0610ae42f20b0103a868c49b4a7f6c6f3/TauCeti/LinearAlgebra/FreeModule/PID.lean). The [multidimensional radial Schwartz lemmas](IndexTheory/Donaldson/External/SpherePacking/ForMathlib/RadialSchwartz/Multidimensional.lean) are due to Sidharth Hariharan, from [Sphere Packing in Lean](https://github.com/math-inc/Sphere-Packing-Lean/tree/1e98fb493088948ca7bbf47d7faed49cc5b39fc4).

Through DifferentialGeometry, this edition imports [homology code](IndexTheory/Index/CechSmallComparison.lean#L2) from the CanonicalTopology project of Ayush Khaitan and its contributors and [DeGiorgi modules](IndexTheory/Index/HermitianSectionH1.lean#L3) from Scott Armstrong and Julia Kempe’s project.

[DifferentialGeometry source notices](https://github.com/qinz1yang/differential-geometry/blob/7db0890ae8b8a4803caf7d81b52bf70c072591c5/NOTICE) · [Related work](../CREDITS.md#topology-and-index-theory) · [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/)

## Source edition

The recorded toolchain is [leanprover/lean4:v4.35.0-rc3](lean-toolchain). The [Lake manifest](lake-manifest.json) gives the dependency versions. The [source hashes](SHA256SUMS) identify this copy. The [publication record](COMMENT-CHANGES.tsv) identifies comment or notice changes. See the [scope and credits](../CREDITS.md) for upstream work and licensing. This publication adds no new proof verification.
