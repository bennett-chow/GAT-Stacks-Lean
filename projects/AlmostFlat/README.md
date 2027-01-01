[GAT Stacks Lean](../../README.md) · [Riemannian Geometry](../../riemannian-geometry/README.md) · [Source credits](../CREDITS.md)

# The Gromov–Ruh almost flat manifolds theorem

**Complete Lean formalization**

Bennett Chow, with supporting code by Hongzhou Lin and Sébastien Gouëzel

A nonempty closed connected smooth manifold is diffeomorphic to an infranilmanifold if and only if it admits almost flat metrics for every positive tolerance. In one direction it suffices to take one metric below the threshold for the dimension. In the other, the same affine quotient supplies metrics for all tolerances.

[GitHub repository](https://github.com/bennett-chow/GAT-Stacks-Lean/tree/ac4d56a7302456810d0f792b8e7d81609f13709f/projects/AlmostFlat) · [Theorem in Lean](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/ac4d56a7302456810d0f792b8e7d81609f13709f/projects/AlmostFlat/RicciFlow/Geometry/Metric/GromovRuhAllDimensions.lean#L80-L92) · [Proof guide](https://ricciflow.org/threetheorems/riemannian-geometry/collapsing-geometry/almost-flat/lean/#equivalence) · [Verify locally](https://ricciflow.org/threetheorems/riemannian-geometry/collapsing-geometry/almost-flat/lean/#run) · [Statement in Stacks](https://ricciflow.org/threetheorems/riemannian-geometry/collapsing-geometry/almost-flat/#converse)

The [one-metric classification](RicciFlow/Geometry/Metric/GromovRuhAllDimensions.lean#L60) gives the dimension-dependent threshold. The [formal proof guide](https://ricciflow.org/threetheorems/riemannian-geometry/collapsing-geometry/almost-flat/lean/#scope) distinguishes the equivalence from the additional assertions in the written proof.

## Earlier work

The proof adapts Hongzhou Lin’s [commutator contraction argument](RicciFlow/Algebra/Group/CommutatorContraction.lean#L6-L11) and Sébastien Gouëzel’s [construction of smooth invariant vector fields](RicciFlow/Geometry/LieGroup/InvariantTangent.lean#L6-L11).

[DifferentialGeometry source notices](https://github.com/qinz1yang/differential-geometry/blob/10ddf1ae376ca4679fbeca5631e37de9f1a32342/NOTICE) · [Related work](../CREDITS.md#differentialgeometry-and-its-sources) · [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/)

## Source edition

The recorded toolchain is [leanprover/lean4:v4.35.0-rc3](lean-toolchain). The [Lake manifest](lake-manifest.json) gives the dependency versions. The [source hashes](SHA256SUMS) identify this copy. The [publication record](COMMENT-CHANGES.tsv) identifies comment or notice changes. See the [scope and credits](../CREDITS.md) for upstream work and licensing. This publication adds no new proof verification.
