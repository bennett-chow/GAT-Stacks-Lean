[GAT Stacks Lean](../../README.md) · [Riemannian Geometry](../../riemannian-geometry/README.md) · [Source credits](../CREDITS.md)

# The Gromov–Ruh almost flat manifolds theorem

**Selected results formalized in Lean**  
Bennett Chow, with supporting code by Hongzhou Lin and Sébastien Gouëzel

If the sectional curvature of a closed connected manifold is bounded in absolute value by K and K times the squared diameter is sufficiently small in its dimension, the manifold is diffeomorphic to an infranilmanifold.

[Read the Lean source](RicciFlow/Geometry/Metric/GromovRuhAllDimensions.lean#L60)

## Earlier work

The proof adapts Hongzhou Lin’s [commutator contraction argument](RicciFlow/Algebra/Group/CommutatorContraction.lean#L6-L11) and Sébastien Gouëzel’s [construction of smooth invariant vector fields](RicciFlow/Geometry/LieGroup/InvariantTangent.lean#L6-L11).

[DifferentialGeometry source notices](https://github.com/qinz1yang/differential-geometry/blob/10ddf1ae376ca4679fbeca5631e37de9f1a32342/NOTICE) · [Related work](../CREDITS.md#differentialgeometry-and-its-sources) · [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/)

## Source edition

The recorded toolchain is [leanprover/lean4:v4.35.0-rc3](lean-toolchain). The [Lake manifest](lake-manifest.json) gives the dependency versions. The [source hashes](SHA256SUMS) identify this copy. The [publication record](COMMENT-CHANGES.tsv) identifies comment or notice changes. See the [scope and credits](../CREDITS.md) for upstream work and licensing. This publication adds no new proof verification.
