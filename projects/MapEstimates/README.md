[GAT Stacks Lean](../../README.md) · [Geometric Analysis](../../geometric-analysis/README.md) · [Source credits](../CREDITS.md)

# Cubical estimates for harmonic maps

**Selected results formalized in Lean**  
HarmonicMaps contributors, with Claude assistance

The faces of small cubes organize the local estimates. This earlier development concerns the approach to Theorem 5.5 of Chow, Jiang and Naber. The full theorem remains open in this edition.

[Read the Lean source](HarmonicMaps/Geometry/CubicalFaces.lean)

## Earlier work

The [local weak gradient proof](HarmonicMaps/Analysis/Sobolev/Locality.lean#L19-L33) adapts the partition of unity argument from Scott Armstrong and Julia Kempe’s DeGiorgi project through DifferentialGeometry. For the [image of the critical set](HarmonicMaps/MeasureTheory/CriticalImage.lean#L16-L31), the partition and exhaustion argument comes from Sébastien Gouëzel’s Mathlib proof. The estimate in arbitrary codimension is a separate step.

[DifferentialGeometry source notices](https://github.com/qinz1yang/differential-geometry/blob/10ddf1ae376ca4679fbeca5631e37de9f1a32342/NOTICE) · [Related work](../CREDITS.md#sobolev-spaces-and-harmonic-maps) · [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/)

## Source edition

The recorded toolchain is [leanprover/lean4:v4.35.0-rc3](lean-toolchain). The [Lake manifest](lake-manifest.json) gives the dependency versions. The [source hashes](SHA256SUMS) identify this copy. See the [scope and credits](../CREDITS.md) for upstream work and licensing. This publication adds no new proof verification.
