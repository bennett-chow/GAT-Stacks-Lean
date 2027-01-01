[GAT Stacks Lean](../../README.md) · [Geometric Analysis](../../geometric-analysis/README.md) · [Source credits](../CREDITS.md)

# Singular sets of harmonic maps

**Selected results formalized in Lean**  
HarmonicMaps contributors, with Codex and Claude assistance

For stationary maps in the Euclidean setting, the project gives countable rectifiability of the classical strata. The general Riemannian and minimizing-map results require further work.

[Read the Lean source](HarmonicMaps/QuantitativeStratification/EuclideanStratumTheorems.lean#L264)

The mathematical work is by Bennett Chow, Wenshuai Jiang and Aaron Naber. The [earlier development](../MapEstimates) treats the approach to Theorem 5.5.

## Earlier work

The [local weak gradient proof](HarmonicMaps/Analysis/Sobolev/Locality.lean#L19-L33) adapts the partition of unity argument from Scott Armstrong and Julia Kempe’s DeGiorgi project through DifferentialGeometry. For the [image of the critical set](HarmonicMaps/MeasureTheory/CriticalImage.lean#L16-L31), the partition and exhaustion argument comes from Sébastien Gouëzel’s Mathlib proof. The estimate in arbitrary codimension is a separate step.

[DifferentialGeometry source notices](https://github.com/qinz1yang/differential-geometry/blob/10ddf1ae376ca4679fbeca5631e37de9f1a32342/NOTICE) · [Related work](../CREDITS.md#sobolev-spaces-and-harmonic-maps) · [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/)

## Source edition

The recorded toolchain is [leanprover/lean4:v4.35.0-rc3](lean-toolchain). The [Lake manifest](lake-manifest.json) gives the dependency versions. The [source hashes](SHA256SUMS) identify this copy. See the [scope and credits](../CREDITS.md) for upstream work and licensing. This publication adds no new proof verification.
