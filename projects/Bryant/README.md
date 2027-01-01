[GAT Stacks Lean](../../README.md) · [Ricci Solitons](../../ricci-solitons/README.md) · [Source credits](../CREDITS.md)

# Uniqueness of the four-dimensional Bryant soliton

**Conditional Lean result**  
Bennett Chow and Peng Lu

The spherical-end argument assumes positive mass rigidity in the smooth and isolated-orbifold cases. The rigidity input is still required.

[Read the Lean source](RicciFlow/Geometry/Metric/RicciSoliton/Bryant/Four/FromPositiveMass.lean)

## Earlier work

The [compact band argument](RicciFlow/Geometry/Metric/RicciSoliton/Bryant/SphericalEnd/Chart/CompactBandFlow.lean#L11-L23) adapts Ziyang Qin’s proof for ordinary differential equations with linear growth. Peng Lu adapted Jonathan Ho’s [Prékopa–Leindler proof](RicciFlow/Analysis/Euclidean/Isoperimetric/PrekopaLeindler.lean) from the [isoperimetric project](https://github.com/hojonathanho/isoperimetric/tree/29768f8beeaf17295cdf3853d37da35d7e2b0a5f).

Ayush Khaitan and Bennett Chow contributed the [continuity argument for closed time slices](RicciFlow/Bamler/MetricFlow/ClosedSliceContinuity.lean). Through DifferentialGeometry, this edition imports [DeGiorgi modules](RicciFlow/Analysis/Integration/PoincareBall.lean#L6) from Scott Armstrong and Julia Kempe’s project.

[DifferentialGeometry source notices](https://github.com/qinz1yang/differential-geometry/blob/10ddf1ae376ca4679fbeca5631e37de9f1a32342/NOTICE) · [Related work](../CREDITS.md#heat-flow-and-metric-limits) · [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/)

## Source edition

The recorded toolchain is [leanprover/lean4:v4.35.0-rc3](lean-toolchain). The [Lake manifest](lake-manifest.json) gives the dependency versions. The [source hashes](SHA256SUMS) identify this copy. The [publication record](COMMENT-CHANGES.tsv) identifies comment or notice changes. See the [scope and credits](../CREDITS.md) for upstream work and licensing. This publication adds no new proof verification.
