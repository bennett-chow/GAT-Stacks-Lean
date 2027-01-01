[GAT Stacks Lean](../../README.md) · [Ricci Solitons](../../ricci-solitons/README.md) · [Source credits](../CREDITS.md)

# Sublevel sets and asymptotic volume

**Selected results formalized in Lean**  
Bennett Chow and Peng Lu

The project studies sublevel flux, volume asymptotics and model energy bounds. The direct Fang–Li curvature-radius estimate remains open in this edition.

[Read the Lean source](RicciFlow/Geometry/Metric/RicciSoliton/AsymptoticVolume.lean)

## Earlier work

Peng Lu adapted Jonathan Ho’s [Prékopa–Leindler proof](RicciFlow/Analysis/Euclidean/Isoperimetric/PrekopaLeindler.lean) from the [isoperimetric project](https://github.com/hojonathanho/isoperimetric/tree/29768f8beeaf17295cdf3853d37da35d7e2b0a5f). Ayush Khaitan and Bennett Chow contributed the [continuity argument for closed time slices](RicciFlow/Bamler/MetricFlow/ClosedSliceContinuity.lean).

Through DifferentialGeometry, this edition imports [DeGiorgi modules](RicciFlow/Analysis/Integration/PoincareBall.lean#L6) from Scott Armstrong and Julia Kempe’s project.

[DifferentialGeometry source notices](https://github.com/qinz1yang/differential-geometry/blob/10ddf1ae376ca4679fbeca5631e37de9f1a32342/NOTICE) · [Related work](../CREDITS.md#heat-flow-and-metric-limits) · [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/)

## Source edition

The recorded toolchain is [leanprover/lean4:v4.35.0-rc3](lean-toolchain). The [Lake manifest](lake-manifest.json) gives the dependency versions. The [source hashes](SHA256SUMS) identify this copy. The [publication record](COMMENT-CHANGES.tsv) identifies comment or notice changes. See the [scope and credits](../CREDITS.md) for upstream work and licensing. This publication adds no new proof verification.
