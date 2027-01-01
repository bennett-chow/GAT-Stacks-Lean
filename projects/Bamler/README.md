[GAT Stacks Lean](../../README.md) · [Ricci Flow](../../ricci-flow/README.md) · [Source credits](../CREDITS.md)

# Regular points in limits of Ricci flows

**Selected results formalized in Lean**  
Bennett Chow and Peng Lu, with supporting code by Ayush Khaitan

Bamler’s structure theory asks where a limiting metric flow admits smooth space-time charts. This development treats parts of that problem.

[Read the Lean source](RicciFlow/Bamler/Spacetime/InteriorManifold.lean)

## Earlier work

Peng Lu adapted Jonathan Ho’s [Prékopa–Leindler proof](RicciFlow/Analysis/Euclidean/Isoperimetric/PrekopaLeindler.lean) from the [isoperimetric project](https://github.com/hojonathanho/isoperimetric/tree/29768f8beeaf17295cdf3853d37da35d7e2b0a5f). Ayush Khaitan and Bennett Chow contributed the [continuity argument for closed time slices](RicciFlow/Bamler/MetricFlow/ClosedSliceContinuity.lean).

Through DifferentialGeometry, this edition imports [DeGiorgi modules](RicciFlow/Analysis/Integration/PoincareBall.lean#L6) from Scott Armstrong and Julia Kempe’s project.

[DifferentialGeometry source notices](https://github.com/qinz1yang/differential-geometry/blob/10ddf1ae376ca4679fbeca5631e37de9f1a32342/NOTICE) · [Related work](../CREDITS.md#heat-flow-and-metric-limits) · [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/)

## Source edition

The recorded toolchain is [leanprover/lean4:v4.35.0-rc3](lean-toolchain). The [Lake manifest](lake-manifest.json) gives the dependency versions. The [source hashes](SHA256SUMS) identify this copy. The [publication record](COMMENT-CHANGES.tsv) identifies comment or notice changes. See the [scope and credits](../CREDITS.md) for upstream work and licensing. This publication adds no new proof verification.
