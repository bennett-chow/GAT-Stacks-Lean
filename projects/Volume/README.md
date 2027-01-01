[GAT Stacks Lean](../../README.md) · [Ricci Solitons](../../ricci-solitons/README.md) · [Source credits](../CREDITS.md)

# Volume growth of four-dimensional shrinking singularity models

**Conditional Lean result**  
Bennett Chow and Peng Lu

For a connected complete noncompact four-dimensional gradient shrinker arising as a classical singularity model of a closed Ricci flow, the volume ratio is positive and finite or volume grows at most quadratically. The proof assumes Bamler’s Proposition 17.1.

[Read the Lean source](RicciFlow/VolumeDichotomy/ClassicalDichotomyInTheOriginalShrinkerScale.lean#L40)

## Earlier work

This edition draws on the DifferentialGeometry contributors’ work on [the squared norm of a gradient](RicciFlow/VolumeDichotomy/CanonicalFixedToleranceWeak.lean#L10). Through DifferentialGeometry, this edition imports [DeGiorgi modules](RicciFlow/VolumeDichotomy/Closing/ConjugateStationaryPoissonSource.lean#L5) from Scott Armstrong and Julia Kempe’s project.

[DifferentialGeometry source notices](https://github.com/qinz1yang/differential-geometry/blob/10ddf1ae376ca4679fbeca5631e37de9f1a32342/NOTICE) · [Related work](../CREDITS.md#heat-flow-and-metric-limits) · [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/)

## Source edition

The recorded toolchain is [leanprover/lean4:v4.35.0-rc3](lean-toolchain). The [Lake manifest](lake-manifest.json) gives the dependency versions. The [source hashes](SHA256SUMS) identify this copy. The [publication record](COMMENT-CHANGES.tsv) identifies comment or notice changes. See the [scope and credits](../CREDITS.md) for upstream work and licensing. This publication adds no new proof verification.
