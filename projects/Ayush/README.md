[GAT Stacks Lean](../../README.md) · [Ricci Flow](../../ricci-flow/README.md) · [Source credits](../CREDITS.md)

# Distances between probability measures

**Selected results formalized in Lean**  
Ayush Khaitan, Bennett Chow and Peng Lu

Measures on two time slices are compared through a common metric space. This supporting library develops estimates for mean distance and variance.

[Read the Lean source](RicciFlow/MeasureTheory/MetricMeanDistance/Kernel.lean)

## Earlier work

This edition draws on the Mathlib contributors’ work on [probability measures](RicciFlow/Analysis/Heat/Evolving/KernelMeasure.lean#L8). Ayush Khaitan and Bennett Chow contributed the [continuity argument for closed time slices](RicciFlow/Bamler/MetricFlow/ClosedSliceContinuity.lean).

[DifferentialGeometry source notices](https://github.com/qinz1yang/differential-geometry/blob/fd2f07fba4c6c102ba626c59153ad98da8f0d442/NOTICE) · [Related work](../CREDITS.md#heat-flow-and-metric-limits) · [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/)

## Source edition

The recorded toolchain is [leanprover/lean4:v4.35.0-rc3](lean-toolchain). The [Lake manifest](lake-manifest.json) gives the dependency versions. The [source hashes](SHA256SUMS) identify this copy. The [publication record](COMMENT-CHANGES.tsv) identifies comment or notice changes. See the [scope and credits](../CREDITS.md) for upstream work and licensing. This publication adds no new proof verification.
