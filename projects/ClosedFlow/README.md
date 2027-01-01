[GAT Stacks Lean](../../README.md) · [Ricci Flow](../../ricci-flow/README.md) · [Source credits](../CREDITS.md)

# Noncollapsed limits of closed flows

**Selected results formalized in Lean**  
Bennett Chow, Peng Lu and Ayush Khaitan

The source organizes estimates on closed flows used in Bamler’s structure theory. The full structure theorem remains a separate goal.

[Read the Lean source](RicciFlow/Bamler/Skeleton.lean)

## Earlier work

The [adaptation record](NOTICE) pairs proofs in this edition with the original DifferentialGeometry declarations and describes the changes. The [rescaling lemma](RicciFlow/Analysis/Calculus/IteratedDeriv/Rescale.lean#L12-L17) adapts a Mathlib result of Chris Birkbeck and Ruben Van de Velde on iterated derivatives.

Peng Lu adapted Jonathan Ho’s [Prékopa–Leindler proof](RicciFlow/Analysis/Euclidean/Isoperimetric/PrekopaLeindler.lean) from the [isoperimetric project](https://github.com/hojonathanho/isoperimetric/tree/29768f8beeaf17295cdf3853d37da35d7e2b0a5f). Ayush Khaitan and Bennett Chow contributed the [continuity argument for closed time slices](RicciFlow/Bamler/MetricFlow/ClosedSliceContinuity.lean).

Through DifferentialGeometry, this edition imports [DeGiorgi modules](RicciFlow/Analysis/Integration/PoincareBall.lean#L6) from Scott Armstrong and Julia Kempe’s project and [integral curves](RicciFlow/Analysis/Manifold/IntegralCurveEscapeOnOpen.lean#L7) from the Tau Ceti contributors.

[DifferentialGeometry source notices](https://github.com/qinz1yang/differential-geometry/blob/fd2f07fba4c6c102ba626c59153ad98da8f0d442/NOTICE) · [Related work](../CREDITS.md#heat-flow-and-metric-limits) · [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/)

## Source edition

The recorded toolchain is [leanprover/lean4:v4.35.0-rc3](lean-toolchain). The [Lake manifest](lake-manifest.json) gives the dependency versions. The [source hashes](SHA256SUMS) identify this copy. The [publication record](COMMENT-CHANGES.tsv) identifies comment or notice changes. See the [scope and credits](../CREDITS.md) for upstream work and licensing. This publication adds no new proof verification.
