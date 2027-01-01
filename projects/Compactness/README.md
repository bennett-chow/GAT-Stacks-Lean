[GAT Stacks Lean](../../README.md) · [Ricci Flow](../../ricci-flow/README.md) · [Source credits](../CREDITS.md)

# Compactness of metric flows

**Selected results formalized in Lean**  
Bennett Chow, Peng Lu and Ayush Khaitan

The library develops Bamler’s compactness argument for super Ricci flows. The Stacks edition gives a guided selection with the assumptions and checks for individual results.

[Read the Lean source](RicciFlow/Bamler/MetricFlow/PairFutureContinuousVaryingFull.lean)

The [guided compactness edition](../BamlerCompactness) retains the selection used by the reading and its verification records.

For two complete Lean formalizations, see [compactness of the controlled class](https://ricciflow.org/threetheorems/lean-proofs/complete.html#bamler-class) and its [application to pointed super Ricci flows](https://ricciflow.org/threetheorems/lean-proofs/complete.html#bamler-smooth). Bennett Chow formalized these results of Richard Bamler with code by Peng Lu and Ayush Khaitan and [adaptations from DifferentialGeometry](https://github.com/bennett-chow/GAT-Stacks-Lean/tree/b6fdeb9677b592ace8ab6b5326919875d6039758/projects/BamlerCompactness#credits). The smooth application retains a prescribed finite set of observation times.

## Earlier work

The [adaptation record](NOTICE) pairs proofs in this edition with the original DifferentialGeometry declarations and describes the changes. Ayush Khaitan and Bennett Chow contributed the [continuity argument for closed time slices](RicciFlow/Bamler/MetricFlow/ClosedSliceContinuity.lean).

[DifferentialGeometry source notices](https://github.com/qinz1yang/differential-geometry/blob/fd2f07fba4c6c102ba626c59153ad98da8f0d442/NOTICE) · [Related work](../CREDITS.md#heat-flow-and-metric-limits) · [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/)

## Source edition

The recorded toolchain is [leanprover/lean4:v4.35.0-rc3](lean-toolchain). The [Lake manifest](lake-manifest.json) gives the dependency versions. The [source hashes](SHA256SUMS) identify this copy. The [publication record](COMMENT-CHANGES.tsv) identifies comment or notice changes. See the [scope and credits](../CREDITS.md) for upstream work and licensing. This publication adds no new proof verification.
