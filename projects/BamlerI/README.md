[GAT Stacks Lean](../../README.md) · [Ricci Flow](../../ricci-flow/README.md) · [Source credits](../CREDITS.md)

# Pointed entropy and the heat kernel

**Selected results formalized in Lean**  
Bennett Chow and Peng Lu

In Bamler’s entropy estimates, averaging the pointed W entropy over scales relates it to Nash entropy. The source derives a bound from a lower bound on Nash entropy at a given scale.

[Read the Lean source](RicciFlow/Bamler/Entropy/PointedPerelmanAverage.lean#L127)

## Earlier work

The [rescaling lemma](RicciFlow/Analysis/Calculus/IteratedDeriv/Rescale.lean#L12-L17) adapts a Mathlib result of Chris Birkbeck and Ruben Van de Velde on iterated derivatives. Peng Lu adapted Jonathan Ho’s [Prékopa–Leindler proof](RicciFlow/Analysis/Euclidean/Isoperimetric/PrekopaLeindler.lean) from the [isoperimetric project](https://github.com/hojonathanho/isoperimetric/tree/29768f8beeaf17295cdf3853d37da35d7e2b0a5f).

[DifferentialGeometry source notices](https://github.com/qinz1yang/differential-geometry/blob/10ddf1ae376ca4679fbeca5631e37de9f1a32342/NOTICE) · [Related work](../CREDITS.md#heat-flow-and-metric-limits) · [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/)

## Source edition

The recorded toolchain is [leanprover/lean4:v4.35.0-rc3](lean-toolchain). The [Lake manifest](lake-manifest.json) gives the dependency versions. The [source hashes](SHA256SUMS) identify this copy. The [publication record](COMMENT-CHANGES.tsv) identifies comment or notice changes. See the [scope and credits](../CREDITS.md) for upstream work and licensing. This publication adds no new proof verification.
