[GAT Stacks Lean](../../README.md) · [Ricci Flow](../../ricci-flow/README.md) · [Source credits](../CREDITS.md)

# Bryant blow-ups at a first singular time

**Conditional Lean result**  
GenericTypeI contributors

The proposed conclusion concerns three-dimensional Ricci flow. The implication in this edition assumes eight manuscript results and three further hypotheses. It requires a separate development version of the geometry library.

[Read the Lean source](GenericTypeI/Main.lean#L5827)

## Earlier work

This edition draws on the DifferentialGeometry contributors’ work on [Sobolev estimates for covariant derivatives](GenericTypeI/Main.lean#L38). Through DifferentialGeometry, this edition imports [homology code](GenericTypeI/Defs/SlowBranch.lean#L17) from the CanonicalTopology project of Ayush Khaitan and its contributors and [integral curves](DGExt/Geometry/Flow/RicciFlow/Soliton/Bryant/ODE.lean#L19) from the Tau Ceti contributors.

[Related work](../CREDITS.md#differentialgeometry-and-its-sources) · [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/)

## Source edition

The recorded toolchain is [qinz1yang/PaperLean:v0.2.4-lean4.35.0-rc3](lean-toolchain). This source selection omits the local dependency configuration. The required geometry development is outside this edition. The [source hashes](SHA256SUMS) identify this copy. The [publication record](COMMENT-CHANGES.tsv) identifies comment or notice changes. See the [scope and credits](../CREDITS.md) for upstream work and licensing. This publication adds no new proof verification.
