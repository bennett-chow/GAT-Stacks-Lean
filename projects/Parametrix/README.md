[GAT Stacks Lean](../../README.md) · [Ricci Flow](../../ricci-flow/README.md) · [Source credits](../CREDITS.md)

# Time-dependent heat kernels

**Selected results formalized in Lean**  
Peng Lu, with supporting code by Bennett Chow and the RicciFlow contributors

A parametrix gives a first approximation to a fundamental solution. The correction estimates must control its error in time.

[Read the Lean source](RicciFlow/Analysis/Heat/Evolving/Kernel.lean)

## Earlier work

This edition draws on the DifferentialGeometry contributors’ work on [the Laplacian and the Levi-Civita connection](RicciFlow/Analysis/Entropy/SlicePerelmanWeighted.lean#L9).

[DifferentialGeometry source notices](https://github.com/qinz1yang/differential-geometry/blob/10ddf1ae376ca4679fbeca5631e37de9f1a32342/NOTICE) · [Related work](../CREDITS.md#heat-flow-and-metric-limits) · [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/)

## Source edition

The recorded toolchain is [leanprover/lean4:v4.35.0-rc3](lean-toolchain). The [Lake manifest](lake-manifest.json) gives the dependency versions. The [source hashes](SHA256SUMS) identify this copy. The [publication record](COMMENT-CHANGES.tsv) identifies comment or notice changes. See the [scope and credits](../CREDITS.md) for upstream work and licensing. This publication adds no new proof verification.
