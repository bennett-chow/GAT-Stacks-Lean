[GAT Stacks Lean](../../README.md) · [Ricci Solitons](../../ricci-solitons/README.md) · [Source credits](../CREDITS.md)

# Curvature growth of four-dimensional solitons

**Statements only**  
RicciFlow contributors

Chow, Freedman, Shin and Zhang study bounded curvature in the steady case and at most quadratic growth in the shrinking case. Both targets are statements in this edition.

[Read the Lean source](RicciFlow/CFSZ/Specifications.lean)

## Earlier work

The four-dimensional [logarithmic Sobolev inequality](RicciFlow/Analysis/Sobolev/LogSobolevFour.lean) adapts the DifferentialGeometry proof. The sources also import the Tau Ceti contributors’ work on [cohomology](RicciFlow/Topology/IntegralUniversalCoefficient.lean#L6). Through DifferentialGeometry, this edition imports [homology code](RicciFlow/Topology/IntegralUniversalCoefficient.lean#L8) from the CanonicalTopology project of Ayush Khaitan and its contributors.

[DifferentialGeometry source notices](https://github.com/qinz1yang/differential-geometry/blob/10ddf1ae376ca4679fbeca5631e37de9f1a32342/NOTICE) · [Related work](../CREDITS.md#differentialgeometry-and-its-sources) · [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/)

## Source edition

The recorded toolchain is [leanprover/lean4:v4.35.0-rc3](lean-toolchain). The [Lake manifest](lake-manifest.json) gives the dependency versions. The [source hashes](SHA256SUMS) identify this copy. The [publication record](COMMENT-CHANGES.tsv) identifies comment or notice changes. See the [scope and credits](../CREDITS.md) for upstream work and licensing. This publication adds no new proof verification.
