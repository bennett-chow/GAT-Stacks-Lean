[GAT Stacks Lean](../../README.md) · [Ricci Solitons](../../ricci-solitons/README.md) · [Source credits](../CREDITS.md)

# The asymptotic volume ratio of a shrinker

**Complete Lean formalization**

Bennett Chow and Peng Lu (volume dichotomy project)

On a complete connected noncompact four-dimensional gradient shrinking Ricci soliton in the stated normalization, the volume of a ball divided by the fourth power of its radius has a finite limit independent of the center. Stacks divides this limit by the volume of the Euclidean unit ball. This is the existence theorem of Bennett Chow, Peng Lu and Bo Yang. The positivity criterion is a separate result.

[GitHub repository](https://github.com/bennett-chow/GAT-Stacks-Lean/tree/ac4d56a7302456810d0f792b8e7d81609f13709f/projects/AVR) · [Paper](https://arxiv.org/pdf/1101.3563#page=2) · [Theorem in Lean](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/ac4d56a7302456810d0f792b8e7d81609f13709f/projects/AVR/RicciFlow/VolumeDichotomy/ChowLuYangAVR.lean#L133-L155) · [Proof guide](https://ricciflow.org/threetheorems/foundations/ricci-solitons/asymptotic-volume.html#proof) · [Statement in Stacks](https://ricciflow.org/threetheorems/foundations/ricci-solitons/asymptotic-volume.html#lean-four-dimensional-limit)

The [hypotheses](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/ac4d56a7302456810d0f792b8e7d81609f13709f/projects/AVR/RicciFlow/VolumeDichotomy/Geometry.lean#L38-L45) include noncompactness. The [volume convention](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/ac4d56a7302456810d0f792b8e7d81609f13709f/projects/AVR/RicciFlow/VolumeDichotomy/AVR.lean#L27-L31) omits the Euclidean unit-ball factor. The theorem relates this limit to the limiting modified volume, then gives it for every center. The [source hashes](SHA256SUMS) identify the file used in the project’s kernel check.

## Earlier work

This edition draws on the DifferentialGeometry contributors’ work on [estimates for gradient Ricci solitons](RicciFlow/VolumeDichotomy/ChowLuYangAVR.lean#L10).

[DifferentialGeometry source notices](https://github.com/qinz1yang/differential-geometry/blob/10ddf1ae376ca4679fbeca5631e37de9f1a32342/NOTICE) · [Related work](../CREDITS.md#differentialgeometry-and-its-sources) · [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/)

## Source edition

The recorded toolchain is [leanprover/lean4:v4.35.0-rc3](lean-toolchain). The [Lake manifest](lake-manifest.json) gives the dependency versions. The [source hashes](SHA256SUMS) identify this copy. The [publication record](COMMENT-CHANGES.tsv) identifies comment or notice changes. See the [scope and credits](../CREDITS.md) for upstream work and licensing. This publication adds no new proof verification.
