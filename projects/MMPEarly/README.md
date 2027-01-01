[GAT Stacks Lean](../../README.md) · [Kähler–Ricci Flow](../../kahler-ricci-flow/README.md) · [Source credits](../CREDITS.md)

# Moving mass and the heat equation

**Selected results formalized in Lean**  
Bennett Chow, Peng Lu, Yuan Liao and Ayush Khaitan

The moving-mass argument gathers the estimates along the incoming flow. The passage to a metric across the transition requires additional identifications.

Yuan Liao formalized [weak compactness](RicciFlow/Analysis/Sobolev/ScalarH1WeakCompactness.lean) and [strong recovery](RicciFlow/Analysis/Sobolev/ScalarH1StrongRecovery.lean) in the scalar Sobolev space H¹.

[Read the Lean source](RicciFlow/Analysis/Parabolic/MovingMass/Proof/OriginalNativeProofCorrespondence.lean)

## Earlier work

The [potential estimates](RicciFlow/Analysis/Complex/FCapacityPotentialEstimates.lean#L68-L80) adapt the second derivative test from DifferentialGeometry and five results on quotient charts from the Tau Ceti contributors. Through DifferentialGeometry, this edition imports [DeGiorgi modules](RicciFlow/Analysis/Sobolev/VectorConnectionEvolutionDistributionalTests.lean#L7) from Scott Armstrong and Julia Kempe’s project.

[DifferentialGeometry source notices](https://github.com/qinz1yang/differential-geometry/blob/10ddf1ae376ca4679fbeca5631e37de9f1a32342/NOTICE) · [Related work](../CREDITS.md#sobolev-spaces-and-harmonic-maps) · [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/)

## Source edition

The recorded toolchain is [leanprover/lean4:v4.35.0-rc3](lean-toolchain). The [Lake manifest](lake-manifest.json) gives the dependency versions. The [source hashes](SHA256SUMS) identify this copy. The [publication record](COMMENT-CHANGES.tsv) identifies comment or notice changes. See the [scope and credits](../CREDITS.md) for upstream work and licensing. This publication adds no new proof verification.
