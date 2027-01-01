[GAT Stacks Lean](../../README.md) · [Kähler–Ricci Flow](../../kahler-ricci-flow/README.md) · [Source credits](../CREDITS.md)

# The incoming metric on a prescribed segment

**Work in progress**  
Peng Lu and Bennett Chow, with Codex assistance

For the prescribed interpolation in complex dimension at least two, the source formulates the incoming trace on the regular locus. The two-sided distance comparison across the singular time remains a separate requirement.

Yuan Liao formalized [weak compactness](RicciFlow/Analysis/Sobolev/ScalarH1WeakCompactness.lean) in the scalar Sobolev space H¹.

[Read the Lean source](FixedIncoming.lean#L88)

## Earlier work

The [potential estimates](RicciFlow/Analysis/Complex/FCapacityPotentialEstimates.lean#L68-L80) adapt the second derivative test from DifferentialGeometry and five results on quotient charts from the Tau Ceti contributors.

[DifferentialGeometry source notices](https://github.com/qinz1yang/differential-geometry/blob/10ddf1ae376ca4679fbeca5631e37de9f1a32342/NOTICE) · [Related work](../CREDITS.md#sobolev-spaces-and-harmonic-maps) · [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/)

## Sources and scope

Peng Lu developed the incoming and outgoing estimates in this edition, building on the joint work of Bennett Chow and Peng Lu. The supporting libraries include contributions by Yuan Liao, Ayush Khaitan and the Ricci Flow Stacks Project contributors. The definition linked above states the target. The proof still requires the geometric identifications and the estimates across the transition.

The files combine the recorded source selections for the two distance problems with the later modules on the prescribed interpolation. The common [RicciFlow dependencies](lake-manifest.json) identify the package revisions. Some files are independent consumers outside the library root. The package’s default target does not check every file. See also the [main development](../MMP).

[Source hashes](SHA256SUMS) identify this edition. [Changes to comments](COMMENT-CHANGES.tsv) record the original and published hashes. This publication adds no new proof verification.
