[Geometric Analysis](../../geometric-analysis/README.md) · [The calculation in Stacks](https://ricciflow.org/threetheorems/geometric-analysis/index-theorems/signature-end.html#eta-calculations) · [Lean guide](https://ricciflow.org/threetheorems/lean-proofs/#source-eta-signature)

# Signature eta invariants of spherical space forms

**Selected results formalized in Lean**

Peng Lu, building on the lens-space calculation by Bennett Chow and the spectral theorem formalized by Ayush Khaitan. [Contributions by module](CONTRIBUTORS.md)

For a free action of a finite group by rotations of the round three-sphere, the unreduced signature eta invariant of the oriented quotient is [rational](RicciFlow/EtaSignature/Rationality.lean#L45-L51). The formulas here use the orientation induced from the outward orientation of the sphere. The [comparison of signs](https://ricciflow.org/threetheorems/geometric-analysis/index-theorems/signature-end.html#sign) explains why the cap calculation in Stacks uses the opposite sign.

## From the spectrum to a rational number

1. For a lens space with positive order $p$ and weight $q$ prime to $p$, the spectral invariant is [$-4s(q,p)$](RicciFlow/EtaSignature/LensEta.lean#L29-L38), where $s$ is a Dedekind sum.
2. Each nonidentity group element generates exactly one cyclic subgroup. Sum over the generators of each such subgroup to count each element once. [The arithmetic calculation](RicciFlow/EtaSignature/CyclicEvaluation.lean#L41-L63) takes finite weights together with proofs that they describe the oriented restrictions of the action.
3. [The spectral comparison](RicciFlow/EtaSignature/UniversalEta.lean#L33-L37) identifies this rational number with the eta invariant of the actual quotient. [The existence theorem](RicciFlow/EtaSignature/Rationality.lean#L24-L41) also gives the reduced value and both values after reversing orientation. Existence alone gives no algorithm for extracting the weights from arbitrary real matrices.

## Exact values

| Oriented round quotient | Unreduced signature eta |
| --- | ---: |
| [Lens space $L(7,2)$](RicciFlow/EtaSignature/UniversalExamples.lean#L161-L172) | −2/7 |
| [Quaternion group of order eight](RicciFlow/EtaSignature/QuaternionExamples.lean#L40-L53) | 3/4 |
| [Binary tetrahedral group](RicciFlow/EtaSignature/BinaryTetrahedral.lean#L60-L74) | 49/36 |
| [Binary octahedral group](RicciFlow/EtaSignature/BinaryOctahedral.lean#L72-L86) | 121/72 |
| [Binary icosahedral group](RicciFlow/EtaSignature/BinaryIcosahedral.lean#L63-L77) | 361/180 |

The last four rows use the right quaternion actions specified in the linked theorems. Compare Chow, Kotschwar and Munteanu, *Ricci Solitons in Dimensions Four and Higher*, Chapter 2, the remark on eta invariants for subgroups of SU(2). For the quaternion example the [reduced value](RicciFlow/EtaSignature/QuaternionExamples.lean#L56-L69) is 7/8. The one-dimensional even kernel contributes before division by two.

[More actions](RicciFlow/EtaSignature.lean) include [tetrahedral products with cyclic groups](RicciFlow/EtaSignature/TetrahedralCyclicProductSpectral.lean#L18-L29). Applying a formula to a particular end requires identifying its group action and orientation.

## Source edition

The 234 Lean modules retain their original contents. [Source hashes](SHA256SUMS) cover the selection. The [toolchain](lean-toolchain) is Lean 4.35.0-rc3. The [Forms package](https://github.com/bennett-chow/GAT-Stacks-Lean/tree/7dfb8374136094879eeda7976d3f8568c0ccad5f/projects/IndexTheory/Forms) supplies all 383 imported IndexTheory modules at the required contents, including the five local compatibility adjustments. Its [dependency manifest](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/7dfb8374136094879eeda7976d3f8568c0ccad5f/projects/IndexTheory/Forms/lake-manifest.json) records the matching DifferentialGeometry and Mathlib revisions.

From this directory run `shasum -a 256 -c SHA256SUMS` to compare the sources. From `../IndexTheory/Forms` run `shasum -a 256 -c ../../EtaSignature/INDEXTHEORY-SHA256SUMS` to compare the imported files. The project recorded its checks in a separate integration environment. This reading copy omits that environment and carries no new Lean build or independent proof review.
