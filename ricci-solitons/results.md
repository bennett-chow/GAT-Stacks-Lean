[GAT Stacks Lean](../README.md) · [Ricci Solitons](README.md) · [Proofs by subject](https://ricciflow.org/threetheorems/lean-proofs/#lean-ricci-solitons)

# Ricci Solitons in Lean

On a shrinking soliton, how much of the Euclidean rate of volume growth survives at infinity? Existence of a volume ratio limit and positivity of that limit are separate questions.

## Shrinking solitons

<a name="lean-theorem"></a>

### [A volume limit in dimension four](https://ricciflow.org/threetheorems/ricci-solitons/shrinking-solitons/volume.html#theorem)

**Selected results formalized in Lean**

Bennett Chow and Peng Lu

For a four-dimensional shrinker, ball volume divided by the fourth power of the radius has the same finite limit at every center. The reading divides by the Euclidean unit ball volume and gives a positivity criterion in arbitrary dimension.

[GitHub repository](https://github.com/bennett-chow/GAT-Stacks-Lean/tree/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/AVR) · [Paper](https://arxiv.org/pdf/1101.3563#page=2) · [Results in Lean](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/AVR/RicciFlow/VolumeDichotomy/ChowLuYangAVR.lean#L133) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#project-readings) · [Return to the reading](https://ricciflow.org/threetheorems/ricci-solitons/shrinking-solitons/volume.html#lean-theorem)

- [`exists_modifiedVolume_limit_and_ballVolumeRatioLimit`](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/AVR/RicciFlow/VolumeDichotomy/ChowLuYangAVR.lean#L133) in `ChowLuYangAVR.lean`
- [`ballVolumeRatioLimit_all_centers`](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/AVR/RicciFlow/VolumeDichotomy/AVR.lean#L82) in `AVR.lean`

## Earlier work

The mathematical volume theorem is due to Bennett Chow, Peng Lu and Bo Yang. See the [volume project](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/AVR/README.md) for contributions to the formalization and the difference in normalization.

We thank the Lean and Mathlib communities and the maintainers of these libraries. See [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/).

## Verify locally

Each link identifies a source revision. In a fresh checkout with Git and Elan, use the recorded toolchain and dependencies. Choose the module containing the declaration above. These are instructions for reproducing a build. This guide reports no new build or kernel check.

### AVR

The [source edition](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/AVR/README.md) includes the source hashes and dependency information.

```sh
git clone https://github.com/bennett-chow/GAT-Stacks-Lean.git
cd GAT-Stacks-Lean
git checkout --detach 846d224ca8169c2bec0afbc5000ed096e340b6f0
cd projects/AVR
lake build +RicciFlow.VolumeDichotomy.ChowLuYangAVR
lake build +RicciFlow.VolumeDichotomy.AVR
```
