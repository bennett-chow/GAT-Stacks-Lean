/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SurvivalSliceSet
import RicciFlow.Bamler.MetricFlow.EventMassTransfer

/-!
# Vanishing mass of the flowed slices passes to every conjugate flow

Lane B8 of Theorem 9.24 (Bamler, *Compactness theory of the space of super Ricci flows*,
`Thm_conv_parab_nbhd`, arXiv v2 `synthflow31-arxiv-2.tex`), piece B8.mass, planned by scout
S-924B (§2, B8) and refined by S-924C (§2, probe l.384). In the proof of part (b) (TeX
l.6275–6287) the mass that the distinguished conjugate flow `μ^∞` gives to the flowed slices
`B(x_∞, D')(t)` tends to `0` as `t ↗ t(x_∞) + T*`; since a conjugate flow `μ̃` before
`t* > t(x_∞) + T*` and `μ^∞` both come from slices at a common later time, the same holds for
`μ̃` (V-9's steps 1 and 3; V-9's corrected times `t* > t(x_∞) + T*`, `t ↗ t(x_∞) + T*`).

## Main result

- `tendsto_survivalSliceSet_zero_of_distinguished`: the transfer. Label P.
-/

open Set Filter MeasureTheory Topology
open scoped NNReal

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence

universe u v

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P}

/-- **B8.mass: vanishing mass of the flowed slices transfers from `μ^∞` to `μ̃`** (Theorem
9.24(b), V-9's steps 1 and 3 of the proof, TeX l.6279–6287; scout S-924B §2, B8; S-924C's
statement, probe l.384, verbatim). Let `μ` be a conjugate heat flow of `X^∞` before `t*`, and
`s_i ↗ T₀ < t*` times of `X^∞`, with a time `t₁` of `X^∞` in `(T₀, t*)`. If the distinguished
flow `μ^∞` gives the flowed slices `B(x, D')(s_i)` mass tending to `0`, so does `μ`. Route: both
flows reproduce from their slices at `t₁` (Definition 3.1(6), `ConjugateHeatFlow.reproduction`),
the times `s_i` stay a fixed gap below `t₁`, and the flowed slices are measurable in the setting
(`measurableSet_survivalSliceSet_of_setting`); then
`ConjugateHeatFlow.tendsto_event_zero_of_other_of_time_limit` on the restricted flow. Label P. -/
theorem tendsto_survivalSliceSet_zero_of_distinguished {H : ℝ≥0} (hS : Setting P C J H)
    (x : (P none).flow.regularPart) (D' T₀ tstar : ℝ) (hT₀ : T₀ < tstar)
    (ht₁ : ∃ t₁ ∈ (P none).times, T₀ < t₁ ∧ t₁ < tstar)
    (μ : ((P none).flow.restrict
      (inter_subset_left : (P none).times ∩ Iio tstar ⊆ (P none).times)).ConjugateHeatFlow)
    (s : ℕ → (P none).times) (hs : ∀ i, (s i : ℝ) < T₀)
    (hslim : Tendsto (fun i => (s i : ℝ)) atTop (𝓝 T₀))
    (hdist : Tendsto (fun i => ((P none).conjugate.probability (s i)).toMeasure
      (survivalSliceSet hI hIn hcompat x D' (s i))) atTop (𝓝 0)) :
    Tendsto (fun i => (μ.probability ⟨s i, (s i).2, (hs i).trans hT₀⟩).toMeasure
      (survivalSliceSet hI hIn hcompat x D' (s i))) atTop (𝓝 0) := by
  obtain ⟨t₁, ht₁m, hTt₁, ht₁t⟩ := ht₁
  exact ((P none).conjugate.restrict (P none).flow inter_subset_left
    ).tendsto_event_zero_of_other_of_time_limit _ μ ⟨t₁, ht₁m, ht₁t⟩ atTop
    (fun i => ⟨s i, (s i).2, (hs i).trans hT₀⟩) (fun i => (hs i).trans hTt₁) hTt₁ hslim
    (fun i => survivalSliceSet hI hIn hcompat x D' (s i))
    (fun i => measurableSet_survivalSliceSet_of_setting hS hI hIn hcompat x D' (s i)) hdist

end Bamler.MetricFlow.SmoothConvergence

end
