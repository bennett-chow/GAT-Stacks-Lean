/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSetting
import RicciFlow.Bamler.MetricFlow.PointedPastPair
import RicciFlow.Bamler.MetricFlow.PairRescaling
import RicciFlow.Bamler.MetricFlow.SupportConcentration

/-! # The shifted pair of the past of a limit point

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `subsec_setup_limit` (l.4471–4480); Bamler II,
arXiv:2003.07708v2, Definition 6.22 (the pair of the past of a point).

For a limit time `T ∈ (-T_∞, 0)` and a point `x₁ ∈ 𝒳_T` of a noncollapsed `𝔽`-limit,
`NoncollapsedRFLimit.shiftPastPair` is the pair of the past of `x₁`
(`MetricFlowPair.pointedPast`, the support flow with the kernels `ν_{x₁;·}`), shifted by `-T`
(`MetricFlowPair.parabolicRescale` at scale `1` and time shift `-T`) and restricted to
`(-(T_∞ - |T|), 0)`.

Proved here:

* `mem_limitTimes_shift`: `s ∈ (-(T_∞ - |T|), 0)` gives `T + s ∈ (-T_∞, 0) ∩ (-∞, T)`;
* `shiftPastPair_isFullyDefinedOn`: the shifted pair is defined at every time of
  `(-(T_∞ - |T|), 0)`;
* `shiftPastPair_isHConcentrated`: it is `H_n`-concentrated (support flows, restrictions and
  parabolic rescalings keep `H`-concentration).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow Bamler.SmoothFlow
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- **The shift of the limit times**: for `T ∈ (-T_∞, 0)`, a time `s ∈ (-(T_∞ - |T|), 0)`
gives `T + s ∈ (-T_∞, 0)` with `T + s < T`. -/
theorem mem_limitTimes_shift {Tinf : ℝ≥0∞} {T : ℝ} (hT : T ∈ limitTimes Tinf) {s : ℝ}
    (hs : s ∈ limitTimes (Tinf - ENNReal.ofReal (-T))) :
    T + s ∈ limitTimes Tinf ∧ T + s < T := by
  obtain ⟨hs0, hsT⟩ := hs
  have he : ENNReal.ofReal (-(T + s)) = ENNReal.ofReal (-s) + ENNReal.ofReal (-T) := by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith [hT.1])]
    ring_nf
  exact ⟨⟨by linarith [hT.1], by rw [he]; exact lt_tsub_iff_right.1 hsT⟩, by linarith⟩

namespace NoncollapsedRFLimit

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)

/-- The shifted limit times lie in the rescaled closed past of `T`. -/
theorem limitTimes_shift_subset_parabolicTimes (T : ℝ) (t₀ : L.limit.times)
    (ht₀ : (t₀ : ℝ) = T) :
    limitTimes (Tinf - ENNReal.ofReal (-T)) ⊆
      parabolicTimes (limitTimes Tinf ∩ Iic (t₀ : ℝ)) 1 (-T) := by
  intro s hs
  have hT : T ∈ limitTimes Tinf := ht₀ ▸ L.limit.subset t₀.2
  obtain ⟨h1, h2⟩ := mem_limitTimes_shift hT hs
  rw [mem_parabolicTimes, NNReal.coe_one, one_pow, div_one, sub_neg_eq_add, add_comm, ht₀]
  exact ⟨h1, h2.le⟩

/-- **The shifted pair of the past of a limit point** `x₁ ∈ 𝒳_{t₀}`, `t₀ = T`: the pair of the
past of `x₁` (`MetricFlowPair.pointedPast`), shifted by `-T` (`parabolicRescale` at scale `1`),
over `(-(T_∞ - |T|), 0)`. -/
def shiftPastPair (T : ℝ) (t₀ : L.limit.times) (ht₀ : (t₀ : ℝ) = T) (x₁ : L.flow.Slice t₀) :
    MetricFlowPair.{0} (limitTimes (Tinf - ENNReal.ofReal (-T))) :=
  ((L.limit.pointedPast t₀ x₁).parabolicRescale 1 (-T)).restrict
    (L.limitTimes_shift_subset_parabolicTimes T t₀ ht₀)

/-- **The shifted pair is fully defined** on `(-(T_∞ - |T|), 0)`. -/
theorem shiftPastPair_isFullyDefinedOn (T : ℝ) (t₀ : L.limit.times) (ht₀ : (t₀ : ℝ) = T)
    (x₁ : L.flow.Slice t₀) :
    (L.shiftPastPair T t₀ ht₀ x₁).IsFullyDefinedOn (limitTimes (Tinf - ENNReal.ofReal (-T))) := by
  intro s hs
  have hT : T ∈ limitTimes Tinf := ht₀ ▸ L.limit.subset t₀.2
  obtain ⟨h1, h2⟩ := mem_limitTimes_shift hT hs
  refine ⟨hs, ?_⟩
  change s ∈ parabolicTimes (L.limit.times ∩ Iio (t₀ : ℝ)) 1 (-T)
  rw [mem_parabolicTimes, NNReal.coe_one, one_pow, div_one, sub_neg_eq_add, add_comm, ht₀]
  exact ⟨L.fullyDefined h1, h2⟩

/-- **The shifted pair is `H_n`-concentrated.** -/
theorem shiftPastPair_isHConcentrated (T : ℝ) (t₀ : L.limit.times) (ht₀ : (t₀ : ℝ) = T)
    (x₁ : L.flow.Slice t₀) :
    (L.shiftPastPair T t₀ ht₀ x₁).flow.IsHConcentrated (bamlerHn n) := by
  have h0 : (L.limit.pointedPast t₀ x₁).flow.IsHConcentrated (bamlerHn n) :=
    IsHConcentrated.restrict _ L.hConcentrated.supportFlow inter_subset_left
  have h1 := (isHConcentrated_parabolicRescale_iff _ 1 (-T) (bamlerHn n)).2 h0
  exact IsHConcentrated.restrict _ h1 inter_subset_right

end NoncollapsedRFLimit

end RicciFlow.Bamler.Structure
