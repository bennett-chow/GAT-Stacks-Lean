/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhoodMassTime

/-! # Extending actual P-star mass bounds from approaching future slices -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow
universe u

/-- Whole-slice bounds for ONE actual conjugate heat flow pass from approaching
future times to an earlier slice with strictly smaller spatial radius. Future
admission, the enlarged upper time bound and mass control need hold only eventually.
This is the non-timewise heat-flow step, not a supplied smooth-source estimate. -/
theorem ConjugateHeatFlow.parabolicNeighborhood_slice_le_of_future_bounds
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hH : F.IsHConcentrated H)
    (μ : F.ConjugateHeatFlow) (x : SpaceTime F)
    (A₀ A₁ Tm₀ Tm₁ Tp₀ Tp₁ : ℝ≥0) (hA : A₀ < A₁) (hTm : Tm₀ ≤ Tm₁)
    (hb₀ : (x.time : ℝ) - Tm₀ ∈ I) (hb₁ : (x.time : ℝ) - Tm₁ ∈ I)
    (s : I) (hs : (x.time : ℝ) - Tm₀ ≤ s) (t : ℕ → I)
    (ht : Tendsto (fun k => (t k : ℝ)) atTop (𝓝 (s : ℝ))) {C : ℝ≥0∞}
    (hfuture : ∀ᶠ k in atTop, s ≤ t k ∧ (t k : ℝ) ≤ (x.time : ℝ) + Tp₁ ∧
      (μ.probability (t k) : Measure _)
        {y | (⟨t k, y⟩ : SpaceTime F) ∈ parabolicNeighborhood F x A₁ Tm₁ Tp₁ hb₁} ≤ C) :
    (μ.probability s : Measure _)
      {z | (⟨s, z⟩ : SpaceTime F) ∈ parabolicNeighborhood F x A₀ Tm₀ Tp₀ hb₀} ≤ C := by
  have hgap : (A₁ : ℝ≥0∞) - (A₀ : ℝ≥0∞) ≠ 0 :=
    ne_of_gt (tsub_pos_iff_lt.mpr (by exact_mod_cast hA))
  have he : Tendsto (fun k => ENNReal.ofReal ((H : ℝ) * ((t k : ℝ) - s)) ^
      (1 / (2 : ℝ)) / ((A₁ : ℝ≥0∞) - (A₀ : ℝ≥0∞))) atTop (𝓝 0) := by
    have hr : Tendsto (fun k => (H : ℝ) * ((t k : ℝ) - s)) atTop (𝓝 0) := by
      simpa only [sub_self, mul_zero] using
        ((ht.sub_const (s : ℝ)).const_mul (H : ℝ))
    have hp := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto
      (ENNReal.ofReal (0 : ℝ)) |>.comp (ENNReal.tendsto_ofReal hr)
    have hd := ENNReal.Tendsto.div_const hp (Or.inr hgap)
    simpa only [Function.comp_apply, ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ENNReal.zero_div] using hd
  have hlim : Tendsto (fun k => C + ENNReal.ofReal ((H : ℝ) * ((t k : ℝ) - s)) ^
      (1 / (2 : ℝ)) / ((A₁ : ℝ≥0∞) - (A₀ : ℝ≥0∞))) atTop (𝓝 C) := by
    simpa only [add_zero] using he.const_add C
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [hfuture] with k hk
  exact (μ.parabolicNeighborhood_slice_le_add_tail F hH x A₀ A₁ Tm₀ Tm₁ Tp₀ Tp₁
    hA hTm hb₀ hb₁ s (t k) hs hk.1 hk.2.1).trans (add_le_add hk.2.2 le_rfl)

end Bamler.MetricFlow
