/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Cutoff variation from time-integrated packing content

The measurable endpoint difference is dominated by the packing cost
slice by slice. Its lower Lebesgue integral is therefore controlled even
when measurability of the packing supremum has not been established.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace RicciFlow.VolumeDichotomy

/-- A finite speed bound on almost every slice gives a variation bound
in terms of the lower integral of its extended-real cost. -/
theorem closedLine_endpoint_variation_le_integrated_packing
    {a b : ℝ} (hab : a ≤ b) (P : ℝ → ℝ → ℝ) (μ : Measure ℝ) (R : ℝ → ℝ≥0∞)
    (ha : Integrable (fun t => P t a) μ) (hb : Integrable (fun t => P t b) μ)
    (speed : ∀ᵐ t ∂μ, ∃ c : ℝ, 0 ≤ c ∧ ENNReal.ofReal c ≤ R t ∧
      ∀ q ∈ Icc a b, ∃ v : ℝ, HasDerivAt (P t) v q ∧ |v| ≤ c) :
    ‖(∫ t, P t b ∂μ) - ∫ t, P t a ∂μ‖ₑ ≤ (∫⁻ t, R t ∂μ) * ENNReal.ofReal (b-a) := by
  rw [← integral_sub hb ha, ← lintegral_mul_const' _ R ENNReal.ofReal_ne_top]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [speed] with t ht
  obtain ⟨c, hc, hR, hv⟩ := ht
  have der (q : ℝ) (hq : q ∈ Icc a b) :
      HasDerivAt (P t) (deriv (P t) q) q ∧ ‖deriv (P t) q‖ ≤ c := by
    obtain ⟨v, hd, hbound⟩ := hv q hq
    simpa only [hd.deriv, Real.norm_eq_abs] using And.intro hd hbound
  have diff := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun q hq => (der q hq).1.hasDerivWithinAt)
    (fun q hq => (der q (Ico_subset_Icc_self hq)).2) b (right_mem_Icc.mpr hab)
  rw [Real.enorm_eq_ofReal_abs]
  exact (ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using diff)).trans
    ((ENNReal.ofReal_mul hc).le.trans (mul_le_mul_left hR _))

/-- A cubic spacetime packing bound absorbs the inverse radius from the
cutoff derivative on a whole compact pole trajectory. The endpoints can be
recovered by convergence of the actual truncated pairings. -/
theorem closedLine_band_entropy_equal_of_integrated_packing
    {a b : ℝ} (hab : a ≤ b) (P : ℕ → ℝ → ℝ → ℝ) (μ : Measure ℝ) (S : ℕ → ℝ → ℝ≥0∞)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (h₀ : Tendsto r atTop (𝓝 0))
    {C V A B : ℝ} (hC : 0 ≤ C) (hV : 0 ≤ V)
    (endpoints : ∀ n, Integrable (fun t => P n t a) μ ∧ Integrable (fun t => P n t b) μ)
    (packing : ∀ᶠ n in atTop, (∫⁻ t, S n t ∂μ) ≤ ENNReal.ofReal (V * (r n) ^ 3))
    (speed : ∀ᶠ n in atTop, ∀ᵐ t ∂μ, ∃ c : ℝ, 0 ≤ c ∧
      ENNReal.ofReal c ≤ ENNReal.ofReal (C / r n) * S n t ∧
      ∀ q ∈ Icc a b, ∃ v : ℝ, HasDerivAt (P n t) v q ∧ |v| ≤ c)
    (ha : Tendsto (fun n => ∫ t, P n t a ∂μ) atTop (𝓝 A))
    (hb : Tendsto (fun n => ∫ t, P n t b ∂μ) atTop (𝓝 B)) : A = B := by
  have small : ∀ᶠ n in atTop, |(∫ t, P n t b ∂μ) - ∫ t, P n t a ∂μ| ≤
      C * V * (r n) ^ 2 * (b-a) := by
    filter_upwards [packing, speed] with n hv hs
    have bound := closedLine_endpoint_variation_le_integrated_packing hab (P n) μ
      (fun t => ENNReal.ofReal (C / r n) * S n t) (endpoints n).1 (endpoints n).2 hs
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Real.enorm_eq_ofReal_abs] at bound
    have cap := bound.trans (mul_le_mul_left (mul_le_mul_right hv (ENNReal.ofReal (C/r n))) _)
    have hn := div_nonneg hC (hr n).le
    rw [← ENNReal.ofReal_mul hn, ← ENNReal.ofReal_mul (mul_nonneg hn
      (mul_nonneg hV (pow_nonneg (hr n).le 3)))] at cap
    have eqn : (C/r n * (V * (r n) ^ 3)) * (b-a) = C * V * (r n) ^ 2 * (b-a) := by
      field_simp [(hr n).ne']
    rw [eqn] at cap
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (mul_nonneg (mul_nonneg hC hV) (sq_nonneg _)) (sub_nonneg.mpr hab))).mp cap
  have zero : Tendsto (fun n => C * V * (r n) ^ 2 * (b-a)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := C*V)).mul (h₀.pow 2)).mul_const (b-a)
  have vanish := abs_nonpos_iff.mp (le_of_tendsto_of_tendsto (hb.sub ha).abs zero small)
  exact (sub_eq_zero.mp vanish).symm

end RicciFlow.VolumeDichotomy
