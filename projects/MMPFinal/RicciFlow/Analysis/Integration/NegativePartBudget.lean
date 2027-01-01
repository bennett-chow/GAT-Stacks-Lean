/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Negative residual budgets under constant affine normalization

The estimate allows infinite integrals and does not require the background
residual to be measurable. Measurability of the first residual suffices for
the Lebesgue integral sum identity; the other operations use finite constants.
-/

noncomputable section
namespace MeasureTheory
/-- The loss from an affine residual is controlled by two absolute-value budgets. -/
theorem lintegral_negativePart_add_div_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {r d : X → ℝ}
    (hr : Measurable r) {ε c : ℝ} (hε : 0 ≤ ε) (hc : 0 < c) :
    (∫⁻ x, ENNReal.ofReal (max (-((r x + ε * d x) / c)) 0) ∂μ) ≤
      ((∫⁻ x, ENNReal.ofReal |r x| ∂μ) +
        ENNReal.ofReal ε * ∫⁻ x, ENNReal.ofReal |d x| ∂μ) / ENNReal.ofReal c := by
  have hp (x : X) :
      max (-((r x + ε * d x) / c)) 0 ≤ (|r x| + ε * |d x|) / c := by
    apply max_le
    · calc
        -((r x + ε * d x) / c) ≤ |(r x + ε * d x) / c| := neg_le_abs _
        _ = |r x + ε * d x| / c := by rw [abs_div, abs_of_pos hc]
        _ ≤ (|r x| + ε * |d x|) / c := by
          apply div_le_div_of_nonneg_right _ hc.le
          simpa only [abs_mul, abs_of_nonneg hε] using abs_add_le (r x) (ε * d x)
    · exact div_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg hε (abs_nonneg _))) hc.le
  have hle := lintegral_mono (μ := μ) (fun x => ENNReal.ofReal_le_ofReal (hp x))
  have heq (x : X) : ENNReal.ofReal ((|r x| + ε * |d x|) / c) =
      (ENNReal.ofReal |r x| + ENNReal.ofReal ε * ENNReal.ofReal |d x|) *
        (ENNReal.ofReal c)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos hc,
      ENNReal.ofReal_add (abs_nonneg _) (mul_nonneg hε (abs_nonneg _)),
      ENNReal.ofReal_mul hε, div_eq_mul_inv]
  have hmr : Measurable (fun x => ENNReal.ofReal |r x|) := by
    simpa only [Real.norm_eq_abs] using hr.norm.ennreal_ofReal
  simp_rw [heq] at hle
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr
      (ne_of_gt (ENNReal.ofReal_pos.mpr hc))),
    lintegral_add_left hmr,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hle
  exact hle
end MeasureTheory

