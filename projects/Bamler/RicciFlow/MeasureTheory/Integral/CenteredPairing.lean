/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.SqrtProducts
import Mathlib.Probability.Moments.Variance

/-! # Bounding a pairing by its mean and centered energy -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory

namespace MeasureTheory

/-- Centering the first factor separates a pairing into its mean term and
a variance/second-moment error. The finite measure need not be normalized. -/
theorem abs_integral_mul_le_mean_add_sqrt_variance
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {h v : X → ℝ} (hh : MemLp h 2 μ) (hv : MemLp v 2 μ) :
    |∫ x, h x * v x ∂μ| ≤ |∫ x, h x ∂μ| * |∫ x, v x ∂μ| +
      Real.sqrt (variance h μ) * Real.sqrt (∫ x, v x ^ 2 ∂μ) := by
  let m := ∫ x, h x ∂μ
  have hc : MemLp (fun x => h x - m) 2 μ := hh.sub (memLp_const m)
  have heq : (∫ x, h x * v x ∂μ) =
      m * (∫ x, v x ∂μ) + ∫ x, (h x - m) * v x ∂μ := by
    calc
      _ = ∫ x, m * v x + (h x - m) * v x ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        ring
      _ = _ := by
        erw [integral_add ((hv.integrable (by norm_num)).const_mul m) (hc.integrable_mul hv),
          integral_const_mul]
        rfl
  have hcs : |∫ x, (h x - m) * v x ∂μ| ≤
      Real.sqrt (variance h μ) * Real.sqrt (∫ x, v x ^ 2 ∂μ) := by
    have hs := integral_sqrt_mul_sqrt_le hc.integrable_sq hv.integrable_sq
      (fun x => sq_nonneg _) (fun x => sq_nonneg _)
    simp only [Real.sqrt_sq_eq_abs] at hs
    rw [variance_eq_integral hh.aemeasurable]
    apply abs_integral_le_integral_abs.trans
    simpa only [abs_mul] using hs
  rw [heq]
  exact (abs_add_le _ _).trans (by
    rw [abs_mul]
    exact add_le_add le_rfl hcs)

end MeasureTheory
