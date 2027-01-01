/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.PowerHolder

/-! # First-power weighted Holder inequality -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
namespace MeasureTheory
/-- Holder's estimate for a nonnegative power-weighted first product. -/
lemma integral_rpow_mul_le_lpNorm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w G : X → ℝ} {p : ℝ} (hp : 1 < p)
    (hw0 : ∀ x, 0 ≤ w x) (hG0 : ∀ x, 0 ≤ G x)
    (hw : MemLp w (ENNReal.ofReal p) μ) (hG : MemLp G (ENNReal.ofReal p) μ) :
    (∫ x, (w x) ^ (p - 1) * G x ∂μ) ≤
      (lpNorm w (ENNReal.ofReal p) μ) ^ (p - 1) * lpNorm G (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hexp : (p / (p - 1)).HolderConjugate p := by
    refine ⟨?_, div_pos hp0 hp1, hp0⟩
    field_simp
    ring
  have hwm : MemLp (fun x => (w x) ^ (p - 1))
      (ENNReal.ofReal (p / (p - 1))) μ := by
    rw [ENNReal.ofReal_div_of_pos hp1]
    simpa only [ENNReal.toReal_ofReal hp1.le, Real.norm_eq_abs, abs_of_nonneg (hw0 _)]
      using hw.norm_rpow_div (ENNReal.ofReal (p - 1))
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hexp
    (Eventually.of_forall (fun x => Real.rpow_nonneg (hw0 x) (p - 1)))
    (Eventually.of_forall hG0) hwm hG
  have he (x : X) : ((w x) ^ (p - 1)) ^ (p / (p - 1)) = (w x) ^ p := by
    rw [← Real.rpow_mul (hw0 x)]
    congr 1
    field_simp
  simp_rw [he] at hh
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top
      hw.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top
      hG.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (hw0 _), abs_of_nonneg (hG0 _)]
  rw [← Real.rpow_mul (integral_nonneg (fun x => Real.rpow_nonneg (hw0 x) p))]
  convert hh using 1
  congr 2 <;> field_simp
end MeasureTheory
