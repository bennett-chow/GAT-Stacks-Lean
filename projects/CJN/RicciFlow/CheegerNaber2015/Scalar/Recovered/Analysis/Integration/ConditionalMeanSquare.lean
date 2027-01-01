/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.ConditionalProbability

/-! Jensen's inequality for actual conditional means, with original mass restored. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal ProbabilityTheory
namespace MeasureTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The squared conditional mean, multiplied by the actual set mass, is
bounded by the original squared integral. -/
theorem measureReal_mul_sq_cond_average_le
    {B : Set X} (hB0 : μ B ≠ 0) (hBfin : μ B ≠ ⊤)
    {f : X → ℝ} (hf : IntegrableOn f B μ) (hf2 : IntegrableOn (fun x => f x ^ 2) B μ) :
    μ.real B * (∫ x, f x ∂μ[|B]) ^ 2 ≤ ∫ x in B, f x ^ 2 ∂μ := by
  let ν := μ[|B]
  let : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hB0 hBfin
  have hfn : Integrable f ν := hf.smul_measure (ENNReal.inv_ne_top.mpr hB0)
  have hf2n : Integrable (fun x => f x ^ 2) ν := hf2.smul_measure (ENNReal.inv_ne_top.mpr hB0)
  have hh := (even_two.convexOn_pow (𝕜 := ℝ)).map_integral_le
    (continuous_pow 2).continuousOn isClosed_univ (Eventually.of_forall (fun _ => mem_univ _))
    hfn hf2n
  change (∫ x, f x ∂ν) ^ 2 ≤ ∫ x, f x ^ 2 ∂ν at hh
  have hmass : 0 < μ.real B := ENNReal.toReal_pos hB0 hBfin
  have hs := mul_le_mul_of_nonneg_left hh hmass.le
  change μ.real B * (∫ x, f x ∂ν) ^ 2 ≤ μ.real B * (∫ x, f x ^ 2 ∂ν) at hs
  have he : μ.real B * (∫ x, f x ^ 2 ∂ν) = ∫ x in B, f x ^ 2 ∂μ := by
    simp only [ν, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    change μ.real B * ((μ.real B)⁻¹ * (∫ x in B, f x ^ 2 ∂μ)) = _
    rw [← mul_assoc, mul_inv_cancel₀ hmass.ne', one_mul]
  exact hs.trans_eq he

/-- The same conditional Jensen estimate in nonnegative integral form,
ready to sum over overlapping averaging regions. -/
theorem setLIntegral_sq_cond_average_le
    {B : Set X} (hB0 : μ B ≠ 0) (hBfin : μ B ≠ ⊤)
    {f : X → ℝ} (hf : IntegrableOn f B μ) (hf2 : IntegrableOn (fun x => f x ^ 2) B μ) :
    (∫⁻ _x in B, ENNReal.ofReal ((∫ y, f y ∂μ[|B]) ^ 2) ∂μ) ≤
      ∫⁻ x in B, ENNReal.ofReal (f x ^ 2) ∂μ := by
  have hh := ENNReal.ofReal_le_ofReal (measureReal_mul_sq_cond_average_le hB0 hBfin hf hf2)
  rw [ENNReal.ofReal_mul measureReal_nonneg, Measure.real, ENNReal.ofReal_toReal hBfin,
    ofReal_integral_eq_lintegral_ofReal hf2 (Eventually.of_forall (fun x => sq_nonneg (f x)))] at hh
  simpa only [lintegral_const, Measure.restrict_apply_univ, mul_comm] using hh
end MeasureTheory
