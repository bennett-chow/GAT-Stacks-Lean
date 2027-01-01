import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Integral operator-norm bounds for compositions and product blocks -/
noncomputable section
open MeasureTheory Filter
namespace IndexTheory.Analysis

variable {X E F G H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : Measure X}

/-- Uniformly bounded fibre maps on both sides preserve an integral kernel bound. -/
theorem integral_norm_composed_kernel_le
    (L : X → F →L[ℝ] G) (K : X → E →L[ℝ] F) (R : X → H →L[ℝ] E)
    {C₁ C₂ : ℝ}
    (hL : ∀ x, ‖L x‖ ≤ C₁) (hR : ∀ x, ‖R x‖ ≤ C₂)
    (hK : Integrable (fun x => ‖K x‖) μ) :
    (∫ x, ‖(L x).comp ((K x).comp (R x))‖ ∂μ) ≤
      (C₁ * C₂) * ∫ x, ‖K x‖ ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hK.const_mul _) (ae_of_all _ ?_)
  intro x
  calc
    ‖(L x).comp ((K x).comp (R x))‖ ≤ ‖L x‖ * (‖K x‖ * ‖R x‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ C₁ * (‖K x‖ * C₂) :=
      mul_le_mul (hL x) (mul_le_mul_of_nonneg_left (hR x) (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ((norm_nonneg _).trans (hL x))
    _ = (C₁ * C₂) * ‖K x‖ := by ring

end IndexTheory.Analysis
