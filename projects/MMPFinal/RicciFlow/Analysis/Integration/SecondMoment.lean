/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.MeanSquareIdentity

/-! # The second moment as variance plus the exact mean term

The coefficient of the squared integral is the reciprocal of the actual mass.
The identity includes the zero measure, with the usual totalized inverse.
-/

noncomputable section
open MeasureTheory
namespace MeasureTheory
variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Exact second-moment decomposition for an arbitrary finite measure. -/
theorem integral_norm_sq_eq_variance_add_integral_sq
    {f : X → F} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) =
      (∫ x, ‖f x - ⨍ y, f y ∂μ‖ ^ 2 ∂μ) +
        (μ.real Set.univ)⁻¹ * ‖∫ x, f x ∂μ‖ ^ 2 := by
  have h := integral_norm_sub_const_sq_eq hf (0 : F)
  simp only [sub_zero] at h
  rw [h, average_eq, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (measureReal_nonneg))]
  congr 1
  by_cases hm : μ.real Set.univ = 0
  · simp [hm]
  · field_simp

end MeasureTheory
