/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Function.L2Space

/-! The norm energy of a canonical real L2 function. -/
noncomputable section
open MeasureTheory
namespace MeasureTheory
variable {X : Type*} [MeasurableSpace X]

/-- The square of the canonical real L2 norm is the actual squared integral. -/
theorem Lp.norm_sq_eq_integral_sq {μ : Measure X} (g : Lp ℝ 2 μ) :
    ‖g‖ ^ 2 = ∫ x, g x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

end MeasureTheory
