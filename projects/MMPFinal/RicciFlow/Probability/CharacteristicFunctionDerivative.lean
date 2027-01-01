/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# First derivative of a characteristic function

A finite first moment supplies the actual derivative at every real frequency.
This specializes the library's iterated derivative formula without imposing
a second moment.
-/

noncomputable section
open MeasureTheory Complex
namespace MeasureTheory
/-- A finite first moment gives the derivative of the real characteristic function. -/
theorem hasDerivAt_charFun_of_integrable
    {μ : Measure ℝ} [IsFiniteMeasure μ] (h : Integrable id μ) (t : ℝ) :
    HasDerivAt (charFun μ) (I * ∫ x, (x : ℂ) * exp ((t : ℂ) * x * I) ∂μ) t := by
  have hm : MemLp id (1 : ℕ) μ := by
    simpa using memLp_one_iff_integrable.mpr h
  have hd : deriv (charFun μ) t = I * ∫ x, (x : ℂ) * exp ((t : ℂ) * x * I) ∂μ := by
    simpa using iteratedDeriv_charFun (n := 1) (t := t) hm
  rw [← hd]
  exact ((contDiff_charFun hm).differentiable (by norm_num) t).hasDerivAt
end MeasureTheory
