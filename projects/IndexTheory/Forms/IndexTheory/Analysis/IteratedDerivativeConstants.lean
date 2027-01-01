import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! # Positive-order derivatives are unchanged by a constant translation -/
set_option autoImplicit false
noncomputable section
namespace IndexTheory
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem iteratedFDeriv_succ_sub_const (f : E → F) (c : F) (k : ℕ) (x : E) :
    iteratedFDeriv ℝ (k + 1) (fun y => f y - c) x = iteratedFDeriv ℝ (k + 1) f x := by
  have heq : fderiv ℝ (fun y => f y - c) = fderiv ℝ f := by
    funext y
    exact fderiv_sub_const c
  rw [iteratedFDeriv_succ_eq_comp_right,iteratedFDeriv_succ_eq_comp_right,heq]

end IndexTheory
