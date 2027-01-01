/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Distribution.LeviTests
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # The exact cost of a real quadratic in a complex parameter -/

open scoped ContDiff

namespace Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem second {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (C r a : ℝ) :
    deriv (deriv (fun t => f t + 2 * C * (r + t * a) ^ 2)) 0 =
      deriv (deriv f) 0 + 4 * C * a ^ 2 := by
  have line (t : ℝ) : HasDerivAt (fun t => r + t * a) a t := by
    simpa using ((hasDerivAt_id' t).mul_const a).const_add r
  have eq : deriv (fun t => f t + 2 * C * (r + t * a) ^ 2) =
      fun t => deriv f t + 4 * C * (r + t * a) * a := by
    funext t
    refine Eq.trans ((hf.differentiable (by simp) t).hasDerivAt.add
      (((line t).pow 2).const_mul (2 * C))).deriv ?_
    ring
  rw [eq]
  refine Eq.trans (((hf.deriv' (n := ∞)).differentiable (by simp) 0).hasDerivAt.add
    (((line 0).const_mul (4 * C)).mul_const a)).deriv ?_
  ring

/-- Adding twice C times the square of the real coordinate restores
exactly C times the flat form in the complex parameter. -/
theorem leviTest_add_quadratic (J : E → E) {f : E × ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (C : ℝ) (v : E) (a c : ℝ) (x : E) (r q : ℝ) :
    leviTest J (fun p => f p + 2 * C * p.2.1 ^ 2) v a c x r q =
      leviTest J f v a c x r q + C * (a ^ 2 + c ^ 2) := by
  have h (w : E) (s t : ℝ) :
      ContDiff ℝ ∞ (fun z : ℝ => f (x + z • w, r + z * s, q + z * t)) :=
    hf.comp (by fun_prop)
  unfold leviTest
  dsimp only
  rw [second (h v a c) C r a, second (h (J v) (-c) a) C r (-c)]
  ring

end Real
