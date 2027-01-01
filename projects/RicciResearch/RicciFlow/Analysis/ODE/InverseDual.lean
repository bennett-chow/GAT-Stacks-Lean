/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# The inverse-dual equation of a linear evolution

If U' = A U, then covectors transported by the inverse dual obey alpha' =
-alpha A. The within-set version retains one-sided endpoint derivatives.
-/

noncomputable section

namespace RicciFlow.Analysis.ODE

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Inverting a linear evolution changes both the side and the sign of its generator. -/
theorem inverse_hasDerivWithinAt_of_linear_evolution
    (U : ℝ → V ≃L[ℝ] V) {J : Set ℝ} {t : ℝ} (A : V →L[ℝ] V)
    (hU : HasDerivWithinAt (fun r => (U r).toContinuousLinearMap)
      (A.comp (U t).toContinuousLinearMap) J t) :
    HasDerivWithinAt (fun r => (U r).symm.toContinuousLinearMap)
      (-((U t).symm.toContinuousLinearMap.comp A)) J t := by
  have hi := (hasFDerivAt_ringInverse (𝕜 := ℝ) (U t).toUnit).comp_hasDerivWithinAt t hU
  have he (r : ℝ) : Ring.inverse (U r).toContinuousLinearMap =
      (U r).symm.toContinuousLinearMap := Ring.inverse_unit (U r).toUnit
  simp only [Function.comp_def, he] at hi
  convert hi using 1
  ext v
  simp [ContinuousLinearMap.mulLeftRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.toUnit]

/-- Evaluated inverse-dual transport satisfies the negative dual generator equation. -/
theorem inverseDual_hasDerivWithinAt_of_linear_evolution
    (U : ℝ → V ≃L[ℝ] V) {J : Set ℝ} {t : ℝ} (A : V →L[ℝ] V)
    (hU : HasDerivWithinAt (fun r => (U r).toContinuousLinearMap)
      (A.comp (U t).toContinuousLinearMap) J t)
    (α : V →L[ℝ] ℝ) (v : V) :
    HasDerivWithinAt (fun r => α ((U r).symm v))
      (-α ((U t).symm (A v))) J t := by
  have hi := inverse_hasDerivWithinAt_of_linear_evolution U A hU
  have hv := hi.clm_apply (hasDerivWithinAt_const t J v)
  have ha := (hasDerivWithinAt_const t J α).clm_apply hv
  convert! ha using 1
  simp

end RicciFlow.Analysis.ODE
