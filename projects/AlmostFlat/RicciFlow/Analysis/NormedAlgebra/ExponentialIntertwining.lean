/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.CompleteCodomain

/-! # Intertwining convergent operator exponentials

A continuous linear map intertwining two bounded operators intertwines their
exponentials. The map need not be injective or surjective.
-/

namespace ContinuousLinearMap
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Intertwining operators also intertwines their convergent exponentials. -/
theorem comp_exp_eq_exp_comp (f : E →L[ℝ] F) (A : E →L[ℝ] E) (B : F →L[ℝ] F)
    (h : f.comp A = B.comp f) :
    f.comp (NormedSpace.exp A) = (NormedSpace.exp B).comp f := by
  have hp (n : ℕ) : f.comp (A ^ n) = (B ^ n).comp f := by
    induction n with
    | zero => ext x; rfl
    | succ n ih =>
      calc
        f.comp (A ^ (n + 1)) = (f.comp (A ^ n)).comp A := by
          rw [pow_succ]; rfl
        _ = ((B ^ n).comp f).comp A := congrArg (fun g => g.comp A) ih
        _ = (B ^ n).comp (B.comp f) := by rw [comp_assoc, h]
        _ = (B ^ (n + 1)).comp f := by rw [pow_succ]; rfl
  have hA := (compL ℝ E E F f).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A)
  have hB := ((compL ℝ E F F).flip f).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B)
  apply hA.unique
  convert hB using 1
  · ext n
    simp only [map_smul, compL_apply, flip_apply, hp]
  · rfl
end ContinuousLinearMap
