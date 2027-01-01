/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.RadialProfile

/-! # Ordinary Hessian of a squared-radius profile -/

noncomputable section
open scoped InnerProductSpace ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The ordinary second derivative at every point requires only two scalar derivatives. -/
theorem fderiv_fderiv_comp_norm_sq {B : ℝ → ℝ} (hB : ContDiff ℝ 2 B) (x v w : E) :
    fderiv ℝ (fderiv ℝ (fun y : E => B (‖y‖ ^ 2))) x v w =
      2 * deriv B (‖x‖ ^ 2) * ⟪v, w⟫_ℝ +
        4 * deriv (deriv B) (‖x‖ ^ 2) * ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ := by
  let : IsBoundedSMul ℝ (E →L[ℝ] ℝ) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := E →L[ℝ] ℝ)
  have heq : fderiv ℝ (fun y : E => B (‖y‖ ^ 2)) =
      fun y => deriv B (‖y‖ ^ 2) • ((2 : ℝ) • innerSL ℝ y) := by
    funext y
    exact fderiv_comp_norm_sq y (hB.differentiable (by norm_num) _)
  have hd := ((hB.deriv' (n := 1)).differentiable (by norm_num) (‖x‖ ^ 2)).hasDerivAt
  have h1 : HasFDerivAt (fun y : E => deriv B (‖y‖ ^ 2))
      (deriv (deriv B) (‖x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ x)) x := by
    convert hd.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt using 1 <;>
      first | rfl | simp [two_smul]
  have h2 := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt (x := x)
  have h := (h1.smul (h2.const_smul (2 : ℝ))).fderiv
  rw [heq]
  convert congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ => L v w) h using 1
  change 2 * deriv B (‖x‖ ^ 2) * ⟪v, w⟫_ℝ +
      4 * deriv (deriv B) (‖x‖ ^ 2) * ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ =
    deriv B (‖x‖ ^ 2) * (2 * ⟪v, w⟫_ℝ) +
      (deriv (deriv B) (‖x‖ ^ 2) * (2 * ⟪x, v⟫_ℝ)) * (2 * ⟪x, w⟫_ℝ)
  ring
