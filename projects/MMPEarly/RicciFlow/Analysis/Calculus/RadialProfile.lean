/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Derivatives of a scalar function of squared norm -/

noncomputable section
open scoped InnerProductSpace ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem fderiv_comp_norm_sq {B : ℝ → ℝ} (x : E)
    (hB : DifferentiableAt ℝ B (‖x‖ ^ 2)) :
    fderiv ℝ (fun y : E => B (‖y‖ ^ 2)) x = deriv B (‖x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ x) := by
  convert (hB.hasDerivAt.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt).fderiv
    using 1 <;> first | rfl | simp [two_smul]

/-- Only two scalar derivatives are needed for the ordinary Hessian at zero. -/
theorem fderiv_fderiv_comp_norm_sq_zero {B : ℝ → ℝ} (hB : ContDiff ℝ 2 B) :
    fderiv ℝ (fderiv ℝ (fun y : E => B (‖y‖ ^ 2))) 0 =
      (2 * deriv B 0) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) := by
  let : IsBoundedSMul ℝ (E →L[ℝ] ℝ) := NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := E →L[ℝ] ℝ)
  have heq : fderiv ℝ (fun y : E => B (‖y‖ ^ 2)) =
      fun x => deriv B (‖x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ x) := by
    funext x
    exact fderiv_comp_norm_sq x (hB.differentiable (by norm_num) _)
  have h1 : HasFDerivAt (fun x : E => deriv B (‖x‖ ^ 2)) (0 : E →L[ℝ] ℝ) 0 := by
    have hd := ((hB.deriv' (n := 1)).differentiable (by norm_num) (‖(0 : E)‖ ^ 2)).hasDerivAt
    have h := hd.comp_hasFDerivAt (0 : E) (hasStrictFDerivAt_norm_sq (0 : E)).hasFDerivAt
    convert h using 1 <;> first | rfl | simp
  have h2 := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt (x := 0)
  have h := (h1.smul (h2.const_smul (2 : ℝ))).fderiv
  rw [heq]
  convert h using 1
  simp [smul_smul, mul_comm]
