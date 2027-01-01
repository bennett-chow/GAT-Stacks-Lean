/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming proof.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Tactic.Ring

/-! # Strict positivity in the additional ambient directions -/

noncomputable section
open scoped ContDiff

namespace MMPCheck.Projective

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H]

/-- In the real diagonal convention the Levi form of the squared Hermitian
norm has factor two. The coordinate sup norm would give the wrong function. -/
theorem squared_norm_levi (x v : H) :
    let q := fun z : H => ‖z‖ ^ 2
    let B := fderiv ℝ (fderiv ℝ q) x
    (B v v + B (Complex.I • v) (Complex.I • v)) / 2 = 2 * ‖v‖ ^ 2 := by
  intro q B
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let L : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
  have he : fderiv ℝ q = ⇑(L + L) := by
    funext y
    rw [show fderiv ℝ q y = _ from fderiv_norm_sq_apply y, two_smul]
    rfl
  have hb (u : H) : B u u = 2 * ‖u‖ ^ 2 := by
    unfold B
    rw [he, ContinuousLinearMap.fderiv]
    change inner ℝ u u + inner ℝ u u = _
    rw [real_inner_self_eq_norm_sq, two_mul]
  rw [hb, hb, norm_smul, Complex.norm_I, one_mul]
  ring

/-- The derivative of the error in returning to the given chart is the
identity on the kernel of the forward derivative, in Euclidean coordinates. -/
theorem return_error_derivative (A : E ≃L[ℂ] H) {f : E → F} {g : F → E}
    {x v : E} (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g (f x))
    (hv : fderiv ℂ f x v = 0) :
    fderiv ℂ (A ∘ ((id : E → E) - (g ∘ f))) x v = A v := by
  have hi : DifferentiableAt ℂ (id : E → E) x := differentiableAt_id
  rw [fderiv_comp x A.differentiableAt (hi.sub (hg.comp x hf)),
    ContinuousLinearEquiv.fderiv, fderiv_sub hi (hg.comp x hf),
    fderiv_comp x hg hf, fderiv_id]
  simp [hv]

end MMPCheck.Projective
end
