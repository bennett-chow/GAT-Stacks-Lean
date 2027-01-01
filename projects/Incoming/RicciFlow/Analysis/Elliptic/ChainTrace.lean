/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.DiskHessian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # The second derivative on a smooth disk

In the nonlinear chain rule the ordinary real Hessian is accompanied
by the derivative of the outer function applied to the acceleration.
The latter term cancels after adding the two orthogonal directions
of a disk satisfying the Cauchy–Riemann equation.
-/

open Filter
open scoped ContDiff Topology

namespace Real

variable {A E F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differentiate an evaluation on a fixed vector. -/
theorem fderiv_direction (γ : A → E) (hγ : ContDiff ℝ ∞ γ) (x v : A) :
    fderiv ℝ (fun y => fderiv ℝ γ y v) x = (fderiv ℝ (fderiv ℝ γ) x).flip v := by
  have h := (hγ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  rw [fderiv_clm_apply (h x) (differentiableAt_const v)]
  simp

/-- Both terms of the second derivative of a composite, evaluated on
the same vector twice. No assumption on the complex structures is used. -/
theorem second_composite {γ : A → E} {g : E → F}
    (hγ : ContDiff ℝ ∞ γ) (hg : ContDiff ℝ ∞ g) (x v : A) :
    fderiv ℝ (fderiv ℝ (g ∘ γ)) x v v =
      fderiv ℝ g (γ x) (fderiv ℝ (fderiv ℝ γ) x v v) +
      fderiv ℝ (fderiv ℝ g) (γ x) (fderiv ℝ γ x v) (fderiv ℝ γ x v) := by
  have hγ' := hγ.differentiable (by simp)
  have h' := hg.differentiable (by simp)
  have d := (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have j := ((hγ.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiff_const (c := v))).differentiable (by simp)
  have eq : (fun y => fderiv ℝ (g ∘ γ) y v) =
      fun y => ((fderiv ℝ g ∘ γ) y) (fderiv ℝ γ y v) := by
    funext y
    rw [fderiv_comp y (h' _) (hγ' _)]
    rfl
  have line := fderiv_direction _ (hg.comp hγ) x v
  rw [eq, fderiv_clm_apply ((d.comp hγ') x) (j x),
    fderiv_direction γ hγ x v, fderiv_comp x (d _) (hγ' _)] at line
  simpa using (congrArg (fun L : A →L[ℝ] F => L v) line).symm

end Real

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differentiate the Cauchy–Riemann equation in both directions,
interchanging the middle pair of derivatives by symmetry. -/
theorem harmonic_of_cauchy_riemann {γ : ℂ → E} (hγ : ContDiff ℝ ∞ γ)
    {J : E →L[ℝ] E} (sq : ∀ v, J (J v) = -v) {z : ℂ}
    (cr : ∀ᶠ w in 𝓝 z, fderiv ℝ γ w I = J (fderiv ℝ γ w 1)) :
    fderiv ℝ (fderiv ℝ γ) z I I = -fderiv ℝ (fderiv ℝ γ) z 1 1 := by
  have eq : (fun w => fderiv ℝ γ w I) =ᶠ[𝓝 z] J ∘ (fun w => fderiv ℝ γ w 1) := cr
  have hd : Differentiable ℝ (fun w => fderiv ℝ γ w 1) :=
    ((hγ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)
  have d := eq.fderiv_eq (𝕜 := ℝ)
  rw [Real.fderiv_direction γ hγ, fderiv_comp z J.differentiableAt (hd _),
    Real.fderiv_direction γ hγ, J.fderiv] at d
  have pair (v : ℂ) : fderiv ℝ (fderiv ℝ γ) z v I = J (fderiv ℝ (fderiv ℝ γ) z v 1) :=
    congrArg (fun L : ℂ →L[ℝ] E => L v) d
  have sym : IsSymmSndFDerivAt ℝ γ z := hγ.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [pair I, sym I 1, pair 1, sq]

end Complex
