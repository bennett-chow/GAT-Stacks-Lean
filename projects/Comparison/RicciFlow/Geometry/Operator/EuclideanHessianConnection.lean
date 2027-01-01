/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian

/-! # Euclidean intrinsic Hessian and the actual connection -/

noncomputable section
open scoped Manifold ContDiff InnerProductSpace
open Manifold Bundle DifferentialGeometry DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Intrinsic Hessian is ordinary second derivative minus the actual connection correction. -/
theorem hessFun_eq_fderiv_fderiv_sub_connection
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (x v w : E) :
    hessFun g f x v w = fderiv ℝ (fderiv ℝ f) x v w -
      fderiv ℝ f x ((LeviCivita g) (fun _ : E => w) x v) := by
  have hθ : MDiffAtCotangent (mvfderiv 𝓘(ℝ, E) f) x :=
    ((cotangentCov_mvfderiv_smooth hf.contMDiff) x).mdifferentiableAt (by simp)
  let Y : Π y : E, TangentSpace 𝓘(ℝ, E) y := fun _ => w
  have hw : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (T% Y) := by
    apply (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ)).mpr
    exact contDiff_const
  have hp := cotangentCov_dualPairing (LeviCivita g) hθ
    (hw.mdifferentiable (by simp) x) v
  have hm (h : E → ℝ) (y : E) : mvfderiv 𝓘(ℝ, E) h y = fderiv ℝ h y := by
    unfold mvfderiv
    rw [mfderiv_eq_fderiv]
    rfl
  have hd := ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have ha := hd.clm_apply (hasFDerivAt_const w x)
  rw [hessFun_eq_abstract g hf.contMDiff x v w, abstractHessian_apply (I := 𝓘(ℝ, E)) g f x v w]
  rw [hm, hm] at hp
  simp only [hm] at hp
  dsimp only [Y] at hp
  change (fderiv ℝ (fun y : E => fderiv ℝ f y w) x) v =
    ((cotangentCov (LeviCivita g)) (mvfderiv 𝓘(ℝ, E) f) x v) w +
      (fderiv ℝ f x) ((LeviCivita g) (fun _ : E => w) x v) at hp
  rw [ha.fderiv] at hp
  simpa using (eq_sub_of_add_eq hp.symm)

end DifferentialGeometry.Geometry.Operator
