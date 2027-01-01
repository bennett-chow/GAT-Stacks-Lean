/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.Linearity
import DifferentialGeometry.Geometry.Operator.HessianAlgebra

/-! # Intrinsic Hessians of affine combinations -/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Connection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Scalar multiplication commutes with the canonical Hessian tensor,
including for the totalized Hessian of a nonsmooth function. -/
theorem hessTensorAt_const_mul (g : SmoothRiemannianMetric I M) (c : ℝ)
    (f : M → ℝ) (x : M) :
    hessTensorAt g (fun y => c * f y) x = c • hessTensorAt g f x := by
  ext V
  have hV : vec2 (V 0) (V 1) = V := by
    ext i
    fin_cases i <;> simp [vec2]
  rw [← hV]
  simp only [smul_apply, hessTensorAt_apply]
  have he := congrArg (fun F => F x (V 0) (V 1)) (hessFun_smul g c f)
  simpa only [Pi.smul_def, LinearMap.smul_apply, smul_eq_mul] using he

variable [I.Boundaryless] [T2Space M]

/-- Adding a spatial constant does not change the intrinsic Hessian. -/
theorem hessTensorAt_add_const (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (c : ℝ) (x : M) :
    hessTensorAt g (fun y => f y + c) x = hessTensorAt g f x := by
  ext V
  have hV : vec2 (V 0) (V 1) = V := by
    ext i
    fin_cases i <;> simp [vec2]
  rw [← hV]
  simp only [hessTensorAt_apply]
  exact DifferentialGeometry.Geometry.Operator.hessFun_add_const g ⟨f, hf⟩ c x (V 0) (V 1)

/-- The Hessian of an affine combination is the same linear combination
of Hessians. This applies to the potential differences in Bamler III. -/
theorem hessTensorAt_affine_combination (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (a b c : ℝ) (x : M) :
    hessTensorAt g (fun y => a * f y + b * h y + c) x =
      a • hessTensorAt g f x + b • hessTensorAt g h x := by
  have haf : ContMDiff I 𝓘(ℝ) ∞ (fun y => a * f y) := contMDiff_const.mul hf
  have hbh : ContMDiff I 𝓘(ℝ) ∞ (fun y => b * h y) := contMDiff_const.mul hh
  have hab : ContMDiff I 𝓘(ℝ) ∞ (fun y => a * f y + b * h y) := haf.add hbh
  rw [hessTensorAt_add_const g hab, hessTensorAt_add g haf hbh,
    hessTensorAt_const_mul, hessTensorAt_const_mul]

end DifferentialGeometry.Geometry.Connection
