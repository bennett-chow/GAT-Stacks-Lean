/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Gradient.AddBounds

/-! # Gradient energies of affine combinations of scalar functions -/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Subtracting a constant preserves the actual gradient square. -/
theorem normGradSqFun_sub_const (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ) f x) (c : ℝ) :
    normGradSqFun g (fun y => f y - c) x = normGradSqFun g f x := by
  change g.inner x (gradientFun g (fun y => f y - c) x)
    (gradientFun g (fun y => f y - c) x) =
      g.inner x (gradientFun g f x) (gradientFun g f x)
  rw [gradientFun_sub g hf mdifferentiableAt_const, gradientFun_const]
  simp only [sub_zero]

/-- Multiplication by a real constant scales the gradient square quadratically. -/
theorem normGradSqFun_const_mul (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ) f x) (a : ℝ) :
    normGradSqFun g (fun y => a * f y) x = a ^ 2 * normGradSqFun g f x := by
  change g.inner x (gradientFun g (a • f) x) (gradientFun g (a • f) x) =
    a ^ 2 * g.inner x (gradientFun g f x) (gradientFun g f x)
  rw [gradientFun_const_smul g a hf]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

/-- The fourth gradient moment of an affine difference has the same
factor eight as the unscaled difference. Coefficients may have either sign. -/
theorem normGradSqFun_affine_sub_sq_le (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hh : MDifferentiableAt I 𝓘(ℝ) h x)
    (a b c : ℝ) :
    (normGradSqFun g (fun y => a * f y - b * h y - c) x) ^ 2 ≤
      8 * (a ^ 4 * (normGradSqFun g f x) ^ 2 +
        b ^ 4 * (normGradSqFun g h x) ^ 2) := by
  have haf : MDifferentiableAt I 𝓘(ℝ) (fun y => a * f y) x :=
    mdifferentiableAt_const.mul hf
  have hbh : MDifferentiableAt I 𝓘(ℝ) (fun y => b * h y) x :=
    mdifferentiableAt_const.mul hh
  have hab : MDifferentiableAt I 𝓘(ℝ) (fun y => a * f y - b * h y) x := haf.sub hbh
  rw [normGradSqFun_sub_const g hab c]
  have hb := normGradSqFun_sub_sq_le g haf hbh
  rw [normGradSqFun_const_mul g hf a, normGradSqFun_const_mul g hh b] at hb
  convert hb using 1
  ring

end DifferentialGeometry.Geometry.Operator
