/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! # Gradient energy under a differentiable scalar contraction

This supplies the one-sided defect control needed for smooth truncation.
Absolute distance of the gradient square from one need not decrease.
-/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A scalar map whose derivative has absolute value at most one does
not increase the squared gradient. Only differentiability at the actual
evaluation points is required. -/
theorem normGradSqFun_comp_le_of_abs_deriv_le_one
    (g : SmoothRiemannianMetric I M) {φ : ℝ → ℝ} {f : M → ℝ} {x : M}
    (hφ : DifferentiableAt ℝ φ (f x)) (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hd : |deriv φ (f x)| ≤ 1) :
    normGradSqFun g (fun y => φ (f y)) x ≤ normGradSqFun g f x := by
  have he : normGradSqFun g (fun y => φ (f y)) x =
      (deriv φ (f x)) ^ 2 * normGradSqFun g f x := by
    change (g.inner x (gradientFun g (fun y => φ (f y)) x)
      (gradientFun g (fun y => φ (f y)) x)) =
        (deriv φ (f x)) ^ 2 * (g.inner x (gradientFun g f x) (gradientFun g f x))
    simp only [gradientFun_comp g hφ hf, map_smul, smul_apply, smul_eq_mul]
    ring
  rw [he]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    ((sq_le_one_iff_abs_le_one _).mpr hd) (normGradSqFun_nonneg g f x)

/-- The positive part of the gradient-energy defect after a scalar
contraction is bounded by the original absolute defect. Any real reference
level is allowed; level one is used for almost linear functions. -/
theorem posPart_normGradSqFun_comp_sub_le_abs
    (g : SmoothRiemannianMetric I M) {φ : ℝ → ℝ} {f : M → ℝ} {x : M}
    (hφ : DifferentiableAt ℝ φ (f x)) (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hd : |deriv φ (f x)| ≤ 1) (a : ℝ) :
    max (normGradSqFun g (fun y => φ (f y)) x - a) 0 ≤
      |normGradSqFun g f x - a| :=
  (max_le_max (sub_le_sub_right
    (normGradSqFun_comp_le_of_abs_deriv_le_one g hφ hf hd) a) le_rfl).trans
      (max_le (le_abs_self _) (abs_nonneg _))

end DifferentialGeometry.Geometry.Operator
