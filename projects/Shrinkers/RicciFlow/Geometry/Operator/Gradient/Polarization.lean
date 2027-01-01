/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! # Polarization of scalar gradient energy

These identities supply the spatial algebra in Bamler III
`Cl_nabzizj_qij`, preserving the actual metric inner product.
-/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The real polarization identity for gradients, under differentiability
only at the evaluation point. No dimension or global geometry restriction is needed. -/
theorem four_mul_inner_gradient_eq_normGradSq_add_sub
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hh : MDifferentiableAt I 𝓘(ℝ) h x) :
    4 * g.inner x (gradFun g f x) (gradFun g h x) =
      normGradSqFun g (fun y => f y + h y) x -
        normGradSqFun g (fun y => f y - h y) x := by
  change 4 * g.inner x (gradientFun g f x) (gradientFun g h x) =
    g.inner x (gradientFun g (fun y => f y + h y) x)
      (gradientFun g (fun y => f y + h y) x) -
    g.inner x (gradientFun g (fun y => f y - h y) x)
      (gradientFun g (fun y => f y - h y) x)
  rw [gradientFun_add g hf hh, gradientFun_sub g hf hh]
  simp only [map_add, map_sub, add_apply, sub_apply]
  rw [g.symm x (gradientFun g h x) (gradientFun g f x)]
  ring

/-- Approximate constants for the squared gradients of a sum and difference
give an approximate constant for the gradient inner product. -/
theorem abs_inner_gradient_sub_quarter_sub_le
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hh : MDifferentiableAt I 𝓘(ℝ) h x)
    (a b : ℝ) :
    |g.inner x (gradFun g f x) (gradFun g h x) - (a - b) / 4| ≤
      (|normGradSqFun g (fun y => f y + h y) x - a| +
        |normGradSqFun g (fun y => f y - h y) x - b|) / 4 := by
  have hp := four_mul_inner_gradient_eq_normGradSq_add_sub g hf hh
  have he : g.inner x (gradFun g f x) (gradFun g h x) - (a - b) / 4 =
      ((normGradSqFun g (fun y => f y + h y) x - a) -
        (normGradSqFun g (fun y => f y - h y) x - b)) / 4 := by linarith only [hp]
  rw [he, abs_div, abs_of_pos (show 0 < (4 : ℝ) by norm_num)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simpa only [sub_eq_add_neg, abs_neg] using
    abs_add_le (normGradSqFun g (fun y => f y + h y) x - a)
      (-(normGradSqFun g (fun y => f y - h y) x - b))

end DifferentialGeometry.Geometry.Operator
