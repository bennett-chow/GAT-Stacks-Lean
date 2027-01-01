/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Gradient.AddBounds

/-! # Gradient difference energy and errors in its three pairings -/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The exact energy of a difference, with only pointwise
differentiability assumptions. -/
theorem normGradSqFun_sub_eq
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hh : MDifferentiableAt I 𝓘(ℝ) h x) :
    normGradSqFun g (fun y => f y - h y) x = normGradSqFun g f x + normGradSqFun g h x -
      2 * g.inner x (gradFun g f x) (gradFun g h x) := by
  have hp := normGradSqFun_add_add_sub g hf hh
  have hq := four_mul_inner_gradient_eq_normGradSq_add_sub g hf hh
  linarith only [hp, hq]

/-- The errors in two diagonal pairings and one mixed pairing control
the gradient-difference error, without a sign assumption on any
approximate constant. -/
theorem abs_normGradSqFun_sub_sub_le
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hh : MDifferentiableAt I 𝓘(ℝ) h x)
    (a b c : ℝ) :
    |normGradSqFun g (fun y => f y - h y) x - (a + b - 2 * c)| ≤
      |normGradSqFun g f x - a| + |normGradSqFun g h x - b| +
        2 * |g.inner x (gradFun g f x) (gradFun g h x) - c| := by
  rw [normGradSqFun_sub_eq g hf hh]
  have he : normGradSqFun g f x + normGradSqFun g h x -
      2 * g.inner x (gradFun g f x) (gradFun g h x) - (a + b - 2 * c) =
        (normGradSqFun g f x - a) + (normGradSqFun g h x - b) -
          2 * (g.inner x (gradFun g f x) (gradFun g h x) - c) := by ring
  rw [he]
  calc
    _ ≤ |(normGradSqFun g f x - a) + (normGradSqFun g h x - b)| +
        |2 * (g.inner x (gradFun g f x) (gradFun g h x) - c)| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact add_le_add (abs_add_le (normGradSqFun g f x - a) (normGradSqFun g h x - b)) le_rfl

end DifferentialGeometry.Geometry.Operator
