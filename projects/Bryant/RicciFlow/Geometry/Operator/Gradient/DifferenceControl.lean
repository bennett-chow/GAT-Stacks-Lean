/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Gradient.Affine

/-! # Controlling one scaled gradient by another and their difference -/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Actual scaled gradient energies obey the quadratic triangle bound.
Both coefficients may have either sign or vanish. -/
theorem scaled_normGradSqFun_le_of_difference (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hh : MDifferentiableAt I 𝓘(ℝ) h x)
    (a b : ℝ) :
    b ^ 2 * normGradSqFun g h x ≤ 2 * (a ^ 2 * normGradSqFun g f x) +
      2 * normGradSqFun g (fun y => a * f y - b * h y) x := by
  have haf : MDifferentiableAt I 𝓘(ℝ) (fun y => a * f y) x :=
    mdifferentiableAt_const.mul hf
  have hbh : MDifferentiableAt I 𝓘(ℝ) (fun y => b * h y) x :=
    mdifferentiableAt_const.mul hh
  have hab : MDifferentiableAt I 𝓘(ℝ) (fun y => a * f y - b * h y) x := haf.sub hbh
  have hp := normGradSqFun_add_add_sub g haf hab
  have he : (fun y => a * f y - (a * f y - b * h y)) = fun y => b * h y := by
    funext y
    ring
  rw [he, normGradSqFun_const_mul g hf a, normGradSqFun_const_mul g hh b] at hp
  have hn := normGradSqFun_nonneg g (fun y => a * f y + (a * f y - b * h y)) x
  linarith only [hp, hn]

end DifferentialGeometry.Geometry.Operator
