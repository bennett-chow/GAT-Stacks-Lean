/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Gradient.Polarization

/-! # Fourth-gradient-moment bounds for sums and differences -/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The parallelogram identity for actual scalar gradient energies. -/
theorem normGradSqFun_add_add_sub
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hh : MDifferentiableAt I 𝓘(ℝ) h x) :
    normGradSqFun g (fun y => f y + h y) x +
      normGradSqFun g (fun y => f y - h y) x =
        2 * normGradSqFun g f x + 2 * normGradSqFun g h x := by
  change g.inner x (gradientFun g (fun y => f y + h y) x)
      (gradientFun g (fun y => f y + h y) x) +
    g.inner x (gradientFun g (fun y => f y - h y) x)
      (gradientFun g (fun y => f y - h y) x) =
    2 * g.inner x (gradientFun g f x) (gradientFun g f x) +
      2 * g.inner x (gradientFun g h x) (gradientFun g h x)
  rw [gradientFun_add g hf hh, gradientFun_sub g hf hh]
  simp only [map_add, map_sub, add_apply, sub_apply]
  ring

/-- A sum costs at most eight times the sum of the two fourth-gradient moments. -/
theorem normGradSqFun_add_sq_le
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hh : MDifferentiableAt I 𝓘(ℝ) h x) :
    (normGradSqFun g (fun y => f y + h y) x) ^ 2 ≤
      8 * ((normGradSqFun g f x) ^ 2 + (normGradSqFun g h x) ^ 2) := by
  have hp := normGradSqFun_add_add_sub g hf hh
  have hb : normGradSqFun g (fun y => f y + h y) x ≤
      2 * normGradSqFun g f x + 2 * normGradSqFun g h x := by
    linarith only [hp, normGradSqFun_nonneg g (fun y => f y - h y) x]
  have hs := pow_le_pow_left₀ (normGradSqFun_nonneg g (fun y => f y + h y) x) hb 2
  nlinarith only [hs, sq_nonneg (normGradSqFun g f x - normGradSqFun g h x)]

/-- A difference has the same fourth-gradient-moment cost. -/
theorem normGradSqFun_sub_sq_le
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hh : MDifferentiableAt I 𝓘(ℝ) h x) :
    (normGradSqFun g (fun y => f y - h y) x) ^ 2 ≤
      8 * ((normGradSqFun g f x) ^ 2 + (normGradSqFun g h x) ^ 2) := by
  have hp := normGradSqFun_add_add_sub g hf hh
  have hb : normGradSqFun g (fun y => f y - h y) x ≤
      2 * normGradSqFun g f x + 2 * normGradSqFun g h x := by
    linarith only [hp, normGradSqFun_nonneg g (fun y => f y + h y) x]
  have hs := pow_le_pow_left₀ (normGradSqFun_nonneg g (fun y => f y - h y) x) hb 2
  nlinarith only [hs, sq_nonneg (normGradSqFun g f x - normGradSqFun g h x)]

end DifferentialGeometry.Geometry.Operator
