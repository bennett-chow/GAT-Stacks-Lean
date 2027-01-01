/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! # Gradient pairing under perturbation of both functions -/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Perturbing both functions gives the original pairing defect, two
mixed terms and one quadratic error term. The reference value is arbitrary;
only differentiability at the evaluation point is required. -/
theorem abs_gradient_pairing_sub_le_perturbation
    (g : SmoothRiemannianMetric I M) {f h F H' : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hh : MDifferentiableAt I 𝓘(ℝ) h x)
    (hF : MDifferentiableAt I 𝓘(ℝ) F x) (hH : MDifferentiableAt I 𝓘(ℝ) H' x) (c : ℝ) :
    |g.inner x (gradientFun g F x) (gradientFun g H' x) - c| ≤
      |g.inner x (gradientFun g f x) (gradientFun g h x) - c| +
        |g.inner x (gradientFun g (fun y => F y - f y) x) (gradientFun g h x)| +
        |g.inner x (gradientFun g f x) (gradientFun g (fun y => H' y - h y) x)| +
        |g.inner x (gradientFun g (fun y => F y - f y) x)
          (gradientFun g (fun y => H' y - h y) x)| := by
  have he : g.inner x (gradientFun g F x) (gradientFun g H' x) - c =
      (g.inner x (gradientFun g f x) (gradientFun g h x) - c) +
        g.inner x (gradientFun g (fun y => F y - f y) x) (gradientFun g h x) +
        g.inner x (gradientFun g f x) (gradientFun g (fun y => H' y - h y) x) +
        g.inner x (gradientFun g (fun y => F y - f y) x)
          (gradientFun g (fun y => H' y - h y) x) := by
    rw [gradientFun_sub g hF hf, gradientFun_sub g hH hh]
    simp only [map_sub, sub_apply]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)

end DifferentialGeometry.Geometry.Operator
