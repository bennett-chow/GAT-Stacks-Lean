/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularNashVariationPacking

/-! # Metric pairings at a critical point of a cutoff -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The squared metric gradient vanishes at a critical point of the cutoff. -/
theorem closedCutoff_normGradSq_eq_zero (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (χ : M → ℝ) (x : M) (h : gradientFun g χ x = 0) : normGradSqFun g χ x = 0 := by
  change g.inner x (gradientFun g χ x) (gradientFun g χ x) = 0
  rw [h,map_zero]

/-- Every gradient pairing vanishes at a critical point of the second function. -/
theorem closedCutoff_pairing_eq_zero (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (u χ : M → ℝ) (x : M) (h : gradientFun g χ x = 0) :
    g.inner x (gradientFun g u x) (gradientFun g χ x) = 0 := by
  rw [h,map_zero]

end RicciFlow.VolumeDichotomy
