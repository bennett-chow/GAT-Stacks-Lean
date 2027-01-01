/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Parabolic.DirichletHeatDomainPowers

/-! # Compactness of positive-time Dirichlet heat evolution -/

noncomputable section
open Set Filter Topology

open Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Integral.Measure
open Laplacian.WithBoundary.Dirichlet
variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)

/-- At positive time, Dirichlet heat evolution is a compact L² operator because
it factors through the variational Dirichlet H¹ space. -/
theorem dirichletHeatSemigroup_isCompactOperator {t : ℝ} (ht : 0 < t) :
    IsCompactOperator (dirichletHeatSemigroup g t) := by
  let A := (dirichletLaplacianDomainPow g 1).subtypeL.comp (dirichletHeatToDomainPow g 0 ht)
  have hA : (H1ComplDirichletToLp g) ∘ A = dirichletHeatSemigroup g t := by
    funext u
    exact dirichletHeatToDomainPow_realization g 0 ht u
  rw [← hA]
  exact (H1ComplDirichletToLp_isCompactOperator g).comp_clm A

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
