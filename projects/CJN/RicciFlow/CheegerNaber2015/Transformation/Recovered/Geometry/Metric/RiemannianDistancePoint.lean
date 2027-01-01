/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Geometry.Geodesic.Ray
import DifferentialGeometry.Geometry.Metric.Distance.Topology

/-! Actual prescribed-distance points on complete Riemannian manifolds. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
open Geometry Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Every distance between zero and the distance to a given endpoint is attained
on an actual minimizing geodesic in the complete connected manifold. -/
theorem exists_riemannian_point_at_distance
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o y : M)
    {r : ℝ} (hr : 0 ≤ r) (hry : r ≤ (riemannianEDistOf g o y).toReal) :
    ∃ p : M, riemannianEDistOf g o p = ENNReal.ofReal r := by
  obtain ⟨γ, hzero, _, _, hdist⟩ :=
    exists_distance_parametrized_minimizer_of_complete g hg o y
  have h0 : (0 : ℝ) ∈ Icc 0 (riemannianEDistOf g o y).toReal :=
    ⟨le_rfl, ENNReal.toReal_nonneg⟩
  refine ⟨γ r, ?_⟩
  have hh := hdist 0 h0 r ⟨hr, hry⟩
  simpa only [hzero, zero_sub, abs_neg, abs_of_nonneg hr] using hh
end DifferentialGeometry
