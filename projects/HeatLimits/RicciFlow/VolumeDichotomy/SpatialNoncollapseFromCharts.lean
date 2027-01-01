/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SpatialNoncollapseTransferCross

/-! # The genuine compact comparison-chart interface for spatial noncollapse

No volume estimate is a field of this structure. Source scalar noncollapse and
actual chart differential comparison derive the target volume conclusion.
-/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {J : ModelWithCorners ℝ F H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [RegularSpace M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T3Space N] [SigmaCompactSpace N]

/-- Exact finite geometric comparison data on a real compact full-slice ball.
These fields are the endpoint for genuine regular convergence charts. -/
structure SpatialScalarComparisonChart (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (p : M) (r : ℝ) where
  map : PartialDiffeomorph I J M N ∞
  compact_ball : IsCompact (riemannianClosedBallOf g p (3 * r / 4))
  source : riemannianClosedBallOf g p (3 * r / 4) ⊆ map.source
  metric : ∀ z ∈ riemannianClosedBallOf g p (3 * r / 4), ∀ v : TangentSpace I z,
    g.inner z v v ≤ 2 ^ 2 * h.inner (map z)
      (mfderiv I J (map : M → N) z v) (mfderiv I J (map : M → N) z v) ∧
    h.inner (map z) (mfderiv I J (map : M → N) z v)
      (mfderiv I J (map : M → N) z v) ≤ 4 * g.inner z v v
  scalar : ∀ z ∈ riemannianClosedBallOf g p (3 * r / 4),
    metricScalarAt h (map z) ≤ ((r/4)⁻¹)^2

/-- All-scale target spatial noncollapse follows from actual source noncollapse
and actual comparison charts. The source index may depend on the ball. -/
theorem scalarBallNoncollapse_of_comparison_charts
    (g : SmoothRiemannianMetric I M) (h : ℕ → SmoothRiemannianMetric J N) {κ : ℝ}
    (hnc : ∀ i, ScalarBallNoncollapse (h i) κ)
    (hdim : Module.finrank ℝ F = Module.finrank ℝ E)
    (hcharts : ∀ p r, 0 < r →
      (∀ z ∈ riemannianBallOf g p r, metricScalarAt g z ≤ (r⁻¹) ^ 2) →
      ∃ i, Nonempty (SpatialScalarComparisonChart g (h i) p r)) :
    ScalarBallNoncollapse g (κ / 8 ^ Module.finrank ℝ E) := by
  intro p r hr hscalar
  obtain ⟨i,⟨c⟩⟩ := hcharts p r hr hscalar
  exact spatial_noncollapse_lower_with_radius_loss_cross g (h i) c.map p hr
    (hnc i) hdim c.compact_ball c.source c.metric c.scalar

end RicciFlow.VolumeDichotomy
