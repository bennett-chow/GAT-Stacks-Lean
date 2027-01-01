/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ScalarBlowupFlow

/-! # Spatial scalar noncollapse on arbitrary finite-dimensional manifold models

The product model uses the usual maximum norm, so it need not be an inner
product space. The geometric noncollapse condition depends only on the actual
Riemannian metric and dimension. This definition removes that incidental model
restriction and agrees exactly with the earlier shrinker-facing definition.
-/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Actual all-scale scalar spatial noncollapse, independent of the choice of
norm on the finite-dimensional manifold model. -/
def SpatialScalarNoncollapse (g : SmoothRiemannianMetric I M) (κ : ℝ) : Prop :=
  ∀ (p : M) (r : ℝ), 0 < r →
    (∀ z ∈ riemannianBallOf g p r, metricScalarAt g z ≤ (r⁻¹) ^ 2) →
    ENNReal.ofReal (κ * r ^ Module.finrank ℝ E) ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g p r)

end RicciFlow.VolumeDichotomy
