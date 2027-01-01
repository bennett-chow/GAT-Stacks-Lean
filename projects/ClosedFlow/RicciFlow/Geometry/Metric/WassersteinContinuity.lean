/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.WassersteinOne
import RicciFlow.MeasureTheory.WassersteinOne.Compact

/-!
# Joint weak continuity of the actual finite Riemannian Wasserstein distance
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open scoped Topology ContDiff
namespace DifferentialGeometry
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- The actual finite Riemannian W1 distance is jointly weakly continuous. -/
theorem continuous_riemannianWassersteinOne_toReal
    (g : SmoothRiemannianMetric I M) :
    Continuous (fun p : ProbabilityMeasure M × ProbabilityMeasure M =>
      (riemannianWassersteinOne g p.1 p.2).toReal) := by
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  exact ProbabilityMeasure.continuous_wassersteinOne_toReal
end DifferentialGeometry
