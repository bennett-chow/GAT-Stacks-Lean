/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.VolumeRateChart

/-! # Closed-slab continuity of the actual within-time volume rate -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped ContDiff Topology Manifold
namespace RicciFlow.Geometry.Metric.Family
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The genuine one-sided volume rate is continuous at both outer time faces
for every fixed spatial point under only local smooth metric extensions. -/
theorem volumeRateWithin_continuousOn_time
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn g a b) (x : M) :
    ContinuousOn (fun t => volumeRateWithin g a b t x) (Icc a b) := by
  have hg' : LocallySmoothOn g (Icc a b) := hg
  have hh := (volumeRateWithin_chart_contDiffOn g hab hg' x).continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn
    (fun t ht => ⟨ht, mem_extChartAt_target x⟩)
  simpa only [Function.comp_def, id_eq, extChartAt_to_inv] using! hh

end RicciFlow.Geometry.Metric.Family
