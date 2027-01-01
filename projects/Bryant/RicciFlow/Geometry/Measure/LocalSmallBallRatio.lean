/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SmallBallEuclideanRatio
import DifferentialGeometry.Geometry.Metric.Distance.LocalCompletion
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Geometry.Measure.BallMetricLocality

/-! # Small-ball volume density without metric completeness -/
noncomputable section
open Set Filter Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Integral.Measure
open scoped Topology Manifold ENNReal ContDiff
namespace DifferentialGeometry.Geometry.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] [ConnectedSpace M]

/-- The density of intrinsic Riemannian volume at an interior point uses only one
relatively compact neighborhood. This applies to open uniformizing charts. -/
theorem tendsto_localBall_realVolume_div_pow (g : SmoothRiemannianMetric I M) (p : M) :
    Tendsto (fun r : ℝ =>
      (riemannianVolumeMeasure I M g (riemannianBallOf g p r)).toReal / r ^ Module.finrank ℝ E)
      (𝓝[>] (0 : ℝ)) (𝓝 (euclideanUnitBallVolume (Module.finrank ℝ E)).toReal) := by
  obtain ⟨R, hR, hK, _⟩ := exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds
    g p (univ_mem : (univ : Set M) ∈ 𝓝 p)
  obtain ⟨g', U, hc, _, hU, he, hle, _⟩ := exists_complete_metric_extension_of_riemannianClosedBall
    g p hK
  have ht := tendsto_riemannianBallOf_realVolume_div_pow_nhdsGT_zero g' hc p
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)] with r hr hrR
  have hp : p ∈ riemannianClosedBallOf g p 0 := by
    change riemannianEDistOf g p p ≤ ENNReal.ofReal 0
    simp [riemannianEDistOf_self]
  have hv := riemannianVolumeMeasure_ball_eq_of_eqOn_outer_closedBall g g' (r := 0)
    le_rfl (le_of_lt (show 0 < r from hr)) (by simpa using (show r < R from hrR).le) hp
    (fun z hz => he z (hU hz)) hle
  simp only [hv]

end DifferentialGeometry.Geometry.Measure
