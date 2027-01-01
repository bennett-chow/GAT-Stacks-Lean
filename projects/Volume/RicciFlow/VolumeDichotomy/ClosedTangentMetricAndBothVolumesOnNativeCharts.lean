/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentCompactTestsFromNativeConvergenceCharts
import RicciFlow.VolumeDichotomy.RegularSliceCompactVolume

/-! # Metric jets, Riemannian volume and heat mass on one prescribed compact -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}


namespace NativeClosedStageCompactSet
variable {P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q} {σ : ℕ → ℕ}

/-- The Riemannian volume of the tested compact in the stage chart. -/
def spatialVolume (B : NativeClosedStageCompactSet P σ) : ℝ :=
  (riemannianVolumeMeasure (𝓡 B.chart.lim.dim) B.chart.lim.Carrier
    (B.chart.lim.metric B.time)).real B.set

/-- Compare ordinary volumes on the same physical embeddings as the heat measures. -/
theorem eventually_spatial_volume (B : NativeClosedStageCompactSet P σ) (mono : StrictMono σ)
    (past : Iio (0 : ℝ) ⊆ Q.times)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ i in atTop, dist ((riemannianVolumeMeasure 𝓘(ℝ, E) N (P.metric (σ i) B.time)).real
      (B.rowMap i '' B.set)) B.spatialVolume < ε := by
  classical
  rcases B.set.eq_empty_or_nonempty with empty | ⟨x, hx⟩
  · exact Eventually.of_forall (fun _ => by simpa only [spatialVolume, empty, image_empty,
      measureReal_empty, dist_self] using pos)
  obtain ⟨o, choices⟩ := P.prescribed_compact_mass_comparison_of_strict_past past conc
    σ mono B.chart
  obtain ⟨c, domain, rows, maps⟩ := choices B.time B.live ⊤ ⟨x, mem_univ x⟩
  let incl (y : B.chart.lim.Carrier) : c.domain := ⟨y, by rw [domain]; exact mem_univ y⟩
  have compact := B.compact.image (show Continuous incl from continuous_id.subtype_mk _)
  have projected : Subtype.val '' (incl '' B.set) = B.set := by
    rw [image_image]
    exact image_id _
  have cv := c.tendsto_volume_on_compact (incl '' B.set) compact
  rw [projected] at cv
  obtain ⟨n, enough⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp cv ε pos)
  apply eventually_atTop.mpr
  refine ⟨n + o, fun i hi => ?_⟩
  have clock : i - o + o = i := Nat.sub_add_cancel (by omega)
  have eqrow : c.seq (i - o) = σ i := (congrFun rows (i - o)).trans (congrArg σ clock)
  obtain ⟨live, embed⟩ := maps (i - o)
  have images : c.embed (i - o) '' (incl '' B.set) = B.rowMap i '' B.set := by
    rw [image_image]
    apply image_congr
    intro y _
    exact ((embed (incl y)).trans (B.rowMap_of_live (i - o + o) live y).symm).trans
      (congrArg (fun k => B.rowMap k y) clock)
  simpa only [eqrow, images, spatialVolume] using enough (i - o) (by omega)

/-- At the selected row the chart is live, both compact measures are accurate,
and the prescribed derivative of the pulled-back metric is accurate on that very set. -/
def TestsMetricVolumeAndHeat (B : NativeClosedStageCompactSet P σ) (order i : ℕ) (ε : ℝ) : Prop :=
  B.time ∈ (B.chart.chart i).times ∧ IsCompact (B.rowMap i '' B.set) ∧
    dist ((P.sliceKernel B.time (σ i)).real (B.rowMap i '' B.set)) B.mass < ε ∧
    dist ((riemannianVolumeMeasure 𝓘(ℝ, E) N (P.metric (σ i) B.time)).real
      (B.rowMap i '' B.set)) B.spatialVolume < ε ∧
    ∃ hd : IsLocalDiffeomorph (𝓡 B.chart.lim.dim) (𝓡 (B.chart.chart i).dim) ∞ (B.chart.toCarrier i),
      metricDerivNormSupOn B.set order
        (localPullMetric ((B.chart.chart i).metric B.time) (B.chart.toCarrier i) hd)
        (B.chart.lim.metric B.time) (B.chart.lim.metric B.time) < ε

/-- Every derivative order and both measures can be tested on the same actual row. -/
theorem eventually_tests_metric_volume_and_heat (B : NativeClosedStageCompactSet P σ)
    (mono : StrictMono σ) (past : Iio (0 : ℝ) ⊆ Q.times)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (j : ℕ) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ i in atTop, B.TestsMetricVolumeAndHeat j i ε := by
  have window : Icc B.time B.time ⊆ B.chart.lim.times := by
    simpa only [Icc_self, singleton_subset_iff] using interior_subset B.live
  have jets := B.chart.metric_tendsto B.set B.compact B.time B.time window j ε pos
  filter_upwards [B.eventually_compact_mass mono past conc pos,
    B.eventually_spatial_volume mono past conc pos, jets] with i mass volume metric
  obtain ⟨hd, bound⟩ := metric
  exact ⟨mass.1, mass.2.1, mass.2.2, volume, hd, bound B.time ⟨le_rfl, le_rfl⟩⟩

end NativeClosedStageCompactSet
end RicciFlow.VolumeDichotomy
