/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupTrackedLabels
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MovingCurvatureNorms
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupChartMetric
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartMovingMetric
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq

/-! # Curvature derivative limits of original spatial labels in a regular first-flow chart -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Manifold Topology NNReal
namespace BryantBlueprint.FirstBlowupSlab
universe u v
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)}
  {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)] {a b : ℝ} (B : FirstBlowupSlab S t p l a b)
  {F : MetricFlow.{u} (Ioc a b)} {ν : F.ConjugateHeatFlow}
  {ρ : ℕ → ℕ} {U J : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (B.nativePairs B.rescaled ν ρ o).flow) U}
local notation "Ps" => B.nativePairs B.rescaled ν ρ

/-- Measured convergence to an interior physical chart identifies every scalar
curvature derivative norm of the closed stages, including at varying times. -/
theorem tendsto_curvature_of_spatialLabelsConverge (K : ConvergenceChart (Ps) C J)
    (hd : K.lim.dim = 4) {κ : ℕ → ℕ} (hκ : StrictMono κ) {x : K.lim.Carrier}
    {r : ℝ} (hr : r ∈ interior K.lim.times) {rs : ℕ → Ioo a b} {xs : ℕ → S.Space}
    (h : B.SpatialLabelsConverge (C := C) (J := J) κ xs rs
      (K.lim.toSpaceTime (x, ⟨r, interior_subset hr⟩))) (k : ℕ) :
    Tendsto (fun n => curvDerivNorm k (B.metric (ρ (κ n)) (rs n)) (xs n)) atTop
      (𝓝 (curvDerivNorm k (K.lim.metric r) x)) := by
  let Z (n : ℕ) : (Ps (some (κ n))).flow.SpaceTime :=
    ⟨⟨rs n, Ioo_subset_Ioc_self (rs n).2⟩, B.stageSlicePoint (ρ (κ n)) _ (rs n).2.2 (xs n)⟩
  obtain ⟨w, hw, hconv⟩ := (K.converges_iff κ hκ x ⟨r, interior_subset hr⟩ Z).mp h
  let L := K.comp hκ
  have hc := L.metricCInf_at_tendsto_time hr ((continuous_snd.tendsto _).comp hconv)
  have hlim := SphericalEnd.tendsto_curvature_norm_of_metric_limit (d := L.lim.dim)
    (M := L.lim.Carrier) hd hc
    ((continuous_fst.tendsto _).comp hconv) k
  apply hlim.congr'
  filter_upwards [hw, hκ.tendsto_atTop.eventually K.eventually_embedding] with n hwn he
  obtain ⟨hst, _, hpoint⟩ := hwn
  have htime : (w n).2 = (rs n : ℝ) := congrArg
    (fun z : (Ps (some (κ n))).flow.SpaceTime => (z.time : ℝ)) hpoint
  have hlabel := congrArg (fun z : (Ps (some (κ n))).flow.SpaceTime => z.point.val) hpoint
  let y := K.toCarrier (κ n) (w n).1
  let σ : (K.chart (κ n)).times := ⟨(w n).2, hst⟩
  let π (v : (K.chart (κ n)).Carrier) : S.Space := ((K.chart (κ n)).slice σ v).val
  have hy : π y = xs n := hlabel
  obtain ⟨_, _, hπ, hmetric⟩ := B.stageChart_pullMetric B.rescaled (ρ (κ n))
    (K.chart (κ n)) σ (htime.trans_lt (rs n).2.2) y
  change curvDerivNorm k (L.pulledMetricAt n (w n).2) (w n).1 = _
  have hpull : L.pulledMetricAt n (w n).2 =
      localPullMetric ((K.chart (κ n)).metric (w n).2) (K.toCarrier (κ n)) he.2.2 :=
    dite_eq_left he.2.2
  calc
    _ = curvDerivNorm k ((K.chart (κ n)).metric σ) y :=
      (congrArg (fun m : SmoothRiemannianMetric (𝓡 K.lim.dim) K.lim.Carrier =>
        curvDerivNorm k m (w n).1) hpull).trans
        (curvDerivNorm_localPullMetric _ (K.toCarrier (κ n)) he.2.2 k (w n).1)
    _ = curvDerivNorm k (B.metric (ρ (κ n)) (w n).2) (π y) :=
      (congrArg (fun m => curvDerivNorm k m y) hmetric.symm).trans
        (curvDerivNorm_localPullMetric _ π hπ k y)
    _ = _ := congrArg₂ (fun s z => curvDerivNorm k (B.metric (ρ (κ n)) s) z) htime hy

end BryantBlueprint.FirstBlowupSlab
