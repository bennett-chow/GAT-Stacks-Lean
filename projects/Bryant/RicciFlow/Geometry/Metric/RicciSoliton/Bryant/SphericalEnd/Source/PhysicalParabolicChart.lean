/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalMovingChart
import RicciFlow.Bamler.MetricFlow.OriginalSupportChartContinuity

/-! # Physical convergence in fixed spatial coordinates on an entire time interval -/
noncomputable section
open Set Filter Topology Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Manifold Topology ContDiff NNReal
namespace BryantBlueprint.PhysicalSourceSlabs
universe u v
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} (B : PhysicalSourceSlabs R)
  {ρ : ℕ → ℕ} {A J : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (B.subsequencePairs ρ o).flow) A}

/-- With spatial points labelled in the closed source manifold, a supported
convergence chart has a fixed spatial embedding on each compact time window. -/
theorem eventually_chartPointAt_constant_on_Icc (K : ConvergenceChart (B.subsequencePairs ρ) C J)
    {a b : ℝ} (hab : Icc a b ⊆ interior K.lim.times) (hb : b < 0) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ r ∈ Icc a b, B.chartPointAt K n t = B.chartPointAt K n r := by
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (R.time 0) (R.pole 0)
  filter_upwards [K.eventually_embedding] with n hn
  have hstage : Icc a b ⊆ (K.chart n).openTimes := fun q hq =>
    ⟨hn.1 (interior_subset (hab hq)), mem_nhdsWithin_of_mem_nhds
      (mem_of_superset (isOpen_interior.mem_nhds (hab hq)) (interior_subset.trans hn.1))⟩
  intro t ht r hr
  funext x
  rw [B.chartPointAt_of_mem K n (hstage ht).1, B.chartPointAt_of_mem K n (hstage hr).1]
  exact SmoothFlow.original_support_worldline ordConnected_Ioc (exists_earlier_source_time (ρ n))
    (B.ricci (ρ n)) (B.rescaled (ρ n)) (greatest (ρ n))
    ((S.coords (R.physicalPoleTime (B.index (ρ n)))).symm (R.physicalPole (B.index (ρ n))))
    (K.chart n) hstage hb (K.toCarrier n x) ⟨t, ht⟩ ⟨r, hr⟩

/-- All covariant spatial jets of the pulled-back metrics converge uniformly
through a fixed parabolic time band in one physical embedding of the chart. -/
theorem eventually_chartPointAt_parabolic_metric (K : ConvergenceChart (B.subsequencePairs ρ) C J)
    {a b r : ℝ} (hab : Icc a b ⊆ interior K.lim.times) (hb : b < 0) (hr : r ∈ Icc a b)
    (p : K.lim.Carrier) {L : Set K.lim.Carrier} (hL : IsCompact L) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ h : IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 4) ∞ (B.chartPointAt K n r),
      ∀ t ∈ Icc a b, metricDerivNormSupOn L k
        (localPullMetric (R.physicalMetricFamily (B.index (ρ n)) t) (B.chartPointAt K n r) h)
        (K.lim.metric t) (K.lim.metric t) < ε := by
  filter_upwards [K.eventually_embedding, B.eventually_chartPointAt_constant_on_Icc K hab hb,
    K.metric_tendsto L hL a b (hab.trans interior_subset) k ε hε] with n he hconst hmetric
  have hip (t : ℝ) (ht : t ∈ Icc a b) :
      ∃ h : IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 4) ∞ (B.chartPointAt K n r),
        localPullMetric (R.physicalMetricFamily (B.index (ρ n)) t) (B.chartPointAt K n r) h =
          localPullMetric ((K.chart n).metric t) (K.toCarrier n) he.2.2 := by
    let τ : (K.chart n).times := ⟨t, he.1 (interior_subset (hab ht))⟩
    let π : (K.chart n).Carrier → S.Space := fun y => ((K.chart n).slice τ y).val
    obtain ⟨_, hπ, hg⟩ := B.supportedChart_pullMetric (ρ n) (K.chart n) τ (ht.2.trans_lt hb)
      (K.toCarrier n p)
    have hf : IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 4) ∞ (π ∘ K.toCarrier n) :=
      isLocalDiffeomorph_comp hπ he.2.2
    have heq : B.chartPointAt K n r = π ∘ K.toCarrier n := (hconst r hr t ht).trans
      (funext fun y => B.chartPointAt_of_mem K n τ.2 y)
    rw [heq]
    exact ⟨hf, (localPullMetric_comp _ π (K.toCarrier n) hπ he.2.2 hf).symm.trans
      (congrArg (fun G => localPullMetric G (K.toCarrier n) he.2.2) hg)⟩
  refine ⟨(hip r hr).choose, fun t ht => ?_⟩
  rw [(hip t ht).choose_spec]
  exact hmetric.choose_spec t ht

end BryantBlueprint.PhysicalSourceSlabs
