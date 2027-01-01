/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalChartMetric
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundRegularSlice
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalSubsequencePairs

/-! # The actual physical scalar limit on every compact part of a round regular chart -/
noncomputable section
open Set Filter Topology Bamler Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Topology ENNReal Manifold ContDiff
namespace BryantBlueprint.PhysicalSourceSlabs
universe u v
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} (B : PhysicalSourceSlabs R)

/-- True scalar curvature of a supported physical source point. -/
def physicalScalar (j : ℕ) (z : (B.supportedPair j).flow.SpaceTime) : ℝ :=
  metricScalarAt (R.physicalMetricFamily (B.index j) z.time) z.point.val

/-- The genuine original scalar curvatures, in Bamler's comparison charts,
converge uniformly to the calibrated spherical cylinder value on every
compact subset of every strictly past limit chart. -/
theorem tendstoUniformlyOn_physicalScalar_of_round {ρ : ℕ → ℕ} {A J : Set ℝ}
    {C : Correspondence.{u, v} (fun o => (B.subsequencePairs ρ o).flow) A}
    (hround : HasRoundThreeCylinderSlices (ofConjugateHeatFlowSupport μ))
    (K : ConvergenceChart (B.subsequencePairs ρ) C J) {t : ℝ} (ht : t ∈ K.lim.times)
    (ht₀ : t < 0) {L : Set K.lim.Carrier} (hL : IsCompact L) :
    TendstoUniformlyOn (fun n x => pullFun (K.chart n) (K.toCarrier n)
      (B.physicalScalar (ρ n)) (t,x)) (fun _ => 6 / (-4 * t)) atTop L := by
  obtain ⟨_,e,he⟩ := hround ⟨t, ht₀⟩
  have horig := K.tendstoUniformlyOn_metricScalarAt ht hL
  apply (horig.congr ?_).congr_right
  · intro x _
    exact regularChart_scalar_of_round_slice K.lim ⟨t,ht⟩ ht₀ e he x
  · filter_upwards [K.eventually_embedding] with n hn
    intro x _
    let htₙ := hn.1 ht
    simpa only [SmoothConvergence.pullFun, dite_eq_left htₙ, physicalScalar,
      RegularChart.toSpaceTime] using
      B.supportedChart_scalar (ρ n) (K.chart n) ⟨t,htₙ⟩ ht₀ (K.toCarrier n x)

end BryantBlueprint.PhysicalSourceSlabs
