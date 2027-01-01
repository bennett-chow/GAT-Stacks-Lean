/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundRepresentativeCurvature
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartSliceDensity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalRoundChartScalar

/-! # A dense family of original geometric comparisons in round tangent slices

The measured isometry with the prescribed round tangent holds at a conull
set of times. Almost every negative slice contains a dense family of points
where the original compact flows converge in smooth charts. Each chart slab
has the round scalar formula even at times omitted by the measured isometry.
-/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry.Curvature Bamler.SmoothFlow
open scoped Topology
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}
  {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- Scalar curvature of actual closed-flow comparison points, throughout
any nondegenerate compact negative-time slab of a convergence chart. The
convergence is spatially uniform on each compact set at the specified time. -/
theorem RadiusAtlas.tendsto_physicalScalar_on_round_slab
    (D : B.RadiusAtlas p) (hq : HasRoundThreeCylinderSlices Q)
    (e : Q.AEIsometry (ofConjugateHeatFlowSupport μ)) (j : D.chartIndex)
    {a b t : ℝ} (hab : a < b) (hb : b < 0) (ht : t ∈ Icc a b)
    (hs : Icc a b ⊆ (D.chart j).lim.times)
    {L : Set (D.chart j).lim.Carrier} (hL : IsCompact L) :
    let K := D.chart j
    TendstoUniformlyOn (fun n x => pullFun (K.chart n) (K.toCarrier n)
      (B.physicalScalar (D.index n)) (t,x)) (fun _ => 6 / (-4 * t)) atTop L := by
  let K := D.chart j
  have ht₀ := ht.2.trans_lt hb
  have horig := K.tendstoUniformlyOn_metricScalarAt (hs ht) hL
  apply (horig.congr ?_).congr_right
  · intro x _
    exact regularChart_scalar_on_round_representative_slab hq e K.lim hab hb hs x ht
  · filter_upwards [K.eventually_embedding] with n hn
    intro x _
    let htₙ := hn.1 (hs ht)
    change metricScalarAt ((K.chart n).metric t) (K.toCarrier n x) =
      SmoothConvergence.pullFun (K.chart n) (K.toCarrier n) (B.physicalScalar (D.index n)) (t,x)
    simpa only [SmoothConvergence.pullFun, dite_eq_left htₙ, physicalScalar,
      RegularChart.toSpaceTime] using
      B.supportedChart_scalar (D.index n) (K.chart n) ⟨t, htₙ⟩ ht₀ (K.toCarrier n x)

/-- In almost every negative slice, every nonempty open set contains the
image of a four-dimensional original approximation chart point of positive,
explicit scalar curvature. All quantifiers use the same physical sequence. -/
theorem RadiusAtlas.ae_exists_round_point_in_open
    (D : B.RadiusAtlas p) (hc : (ofConjugateHeatFlowSupport μ).flow.IsHConcentrated (bamlerHn 4))
    (hq : HasRoundThreeCylinderSlices Q) (e : Q.AEIsometry (ofConjugateHeatFlowSupport μ)) :
    let P := ofConjugateHeatFlowSupport μ
    ∀ᵐ t : ℝ, ∀ ht : t ∈ P.times, t < 0 → ∀ U : Set (P.flow.Slice ⟨t,ht⟩),
      IsOpen U → U.Nonempty → ∃ (j : D.chartIndex) (h : t ∈ (D.chart j).lim.times)
        (x : (D.chart j).lim.Carrier), (D.chart j).lim.slice ⟨t,h⟩ x ∈ U ∧
          (D.chart j).lim.dim = 4 ∧ metricScalarAt ((D.chart j).lim.metric t) x = 6 / (-4 * t) := by
  filter_upwards [D.ae_dense_slice hc, ae_regularChart_curvature_of_round_representative hq e]
    with t hd hR
  intro ht ht₀ U ho hU
  obtain ⟨y, hyU, hy⟩ := (hd ht ht₀).inter_open_nonempty U ho hU
  obtain ⟨j, ⟨⟨x, s⟩, h⟩⟩ := mem_iUnion.mp hy
  have hst : (s : ℝ) = t := congrArg (fun z => (MetricFlow.SpaceTime.time z : ℝ)) h
  obtain ⟨s, hs⟩ := s
  dsimp at hst
  subst s
  have hxy : (D.chart j).lim.slice ⟨t,hs⟩ x = y := by
    exact eq_of_heq (MetricFlow.SpaceTime.mk.inj h).2
  exact ⟨j, hs, x, hxy ▸ hyU, hR ht₀ _ hs x⟩

end BryantBlueprint.PhysicalSourceSlabs
