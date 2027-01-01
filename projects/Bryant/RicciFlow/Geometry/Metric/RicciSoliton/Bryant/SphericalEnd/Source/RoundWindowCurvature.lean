/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundWindowUniformRadius
import RicciFlow.Bamler.Regularity.CurvatureRadiusCylinder
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRegularClauses
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.TensorConvergence
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback

/-! # Curvature of the limiting smooth charts throughout a buffered round window -/
noncomputable section
open Set Filter MeasureTheory Real Bamler DifferentialGeometry Manifold
open DifferentialGeometry.Geometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Topology ENNReal Manifold ContDiff
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
open SphericalEnd
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}
local notation "P" => ofConjugateHeatFlowSupport μ

/-- The limiting original radius controls the Riemann tensor of any converging chart
at its marked point and time, evaluated in the true limiting smooth metric. -/
theorem RadiusAtlas.chart_curvature_le_of_lt_original_radius (D : B.RadiusAtlas p)
    (K : ConvergenceChart (B.subsequencePairs D.index) D.terminalCorrespondence {0})
    {s : ℝ} (hs : s ∈ interior K.lim.times) (hs₀ : s < 0) (x : K.lim.Carrier)
    {r : ℝ} (hr : 0 < r) (hR : ENNReal.ofReal r < D.radius (K.lim.toSpaceTime
      (x, ⟨s, interior_subset hs⟩))) : curvDerivNorm 0 (K.lim.metric s) x ≤ r⁻¹ ^ 2 := by
  classical
  let z := K.lim.toSpaceTime (x, ⟨s, interior_subset hs⟩)
  let d (j : ℕ) : (B.subsequencePairs D.index (some j)).flow.SpaceTime :=
    ⟨⟨0,(greatest (D.index j)).1⟩,Classical.choice ((B.supportedPair (D.index j)).nonempty_slice _)⟩
  let xs (n : ℕ) : (B.subsequencePairs D.index (some n)).flow.SpaceTime :=
    if hn : s ∈ (K.chart n).times then (K.chart n).toSpaceTime (K.toCarrier n x,⟨s,hn⟩) else d n
  have hc := (K.convergesIff_self x ⟨s,interior_subset hs⟩ xs).2
    ⟨fun _ => (x,s), K.eventually_embedding.mono (fun n hn =>
      ⟨hn.1 (interior_subset hs), interior_subset hs,
        by simp only [xs,dite_eq_left (hn.1 (interior_subset hs))]⟩),
      tendsto_const_nhds⟩
  have he := D.point_iff id
  rw [Option.map_id] at he
  have hlim := D.supported_point_limits z hs₀ xs ((he _ _).mp hc)
  have hR' := hlim.eventually_const_lt hR
  have hm := (K.metricCInf_at_tendsto_time hs (tendsto_const_nhds (x := s))) {x}
    isCompact_singleton 2
  apply le_of_tendsto (hm.tendsto_curvDerivNorm_zero isCompact_singleton (mem_singleton x))
  have hmet := B.eventually_chartPointAt_pullMetric K hs (tendsto_const_nhds (x := s)) x
  filter_upwards [hR',hmet,K.eventually_embedding] with n hn hg ht
  obtain ⟨_,h,heq⟩ := hg
  rw [← heq,curvDerivNorm_localPullMetric]
  have hsn := ht.1 (interior_subset hs)
  have hstage : s ∈ physicalWindow (D.index n) := (K.chart n).times_subset hsn
  have hq := curvDerivNorm_zero_le_of_lt_curvatureRadius (B.originalSolution (D.index n))
    (t := s) hstage hr (x := B.chartPointAt K n s x)
  apply hq
  rw [B.chartPointAt_of_mem K n hsn x]
  have heq' : xs n = (K.chart n).toSpaceTime (K.toCarrier n x,⟨s,hsn⟩) := dite_eq_left hsn
  change ENNReal.ofReal r < curvatureRadius (B.originalSolution (D.index n)) (xs n).point.val
    (xs n).time at hn
  rw [heq'] at hn
  exact hn

/-- The same estimate in every regular chart, including flow boxes other than the
chosen convergence charts. Both norms are read in the intrinsic smooth slice metric. -/
theorem RadiusAtlas.regularChart_curvature_le_of_lt_original_radius (D : B.RadiusAtlas p)
    (φ : (P).flow.RegularChart) {s : ℝ} (hs : s ∈ interior φ.times) (hs₀ : s < 0)
    (x : φ.Carrier) {r : ℝ} (hr : 0 < r)
    (hR : ENNReal.ofReal r < D.radius (φ.toSpaceTime (x, ⟨s, interior_subset hs⟩))) :
    curvDerivNorm 0 (φ.metric s) x ≤ r⁻¹ ^ 2 := by
  let z := φ.toSpaceTime (x, ⟨s, interior_subset hs⟩)
  obtain ⟨j,⟨⟨y,v⟩,hy⟩⟩ := D.mem_chart_of_positive_radius z hs₀
    ((ENNReal.ofReal_pos.mpr hr).trans hR)
  let K := D.chart j
  have ht : (v : ℝ) = s := congrArg (fun z : (P).flow.SpaceTime => (z.time : ℝ)) hy
  have hi : s ∈ interior K.lim.times := ht ▸ K.mem_interior_times D.setting y v.2
    (mem_Iic.mpr le_rfl) (ht ▸ hs₀)
  have hv : v = ⟨s,interior_subset hi⟩ := Subtype.ext ht
  rw [hv] at hy
  have hdim : φ.dim = K.lim.dim := RegularChart.dim_eq_of_toSpaceTime_eq φ K.lim
    (interior_subset hs) (interior_subset hi) hy.symm
  let hφ := φ.mem_openTimes_of_mem_nhds (mem_interior_iff_mem_nhds.mp hs)
  let hK := K.lim.mem_openTimes_of_mem_nhds (mem_interior_iff_mem_nhds.mp hi)
  have heq : φ.toSliceManifold hφ hdim x = K.lim.toSliceManifold hK rfl y :=
    SliceManifold.ext (Subtype.ext hy.symm)
  have hnat := φ.curvDerivNorm_eq_curvDerivNorm_sliceMetric hφ hdim 0 x
  have hcmp := K.lim.curvDerivNorm_eq_curvDerivNorm_sliceMetric hK rfl 0 y
  rw [heq] at hnat
  exact (hnat.trans hcmp.symm).le.trans
    (D.chart_curvature_le_of_lt_original_radius K hi hs₀ y hr (by rw [hy]; exact hR))

/-- All original atlas charts have one curvature bound on the entire spatially
unbounded strip. At each of its times the same charts cover the full slice. -/
theorem RadiusAtlas.exists_bounded_curvature_after_round_window (D : B.RadiusAtlas p)
    {a b : ℝ} (hab : a < b) (hb : b < 0)
    (hround : ∀ᵐ t : ℝ, ∀ (ht : t ∈ Ioo a b),
      ∃ θ : (P).flow.Slice ⟨t, (ht.2.trans hb).le⟩ ≃ RoundCylinder,
        ∀ y z, edist y z = cylinderSliceEDist ⟨t, ht.2.trans hb⟩ (θ y) (θ z)) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ b + δ < 0 ∧
      (∀ z : (P).flow.SpaceTime, (z.time : ℝ) ∈ Icc (b - δ/2) (b + δ) →
        ENNReal.ofReal c ≤ D.radius z ∧ ∃ j, z ∈ range (D.chart j).lim.toSpaceTime) ∧
      ∀ φ : (P).flow.RegularChart, ∀ s ∈ Icc (b - δ/2) (b + δ), s ∈ interior φ.times →
        ∀ x : φ.Carrier, curvDerivNorm 0 (φ.metric s) x ≤ (c / 2)⁻¹ ^ 2 := by
  obtain ⟨δ,c,hδ,hc,ht,H⟩ := D.exists_uniform_radius_after_round_window hab hb hround
  refine ⟨δ,c,hδ,hc,ht,H,fun K s hs hI x => ?_⟩
  apply D.regularChart_curvature_le_of_lt_original_radius K hI (hs.2.trans_lt ht) x (half_pos hc)
  apply (ENNReal.ofReal_lt_ofReal_iff hc).mpr (half_lt_self hc) |>.trans_le
  exact (H _ hs).1
end BryantBlueprint.PhysicalSourceSlabs
