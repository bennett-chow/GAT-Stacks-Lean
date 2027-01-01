/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundRegularSlice
import RicciFlow.Geometry.RicciFlowSolution
import RicciFlow.Bamler.MetricFlow.PairIsometry

/-! # Scalar curvature on regular charts of a measured cylindrical tangent

Almost-every-time identification of the slices suffices for a pointwise
curvature identity throughout any nondegenerate compact negative-time slab
of a regular chart. The smooth Ricci flow on the chart supplies the time
continuity needed at the exceptional times of the measured isometry.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open DifferentialGeometry.Geometry.Curvature RicciFlow.Geometry
open scoped Topology
universe u
namespace BryantBlueprint
variable {Q V : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- One conull set of times works simultaneously for every chart and every
chart point, with the metric scalar normalized by the physical tangent time. -/
theorem ae_regularChart_curvature_of_round_representative
    (hq : HasRoundThreeCylinderSlices Q) (e : Q.AEIsometry V) :
    ∀ᵐ t : ℝ, t < 0 → ∀ (φ : V.flow.RegularChart) (_ht : t ∈ φ.times) (p : φ.Carrier),
      φ.dim = 4 ∧ metricScalarAt (φ.metric t) p = 6 / (-4 * t) := by
  have hcommon : ∀ᵐ t : ℝ, t ∈ Q.times → t ∈ e.times := by
    rw [ae_iff]
    exact measure_mono_null (fun _ h => by simpa using h) e.null_left
  filter_upwards [hcommon] with t h
  intro hneg φ ht p
  obtain ⟨hQ, k, hk⟩ := hq ⟨t, hneg⟩
  let j : Q.flow.Slice ⟨t, hQ⟩ ≃ᵢ V.flow.Slice ⟨t, φ.times_subset ht⟩ := e.iso.slice ⟨t, h hQ⟩
  let θ := j.symm.toEquiv.trans k
  have hθ (x y : V.flow.Slice ⟨t, φ.times_subset ht⟩) :
      edist x y = cylinderSliceEDist ⟨t, hneg⟩ (θ x) (θ y) :=
    (j.symm.isometry x y).symm.trans (hk _ _)
  have hacc : IsLeftAccumulationTime V.times t := by
    intro ε hε
    have hvol := isOpen_Ioo.measure_ne_zero volume (nonempty_Ioo.mpr (sub_lt_self t hε))
    obtain ⟨s, hs, hmem⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol
      (ae_restrict_of_ae hcommon)
    obtain ⟨hsQ, _, _⟩ := hq ⟨s, hs.2.trans hneg⟩
    exact ⟨s, e.subset_right (hmem hsQ), hs⟩
  exact ⟨(regularChart_round_slice_of_leftAccumulation φ ⟨t, ht⟩ hneg hacc θ hθ p).1,
    regularChart_scalar_of_round_slice_of_leftAccumulation φ ⟨t, ht⟩ hneg hacc θ hθ p⟩

set_option maxHeartbeats 600000 in
-- Scalar continuity unfolds the smooth closed-slab Ricci flow on the chart.
/-- On a nondegenerate chart slab strictly before the vertex, the round scalar
formula holds at every time, including the ends of the slab. -/
theorem regularChart_scalar_on_round_representative_slab
    (hq : HasRoundThreeCylinderSlices Q) (e : Q.AEIsometry V)
    (φ : V.flow.RegularChart) {a b : ℝ} (hab : a < b) (hb : b < 0)
    (hs : Icc a b ⊆ φ.times) (p : φ.Carrier) :
    EqOn (fun t => metricScalarAt (φ.metric t) p) (fun t => 6 / (-4 * t)) (Icc a b) := by
  have hae : (fun t => metricScalarAt (φ.metric t) p) =ᵐ[volume.restrict (Icc a b)]
      (fun t => 6 / (-4 * t)) := by
    apply (ae_restrict_iff' measurableSet_Icc).2
    filter_upwards [ae_regularChart_curvature_of_round_representative hq e] with t h ht
    exact (h (ht.2.trans_lt hb) φ (hs ht) p).2
  have hR : ContinuousOn (fun q : ℝ × φ.Carrier => metricScalarAt (φ.metric q.1) q.2)
      (Icc a b ×ˢ univ) := (φ.isRicciFlowOn.isSolutionOn_closed hab hs).scalarCont
  apply Measure.eqOn_of_ae_eq hae
  · exact hR.comp (f := fun t : ℝ => (t, p)) (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨ht, trivial⟩)
  · exact continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun t ht =>
      mul_ne_zero (by norm_num) (ht.2.trans_lt hb).ne
  · rw [closure_interior_Icc hab.ne]

end BryantBlueprint
