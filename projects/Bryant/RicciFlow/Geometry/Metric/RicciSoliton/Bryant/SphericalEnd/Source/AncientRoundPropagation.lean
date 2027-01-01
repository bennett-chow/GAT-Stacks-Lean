/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.BoundedStripSliceMetric
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundStripMarking
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundCylinderContinuation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PastRoundSliceContinuation

/-! # Exact forward propagation of a round ancient ray in a physical tangent

Select one round initial slice in the intersection of the observed past window
and the global bounded-curvature strip. Forward uniqueness compares the actual
chart to the marked shrinking cylinder until a time strictly after the window.
Iteration then covers every negative time.
-/
noncomputable section
open Set Filter MeasureTheory Manifold Bamler DifferentialGeometry DifferentialGeometry.Geometry
open Bamler.MetricFlow Bamler.MetricFlowPair DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness RicciFlow.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped Topology Manifold ContDiff
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
open SphericalEnd
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
local notation "V" => ofConjugateHeatFlowSupport μ
variable {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
    {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}
    (D : B.RadiusAtlas p)

include D in
/-- Every negative upper endpoint of an almost-everywhere round window lies in a
closed future interval of exact roundness. The choice of step may depend on the window. -/
theorem RadiusAtlas.exists_round_future_buffer_of_round_window
    (hf : (V).flow.IsFutureContinuous) {a b : ℝ} (hab : a < b) (hb : b < 0)
    (hr : ∀ᵐ t : ℝ, ∀ ht : t ∈ Ioo a b,
      ∃ e : (V).flow.Slice ⟨t, (ht.2.trans hb).le⟩ ≃ RoundCylinder,
        ∀ x y, edist x y = cylinderSliceEDist ⟨t, ht.2.trans hb⟩ (e x) (e y)) :
    ∃ δ > (0 : ℝ), ∃ hδ : b + δ < 0, ∀ t : ℝ, ∀ ht : t ∈ Icc b (b + δ),
      ∃ e : (V).flow.Slice ⟨t, (ht.2.trans_lt hδ).le⟩ ≃ RoundCylinder,
        ∀ x y, edist x y = cylinderSliceEDist ⟨t, ht.2.trans_lt hδ⟩ (e x) (e y) := by
  classical
  obtain ⟨d, hd, C, φ, hdim, htimes, hneg, hφ, hbound⟩ :=
    D.exists_global_chart_across_round_window hf hab hb hr
  have hl : max a (b-d) < b := max_lt hab (sub_lt_self _ hd)
  obtain ⟨s, hs, hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hl)).ne' (ae_restrict_of_ae hr)
  obtain ⟨e, he⟩ := hgood (show s ∈ Ioo a b from ⟨(le_max_left ..).trans_lt hs.1, hs.2⟩)
  have hsc : s ∈ φ.times := htimes ▸ ⟨(le_max_right ..).trans_lt hs.1, by linarith [hs.2]⟩
  let l := b + d / 2
  have hsl : s < l := hs.2.trans (by dsimp [l]; linarith)
  have hlb : l < b+d := by dsimp [l]; linarith
  have hlneg := hlb.trans hneg
  have hlc : l ∈ φ.times := htimes ▸ ⟨by dsimp [l]; linarith, hlb⟩
  obtain ⟨Φ, _, hinit⟩ := exists_round_diffeomorph_of_bijective_chart_slice φ hdim
    ⟨s,hsc⟩ (hs.2.trans hb) (hφ _) e he
  let : ConnectedSpace φ.Carrier := Φ.symm.surjective.connectedSpace Φ.symm.continuous
  let : NeZero (Module.finrank ℝ (Euc φ.dim)) := ⟨by simp [hdim,Euc]⟩
  let U := toSolutionOn φ.metric (RealTimeInterval.closed s l hsl.le)
  obtain ⟨hU,hκ⟩ := φ.solutionOn_closed_of_curvature_bound hsc hlc hsl hbound
  have hp := roundCylinder_forward_unique U hU hsl hlneg (Subset.rfl) (Subset.rfl)
    (sq_nonneg C) hκ Φ hinit
  refine ⟨d/2, half_pos hd, hlneg, ?_⟩
  intro t ht
  have hst : t ∈ Icc s l := ⟨hs.2.le.trans ht.1,ht.2⟩
  have htc := φ.ordConnected_times.out hsc hlc hst
  let v : φ.times := ⟨t,htc⟩
  let j := Equiv.ofBijective (φ.slice v) (hφ v)
  let θ := j.symm.trans Φ.toEquiv
  refine ⟨θ, ?_⟩
  rintro x y
  obtain ⟨q,rfl⟩ := j.surjective x
  obtain ⟨w,rfl⟩ := j.surjective y
  have hdist := (φ.connected_edist_complete_of_full_slice v
    (isLeftAccumulationTime_Iic (ht.2.trans_lt hlneg).le) (hφ v).2
    (D.isIntrinsic hf _) ((V).nonempty_slice _)).2.1 q w
  change edist (φ.slice v q) (φ.slice v w) = _
  rw [hdist]
  change riemannianEDistOf (φ.metric t) q w = _
  have hmetric : φ.metric t = _ := hp t hst (ht.2.trans_lt hlneg)
  rw [hmetric, riemannianEDistOf_pullbackMetricCross]
  simp [θ, j, cylinderSliceEDist]

include D in
/-- An almost-everywhere round ancient ray in a future-continuous supported physical
tangent forces an entire round metric slice at every negative time. -/
theorem RadiusAtlas.hasRoundThreeCylinderSlices_of_ancient_round_ray
    (hf : (V).flow.IsFutureContinuous) {b : ℝ} (hb : b < 0)
    (hr : ∀ᵐ t : ℝ, ∀ ht : t < b, ∃ e : (V).flow.Slice ⟨t, (ht.trans hb).le⟩ ≃ RoundCylinder,
      ∀ x y, edist x y = cylinderSliceEDist ⟨t, ht.trans hb⟩ (e x) (e y)) :
    HasRoundThreeCylinderSlices (V) :=
  round_slices_of_buffered_ancient_extension (Q := V) (fun t ht =>
    mem_Iic.mpr (show t < 0 from ht).le) hb hr fun c hc h =>
    D.exists_round_future_buffer_of_round_window hf (sub_lt_self c zero_lt_one) hc h

end BryantBlueprint.PhysicalSourceSlabs
