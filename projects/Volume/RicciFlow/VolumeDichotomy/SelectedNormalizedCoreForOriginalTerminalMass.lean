/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SelectedPhysicalCoreAtTangentRepresentatives
import RicciFlow.VolumeDichotomy.ClosedCalibratedPhysicalSliceExhaustion
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-! # Near-full terminal mass in the actual normalized chart-test ball -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
private local instance {I : Set ℝ} (Q : MetricFlowPair.{u} I) (t : Q.times) :
    MeasurableSpace (Q.flow.Slice t) := Q.flow.measurableSpace t

namespace SelectedInteriorTangentSlices
variable {h b : ℝ} {Q : MetricFlowPair.{u} (Iic h)} {full : Q.times = Iic h} {hb : b < h}
  {z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩}
  {T : MetricFlowPair.{u} (Iic (0 : ℝ))} {scale : ℕ → ℝ≥0} [∀ n, NeZero (scale n)]
  (S : SelectedInteriorTangentSlices Q full hb z T scale)
  (hint : ∀ t, (closedLimitStrictPast Q full).IsIntrinsicAt t)

set_option backward.isDefEq.respectTransparency false in
/-- The radius is a fixed physical radius times the actual tangent length scale.
The mass and the sets are exactly those of the physical-source chart exhaustion. -/
theorem SourceCentersWithVolume.original_terminal_mass_in_scaled_chart_test_ball
    (diverges : Tendsto (fun i => (scale i : ℝ)) atTop atTop)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (pole : Q.HasSingletonSlice h)
    {q : T.flow.Slice ⟨S.time, S.mem_times none⟩} (P : S.SourceCentersWithVolume hint q)
    (δ : ℝ) (positive : 0 < δ) :
    ∃ A > (0 : ℝ), ∀ᶠ n in atTop,
      let k := P.rows n
      let c : ℝ := scale (S.subseq k)
      let t := S.physicalTime k
      let old := S.original hint k
      let D := S.normalized hint k
      let law := (closedOriginalStrictPastPair Q full).conjugate.probability t
      1 - δ < law.toMeasure.real (old.identify ''
        riemannianClosedBallOf D.model.metric (P.point n) (c*A)) := by
  obtain ⟨A,hA,tail⟩ := P.original_terminal_mass_in_one_physical_radius
    S hint diverges conc pole δ positive
  refine ⟨A,hA,?_⟩
  filter_upwards [tail] with n h
  let k := P.rows n
  let c := scale (S.subseq k)
  let old := S.original hint k
  let D := S.normalized hint k
  have scaled : riemannianClosedBallOf D.model.metric (P.point n) ((c : ℝ)*A) =
      riemannianClosedBallOf old.model.metric (P.point n) A := by
    change riemannianClosedBallOf
      (scaleMetric ((c : ℝ)^2) (sq_scale_pos (c := c)) old.model.metric) _ _ = _
    simpa only [Real.sqrt_sq c.coe_nonneg] using
      riemannianClosedBallOf_scaleMetric ((c : ℝ)^2) (sq_scale_pos (c := c))
        old.model.metric (P.point n) A
  have included : Metric.ball (old.identify (P.point n)) A ⊆ old.identify ''
      riemannianClosedBallOf D.model.metric (P.point n) ((c : ℝ)*A) := by
    rw [scaled]
    intro y near
    refine ⟨old.identify.symm y,?_,old.identify.apply_symm_apply _⟩
    change riemannianEDistOf old.model.metric _ _ ≤ _
    rw [← old.edist_eq,old.identify.apply_symm_apply,edist_comm]
    exact (edist_lt_ofReal.mpr near).le
  exact h.trans_le (measureReal_mono included)

end SelectedInteriorTangentSlices
end RicciFlow.VolumeDichotomy
