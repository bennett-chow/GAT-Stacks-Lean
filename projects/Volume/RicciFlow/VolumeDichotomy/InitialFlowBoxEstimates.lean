/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.FlowBoxCurvatureTransfer
import RicciFlow.VolumeDichotomy.BoundedPastWorldlines
import RicciFlow.VolumeDichotomy.SpatialScalarNaturality

/-! # Scalar noncollapse and the first covariant curvature estimate at a full initial slice -/
noncomputable section
open Set Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
universe u
variable {h : ℝ} {F : MetricFlow.{u} (Iio h)}
  (hin : (Iio h).Nontrivial)
  (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)

/-- The actual full open carrier of the initial slice has the same spatial
noncollapse. Its first curvature derivative satisfies the scalar-relative
bound inherited from the original four-dimensional sequence. -/
theorem full_initial_flowBox_estimates {a : ℝ} {κ : ℝ}
    (hnc :
      let _ := SliceManifold.sigmaCompactSpace (F := F) (t := a) (n := 4) ordConnected_Iio hin
      SpatialScalarNoncollapse (SliceManifold.metric F a 4) κ)
    (hb : HasRegularCurvatureEstimates F) :
    let A : TopologicalSpace.Opens (SliceManifold F a 4) := ⊤
    let g := SliceManifold.flowBoxMetric ordConnected_Iio hin hc A a
    let _ := SliceManifold.sigmaCompactSpace_opens ordConnected_Iio hin A
    SpatialScalarNoncollapse g κ ∧ ∃ C : ℝ, ∀ x : A,
      curvDerivNorm 1 g x ≤ C * (metricScalarAt g x)^((3 : ℝ) / 2) := by
  intro A g inst
  let S := F.regularPartSpacetime ordConnected_Iio hin hc
  let := SliceManifold.sigmaCompactSpace (F := F) (t := a) (n := 4) ordConnected_Iio hin
  have hself (x : SliceManifold F a 4) : a ∈ S.survivalTimes (x : F.regularPart) := by
    simpa only [show S.time (x : F.regularPart) = a from x.time_val] using
      S.time_mem_survivalTimes (x : F.regularPart)
  obtain ⟨e,_,he⟩ := exists_full_slice_diffeomorph_of_mutual_survival hin hc hself hself
  have hnc' := SpatialScalarNoncollapse.pullbackMetricCross (SliceManifold.metric F a 4)
    e rfl hnc
  have hmetric : Diffeomorph.pullbackMetricCross (SliceManifold.metric F a 4) e = g := he
  refine ⟨?_,?_⟩
  · rw [← hmetric]
    exact hnc'
  · obtain ⟨C,_,hC⟩ := hb.slice_bounds
    refine ⟨C 1,?_⟩
    intro x
    have ht := full_flowBox_curvature_at hin hc hself x
    have hd := hC a 4
      (SliceManifold.flowBoxMap ordConnected_Iio hin hc A a (fun y _ => hself y) x) 1
    change curvDerivNorm 1 (SliceManifold.flowBoxMetric ordConnected_Iio hin hc A a) x ≤ _
    rw [ht.2.1 1]
    change _ ≤ C 1 * (metricScalarAt (SliceManifold.flowBoxMetric ordConnected_Iio hin hc A a) x)^_
    rw [ht.1]
    simpa only [Nat.cast_one,show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] using hd

end RicciFlow.VolumeDichotomy
