/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.OrdinarySpecifiedPastFactor
import RicciFlow.VolumeDichotomy.PositiveNativeContinuation

/-! # Continuing the complete ordinary ancient factor through the reference slice -/
noncomputable section
open Set TopologicalSpace Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
attribute [local instance] SpecificMetricThreeFactor.metricSpace SpecificMetricThreeFactor.charted
  SpecificMetricThreeFactor.smooth SpecificMetricThreeFactor.sigmaCompact
variable {h : ℝ} {F : MetricFlow.{u} (Iio h)}

/-- Slice-wise scalar bounds on the closed past, including its terminal slice,
give an ordinary full-slice product on an ancient interval extending past that
slice. The spatial noncollapse constant is halved in the three-factor. -/
theorem InteriorGaussianSplit.exists_ordinary_factor_through_zero
    (L : InteriorGaussianSplit F) (hin : (Iio h).Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (hall : ∀ t : Iio h, ∀ y : F.Slice t, F.HasLocalDimension ⟨t, y⟩ 4)
    (hint : F.IsIntrinsic) (hne : ∀ t : Iio h, Nonempty (F.Slice t))
    (hcone : AmbientRegularCurvatureCone F) {C : ℝ} (hC : 0 ≤ C)
    (htime : ForwardFlowBoxScalarControl F ordConnected_Iio hin hc 4 C)
    (hh : 0 < h) {κ : ℝ}
    (hnc : ∀ r < h,
      let _ := SliceManifold.sigmaCompactSpace (F := F) (t := r) (n := 4) ordConnected_Iio hin
      SpatialScalarNoncollapse (SliceManifold.metric F r 4) κ)
    (hscalar : ∀ r ≤ (0 : ℝ), ∃ K : ℝ, ∀ y : SliceManifold F r 4,
      metricScalarAt (SliceManifold.metric F r 4) y ≤ K) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ hεh : ε < h,
      (∀ r < ε, ∃ K : ℝ, ∀ y : SliceManifold F r 4,
        metricScalarAt (SliceManifold.metric F r 4) y ≤ K) ∧
      ∀ s : Iio ε, L.HasOrdinarySpecifiedPastFactor hin hc ⟨s,s.2.trans hεh⟩ ε (κ/2) := by
  obtain ⟨K,hK⟩ := hscalar 0 le_rfl
  obtain ⟨ε,hε,hεh,hfuture⟩ := exists_positive_native_scalar_bound_and_surjective hh hin hc
    hall hint hne hcone hC (le_max_right K 0) htime (fun x => (hK x).trans (le_max_left K 0))
  have hb (r : ℝ) (hr : r < ε) : ∃ B : ℝ, ∀ y : SliceManifold F r 4,
      metricScalarAt (SliceManifold.metric F r 4) y ≤ B := by
    by_cases hneg : r < 0
    · exact hscalar r hneg.le
    · exact ⟨_,(hfuture r ⟨le_of_not_gt hneg,hr.le⟩).2.1⟩
  exact ⟨ε,hε,hεh,hb,fun s => L.ordinary_specified_past_factor_of_slice_bounds hin hc hall hint
    hne hcone hC htime hεh.le s hb (fun t ht => hnc t (ht.trans hεh))⟩

end RicciFlow.VolumeDichotomy
