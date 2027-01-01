/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.BoundedPastWorldlines
import RicciFlow.VolumeDichotomy.CanonicalNativeSliceGeometry
import RicciFlow.VolumeDichotomy.WorldlineGaussianCoordinate
import RicciFlow.VolumeDichotomy.SpatialScalarNaturality

/-! # All-time native geometry on one fixed full spatial carrier -/
noncomputable section
open Set TopologicalSpace Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {h : ℝ} {F : MetricFlow.{u} (Iio h)}
  (L : InteriorGaussianSplit F)
  (hin : (Iio h).Nontrivial)
  (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)

/-- On one fixed native spatial carrier the initial Gaussian coordinate is
smooth and remains harmonic with unit gradient for every transported metric. -/
theorem InteriorGaussianSplit.stationary_native_coordinate_geometry
    (hall : ∀ t : Iio h, ∀ y : F.Slice t, F.HasLocalDimension ⟨t, y⟩ 4)
    (hint : F.IsIntrinsic) (hne : ∀ t : Iio h, Nonempty (F.Slice t))
    (hcone : AmbientRegularCurvatureCone F)
    (a r : Iio h)
    (hsurv : ∀ z : SliceManifold F a 4,
      (r : ℝ) ∈ (F.regularPartSpacetime ordConnected_Iio hin hc).survivalTimes
        (z : F.regularPart)) :
    let A : Opens (SliceManifold F a 4) := ⊤
    let g := SliceManifold.flowBoxMetric ordConnected_Iio hin hc A r
    let b : A → ℝ := fun z => L.nativeSliceCoordinate a z.val
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ b ∧
      (∀ z, laplacian (LeviCivita g) g b z = 0) ∧ ∀ z, normGradSqFun g b z = 1 := by
  intro A g b
  let S := F.regularPartSpacetime ordConnected_Iio hin hc
  let φ := SliceManifold.flowBoxMap ordConnected_Iio hin hc A r (fun y _ => hsurv y)
  have hval {t : Iio h} (z : SliceManifold F t 4) :
      L.nativeSliceCoordinate t z = L.regularPointCoordinate (z : F.regularPart) :=
    congrArg (fun p : F.SpaceTime => L.lineCoordinate p.time p.point)
      (SliceManifold.mk_toSlice t.2 z)
  have heq : (L.nativeSliceCoordinate r) ∘ φ = b := by
    funext z
    have he := L.lineCoordinate_survivalPoint_eq hall hint hcone hin hc (z.val : F.regularPart)
      (S.time_mem_survivalTimes _) (hsurv z.val)
    change L.regularPointCoordinate (S.survivalPoint (z.val : F.regularPart) r) =
      L.regularPointCoordinate (S.survivalPoint (z.val : F.regularPart)
        (S.time (z.val : F.regularPart))) at he
    rw [S.survivalPoint_time] at he
    exact (hval (φ z)).trans (he.trans (hval z.val).symm)
  obtain ⟨hs,hl,hu⟩ := L.nativeSliceCoordinate_geometry hin hall hint hne hcone r
  rw [← heq]
  exact smooth_harmonic_unit_comp_of_local_isometry g (SliceManifold.metric F r 4) φ
    (SliceManifold.isLocalDiffeomorph_flowBoxMap ordConnected_Iio hin hc A r (fun y _ => hsurv y))
    (SliceManifold.injective_flowBoxMap ordConnected_Iio hin hc A r (fun y _ => hsurv y))
    (fun x v w => SliceManifold.inner_flowBoxMetric ordConnected_Iio hin hc A r
      (fun y _ => hsurv y) x v w) hs hl hu

/-- On mutually surviving full slices, ordinary metric completeness and spatial
noncollapse transport without shrinking the noncollapse constant. -/
theorem full_flowBox_complete_noncollapse_of_mutual_survival
    {a r : ℝ}
    (har : ∀ z : SliceManifold F a 4,
      r ∈ (F.regularPartSpacetime ordConnected_Iio hin hc).survivalTimes (z : F.regularPart))
    (hra : ∀ z : SliceManifold F r 4,
      a ∈ (F.regularPartSpacetime ordConnected_Iio hin hc).survivalTimes (z : F.regularPart))
    (hcompl : CompleteWorldlineSlice F ordConnected_Iio hin r 4) {κ : ℝ}
    (hnc : let _ := SliceManifold.sigmaCompactSpace (F := F) (t := r) (n := 4) ordConnected_Iio hin
      SpatialScalarNoncollapse (SliceManifold.metric F r 4) κ) :
    let A : Opens (SliceManifold F a 4) := ⊤
    let _ := SliceManifold.sigmaCompactSpace_opens ordConnected_Iio hin A
    let G := SliceManifold.flowBoxMetric ordConnected_Iio hin hc A r
    RiemannianMetricComplete G ∧ SpatialScalarNoncollapse G κ := by
  intro A inst G
  let := SliceManifold.sigmaCompactSpace (F := F) (t := r) (n := 4) ordConnected_Iio hin
  obtain ⟨e,_,he⟩ := exists_full_slice_diffeomorph_of_mutual_survival hin hc har hra
  have he' : Diffeomorph.pullbackMetricCross (SliceManifold.metric F r 4) e = G := he
  rw [← he']
  exact ⟨riemannianMetricComplete_pullbackMetricCross hcompl e,
    SpatialScalarNoncollapse.pullbackMetricCross _ e rfl hnc⟩

end RicciFlow.VolumeDichotomy
