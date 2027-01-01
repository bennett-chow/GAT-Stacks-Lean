/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.WholePastNativeGeometry
import RicciFlow.VolumeDichotomy.CanonicalForwardFactor
import RicciFlow.VolumeDichotomy.StaticCoordinateSpecifiedPastFactor

/-! # One complete ordinary ancient factor of the specified metric flow -/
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

/-- One fixed smooth three-manifold carries the complete noncollapsed ordinary
Ricci flow on the whole past. The product is in the native metric, and the actual
worldline maps identify its ambient carrier with the whole of every native slice. -/
def InteriorGaussianSplit.HasOrdinarySpecifiedPastFactor
    (L : InteriorGaussianSplit F) (hin : (Iio h).Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (s : Iio h) (τ κ : ℝ) : Prop :=
  let A : Opens (SliceManifold F s 4) := ⊤
  let g := SliceManifold.flowBoxMetric ordConnected_Iio hin hc A
  let S := F.regularPartSpacetime ordConnected_Iio hin hc
  ∃ D : SpecificMetricThreeFactor (g s) (L.factor.Slice s),
    let q := fun r => (Diffeomorph.pullbackMetricCross (g r) D.product).sliceFst 0
    IsRicciFlowOn q (Iio τ) ∧
    (∀ r < τ, RiemannianMetricComplete (q r) ∧ SpatialScalarNoncollapse (q r) κ) ∧
    (∀ r < τ, Diffeomorph.pullbackMetricCross (g r) D.product =
      (q r).prod (euclideanMetric (E := ℝ))) ∧
    (∀ (n : D.Carrier) (z : ℝ), L.nativeSliceCoordinate s (D.product (n,z)).val = z) ∧
    ∀ r < τ, ∃ e : A ≃ₘ⟮𝓡 4, 𝓡 4⟯ SliceManifold F r 4,
      (∀ z, (e z : F.regularPart) = S.survivalPoint ((z : SliceManifold F s 4) : F.regularPart) r) ∧
      Diffeomorph.pullbackMetricCross (SliceManifold.metric F r 4) e = g r

/-- On an ancient interval, bounded scalar curvature on each slice and a
uniform native time estimate give one fixed ordinary three-factor. The
specified Gaussian coordinate fixes its product throughout the interval. -/
theorem InteriorGaussianSplit.ordinary_specified_past_factor_of_slice_bounds
    (L : InteriorGaussianSplit F) (hin : (Iio h).Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (hall : ∀ t : Iio h, ∀ y : F.Slice t, F.HasLocalDimension ⟨t, y⟩ 4)
    (hint : F.IsIntrinsic) (hne : ∀ t : Iio h, Nonempty (F.Slice t))
    (hcone : AmbientRegularCurvatureCone F) {C : ℝ} (hC : 0 ≤ C)
    (htime : ForwardFlowBoxScalarControl F ordConnected_Iio hin hc 4 C)
    {τ : ℝ} (hτ : τ ≤ h) (s : Iio τ)
    (hscalar : ∀ r < τ, ∃ K : ℝ, ∀ y : SliceManifold F r 4,
      metricScalarAt (SliceManifold.metric F r 4) y ≤ K)
    {κ : ℝ} (hnc : ∀ r < τ,
      let _ := SliceManifold.sigmaCompactSpace (F := F) (t := r) (n := 4) ordConnected_Iio hin
      SpatialScalarNoncollapse (SliceManifold.metric F r 4) κ) :
    L.HasOrdinarySpecifiedPastFactor hin hc ⟨s,s.2.trans_le hτ⟩ τ (κ/2) := by
  let a : Iio h := ⟨s,s.2.trans_le hτ⟩
  let A : Opens (SliceManifold F a 4) := ⊤
  let g := SliceManifold.flowBoxMetric ordConnected_Iio hin hc A
  let := SliceManifold.sigmaCompactSpace_opens ordConnected_Iio hin A
  have hmut {t r : ℝ} (ht : t < τ) (hr : r < τ) (x : SliceManifold F t 4) :=
    slice_survival_on_scalar_bounded_interval hin hc hint hne hall hcone hC htime
      (T := Iio τ) ordConnected_Iio (Iio_subset_Iio hτ) hscalar ht hr x
  obtain ⟨x₀⟩ := hne a
  let y₀ := ((L.identify a).symm x₀).ofLp.1
  let R := canonicalForwardBoxInitialRealization L hin hc hall hint a y₀
  let : ConnectedSpace R.model.M := R.connectedSpace (hint a)
  let b : A → ℝ := fun z => L.nativeSliceCoordinate a z.val
  have hb (r : ℝ) (hr : r < τ) :=
    L.stationary_native_coordinate_geometry hin hc hall hint hne hcone a ⟨r,hr.trans_le hτ⟩
      (hmut s.2 hr)
  let B : C^∞⟮𝓡 4, A; ℝ⟯ := ⟨b,(hb s s.2).1⟩
  have hg := SliceManifold.isRicciFlowOn_flowBoxMetric ordConnected_Iio hin hc A
    (J := Iio τ) (fun x _ r hr => hmut s.2 hr x)
  have hRic (r : ℝ) (hr : r < τ) (x : A) (w : TangentSpace (𝓡 4) x) :
      0 ≤ ricciTensor (g r) x w w := by
    rw [show g r = SliceManifold.flowBoxMetric ordConnected_Iio hin hc A r from rfl,
      SliceManifold.ricciTensor_flowBoxMetric ordConnected_Iio hin hc A r
        (fun y _ => hmut s.2 hr y)]
    exact nativeSlice_ricci_nonneg_of_ambient_cone hin hcone r _ _
  have htrans (r : ℝ) (hr : r < τ) :=
    full_flowBox_complete_noncollapse_of_mutual_survival hin hc (hmut s.2 hr) (hmut hr s.2)
      (nativeSlice_complete_connected hin hall hint hne ⟨r,hr.trans_le hτ⟩).1 (hnc r hr)
  have hunit (r : ℝ) (hr : r < τ) (x : A) :
      (g r).inner x (gradientFun (g r) B x) (gradientFun (g r) B x) = 1 := by
    have he : normGradSqFun (g r) b x = 1 := (hb r hr).2.2 x
    exact he
  obtain ⟨D,hprod,hcoord,hq,hcomplete,hnon⟩ :=
    exists_fixed_specified_past_factor_of_static_coordinate R (by simp) s.2 (L.identify a) y₀
      g rfl hg hRic B (fun _ => rfl) (fun r hr => (hb r hr).2.1)
      hunit
  refine ⟨D,hq,fun r hr => ⟨hcomplete (fun t ht => (htrans t ht).1) r hr,
    hnon κ (fun t ht => (htrans t ht).2) r hr⟩,hprod,hcoord,?_⟩
  intro r hr
  exact exists_full_slice_diffeomorph_of_mutual_survival hin hc (hmut s.2 hr) (hmut hr s.2)

end RicciFlow.VolumeDichotomy
