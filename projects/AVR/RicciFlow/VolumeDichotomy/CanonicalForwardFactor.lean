/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CanonicalForwardBoxGeometry
import RicciFlow.VolumeDichotomy.TopOpenSliceRealization
import RicciFlow.VolumeDichotomy.AnchoredClosedSlabFactor
import RicciFlow.VolumeDichotomy.WorldlineGaussianCoordinate

/-! # The actual specified complete factor in the full native forward flow box -/
noncomputable section
open Bundle Set Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- The full native initial carrier realizes its actual metric slice, with
metric literally the native flow-box metric at the reference time. -/
def canonicalForwardBoxInitialRealization
    {h : ℝ} {F : MetricFlow.{u} (Iio h)} (L : InteriorGaussianSplit F)
    (hin : (Iio h).Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (hall : ∀ t : Iio h, ∀ x : F.Slice t, F.HasLocalDimension ⟨t, x⟩ 4)
    (hint : F.IsIntrinsic) (a : Iio h) (y₀ : L.factor.Slice a) :
    RiemannianSliceRealization (I := 𝓡 4) (F.Slice a) := by
  let z := L.identify a (WithLp.toLp 2 (y₀, 0))
  let R := goodSliceRealization F ordConnected_Iio hin a.2 4 z (hall a) (hint a)
  let T := R.topOpenRealization
  let g := SliceManifold.flowBoxMetric ordConnected_Iio hin hc
    (⊤ : TopologicalSpace.Opens (SliceManifold F a 4))
  exact {
    model := { T.model with metric := g a }
    identify := T.identify
    edist_eq := fun x y => by
      change edist (T.identify x) (T.identify y) = riemannianEDistOf (g a) x y
      have hgself := SliceManifold.flowBoxMetric_self ordConnected_Iio hin hc
        (⊤ : TopologicalSpace.Opens (SliceManifold F a 4))
      have he := congrArg (fun m : SmoothRiemannianMetric (𝓡 4)
          (⊤ : TopologicalSpace.Opens (SliceManifold F a 4)) =>
        riemannianEDistOf m (show (⊤ : TopologicalSpace.Opens (SliceManifold F a 4)) from x)
          (show (⊤ : TopologicalSpace.Opens (SliceManifold F a 4)) from y)) hgself
      exact (T.edist_eq x y).trans he.symm }

/-- The actual full forward native flow box has a fixed specified complete
three-factor at its initial time, an actual closed-slab three-dimensional Ricci
flow on that same carrier, and the explicit global product into the native
initial carrier. No later slice surjectivity, factor, or coordinate law is a premise. -/
theorem InteriorGaussianSplit.exists_canonical_full_forward_factor
    {h : ℝ} {F : MetricFlow.{u} (Iio h)} (L : InteriorGaussianSplit F)
    (hin : (Iio h).Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (hall : ∀ t : Iio h, ∀ x : F.Slice t, F.HasLocalDimension ⟨t, x⟩ 4)
    (hint : F.IsIntrinsic) (hne : ∀ t : Iio h, Nonempty (F.Slice t))
    (hcone : AmbientRegularCurvatureCone F) (a d : ℝ) (had : a < d) (hd : d < h)
    (y₀ : L.factor.Slice ⟨a, lt_trans had hd⟩) :
    let g := SliceManifold.flowBoxMetric ordConnected_Iio hin hc
      (⊤ : TopologicalSpace.Opens (SliceManifold F a 4))
    ∃ D : SpecificMetricThreeFactor (g a) (L.factor.Slice ⟨a, lt_trans had hd⟩),
      let _ : MetricSpace D.Carrier := D.metricSpace
      let _ := D.charted
      let _ := D.smooth
      let _ := D.sigmaCompact
      let q := fun r => (Diffeomorph.pullbackMetricCross (g r) D.product).sliceFst 0
      (∀ r ∈ Icc a d, Diffeomorph.pullbackMetricCross (g r) D.product =
        (q r).prod (euclideanMetric (E := ℝ))) ∧
      IsSolutionOn (nativeWorldlineClosedSolution q a d had.le) := by
  intro g
  let ta : Iio h := ⟨a, lt_trans had hd⟩
  let R := canonicalForwardBoxInitialRealization L hin hc hall hint ta y₀
  let _ : ConnectedSpace R.model.M := R.connectedSpace (hint ta)
  have hsurv := canonicalFullForwardBox_survival hin hc hall hint hne hcone had.le hd
  let b := L.fullForwardBoxCoordinate hin hc a d hd hsurv
  have hgeom (r : ℝ) (hr : r ∈ Icc a d) :=
    L.fullForwardBoxCoordinate_geometry hin hc hall hint hne hcone a d hd hsurv hr
  have ha : a ∈ Icc a d := left_mem_Icc.mpr had.le
  have hcanonical (x : R.model.M) : b a x = ((L.identify ta).symm (R.identify x)).ofLp.2 := by
    let x₀ : (⊤ : TopologicalSpace.Opens (SliceManifold F a 4)) := x
    have he := L.fullForwardBoxCoordinate_self hin hc a d had.le hd hsurv x₀
    exact he.trans (by rfl)
  have hanchor (r : ℝ) (hr : r ∈ Icc a d) (x : R.model.M) : b r x = b a x := by
    let x₀ : (⊤ : TopologicalSpace.Opens (SliceManifold F a 4)) := x
    let S := F.regularPartSpacetime ordConnected_Iio hin hc
    have hpoint (s : ℝ) (hs : s ∈ Icc a d) :
        b s x₀ = L.regularPointCoordinate (S.survivalPoint (x₀.val : F.regularPart) s) := by
      change L.fullForwardBoxCoordinate hin hc a d hd hsurv s x₀ = _
      rw [InteriorGaussianSplit.fullForwardBoxCoordinate, dite_eq_left hs]
      exact congrArg (fun p : F.SpaceTime => L.lineCoordinate p.time p.point)
        (SliceManifold.mk_flowBoxSlice ordConnected_Iio hin hc ⊤ s
          (lt_of_le_of_lt hs.2 hd) (fun y _ => hsurv y hs) x₀)
    have he := L.lineCoordinate_survivalPoint_eq hall hint hcone hin hc
      (x₀.val : F.regularPart) (hsurv x₀.val ha) (hsurv x₀.val hr)
    exact (hpoint r hr).trans (he.trans (hpoint a ha).symm)
  have hunitRaw (r : ℝ) (hr : r ∈ Icc a d)
      (x : (⊤ : TopologicalSpace.Opens (SliceManifold F a 4))) :
      (g r).inner x (gradientFun (g r) (b r) x) (gradientFun (g r) (b r) x) = 1 := by
    have he : normGradSqFun (g r) (b r) x = 1 := (hgeom r hr).2.2 x
    change (g r).inner x (gradientFun (g r) (b r) x) (gradientFun (g r) (b r) x) = 1 at he
    exact he
  obtain ⟨D, hprod, _, hsol⟩ := anchoredClosedSlab_exists_fixed_specified_factor R (by simp)
    a d had (L.identify ta) y₀ g rfl
    (canonicalFullForwardBox_isRicciFlowOn hin hc hsurv)
    (fun r hr x w => canonicalFullForwardBox_ricci_nonneg hin hc hcone hsurv hr x w)
    b hcanonical (hgeom a ha).1 (fun r hr => (hgeom r hr).2.1)
    hunitRaw
    hanchor
  exact ⟨D, hprod, hsol⟩
end RicciFlow.VolumeDichotomy
