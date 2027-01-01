/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.OrdinaryFactorCurvatureData

/-! # The worldline product preserves the specified real coordinate at every time -/
noncomputable section
open Set TopologicalSpace Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Topology.Morse RicciFlow.Geometry
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] SpecificMetricThreeFactor.metricSpace SpecificMetricThreeFactor.charted
  SpecificMetricThreeFactor.smooth SpecificMetricThreeFactor.sigmaCompact

/-- The genuine full-slice worldline map preserves the native Gaussian
coordinate even when its target is earlier than its reference slice. -/
theorem InteriorGaussianSplit.nativeCoordinate_worldline_diffeomorph
    {h : ℝ} {F : MetricFlow.{u} (Iio h)} (L : InteriorGaussianSplit F)
    (hin : (Iio h).Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (hall : ∀ t : Iio h, ∀ y : F.Slice t, F.HasLocalDimension ⟨t,y⟩ 4)
    (hint : F.IsIntrinsic) (hcone : AmbientRegularCurvatureCone F)
    (a r : Iio h) (e : (⊤ : Opens (SliceManifold F a 4)) ≃ₘ⟮𝓡 4, 𝓡 4⟯
      SliceManifold F r 4)
    (hs : ∀ z : SliceManifold F a 4,
      (r : ℝ) ∈ (F.regularPartSpacetime ordConnected_Iio hin hc).survivalTimes
        (z : F.regularPart))
    (he : ∀ z, (e z : F.regularPart) =
      (F.regularPartSpacetime ordConnected_Iio hin hc).survivalPoint
        ((z : SliceManifold F a 4) : F.regularPart) r) (z : (⊤ : Opens (SliceManifold F a 4))) :
    L.nativeSliceCoordinate r (e z) = L.nativeSliceCoordinate a z.val := by
  let S := F.regularPartSpacetime ordConnected_Iio hin hc
  have hval {t : Iio h} (x : SliceManifold F t 4) :
      L.nativeSliceCoordinate t x = L.regularPointCoordinate (x : F.regularPart) :=
    congrArg (fun p : F.SpaceTime => L.lineCoordinate p.time p.point)
      (SliceManifold.mk_toSlice t.2 x)
  let x : F.regularPart := z.val
  have hw := L.lineCoordinate_survivalPoint_eq hall hint hcone hin hc x
    (S.time_mem_survivalTimes x) (hs z.val)
  change L.regularPointCoordinate (S.survivalPoint x r) =
    L.regularPointCoordinate (S.survivalPoint x (S.time x)) at hw
  rw [S.survivalPoint_time] at hw
  rw [hval,hval,he]
  exact hw

set_option maxHeartbeats 1600000 in
-- Moving from a fixed product to native slices compares the chart models at two different times.
/-- Read a complete rank-one ancient flow, including its
canonical Gaussian coordinate, uniform bounds on each
compact time slab and exact curvature jets at every ambient point, from the
ordinary specified product on the original native slices. -/
theorem InteriorGaussianSplit.coordinated_rank_one_ordinary_past_curvature_data
    {h : ℝ} {F : MetricFlow.{u} (Iio h)} (L : InteriorGaussianSplit F)
    (hin : (Iio h).Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (hall : ∀ t : Iio h, ∀ y : F.Slice t, F.HasLocalDimension ⟨t, y⟩ 4)
    (hint : F.IsIntrinsic) (hne : ∀ t : Iio h, Nonempty (F.Slice t))
    (hcone : AmbientRegularCurvatureCone F) {C : ℝ} (hC : 0 ≤ C)
    (htime : ForwardFlowBoxScalarControl F ordConnected_Iio hin hc 4 C)
    {τ : ℝ} (hτ : τ ≤ h) (s : Iio τ) {κ : ℝ}
    (hscalar : ∀ r < τ, ∃ K : ℝ, ∀ y : SliceManifold F r 4,
      metricScalarAt (SliceManifold.metric F r 4) y ≤ K)
    (rankTimes : Set ℝ) (hrank : ∀ r < τ, r ∈ rankTimes → ∀ x : SliceManifold F r 4,
      ambientRankUpToTwo (SliceManifold.metric F r 4) x = 1 ∧
        0 < metricScalarAt (SliceManifold.metric F r 4) x)
    (H : L.HasOrdinarySpecifiedPastFactor hin hc ⟨s,s.2.trans_le hτ⟩ τ κ) :
    let a : Iio h := ⟨s,s.2.trans_le hτ⟩
    let A : Opens (SliceManifold F a 4) := ⊤
    let G := SliceManifold.flowBoxMetric ordConnected_Iio hin hc A
    ∃ D : SpecificMetricThreeFactor (G a) (L.factor.Slice a),
      let q := fun r => (Diffeomorph.pullbackMetricCross (G r) D.product).sliceFst 0
      IsRicciFlowOn q (Iio τ) ∧
      (∀ r < τ, RiemannianMetricComplete (q r) ∧ SpatialScalarNoncollapse (q r) κ) ∧
      (∀ r < τ, r ∈ rankTimes → ∀ y, nativeMetricCurvatureRank (q r) y = 1 ∧
        metricAlgebraicCurvatureTensorAt (q r) y ∈ algebraicCurvatureOperatorNonnegativeCone) ∧
      (∀ a b : ℝ, a ≤ b → b < τ → ∃ K : ℝ, ∀ r ∈ Icc a b, ∀ y,
        metricScalarAt (q r) y ≤ K) ∧
      (∀ r : ℝ, ∀ hr : r < τ, ∃ Φ : (D.Carrier × ℝ) ≃ₘ⟮𝓘(ℝ, MorseModel 3).prod 𝓘(ℝ, ℝ), 𝓡 4⟯
        SliceManifold F r 4, Diffeomorph.pullbackMetricCross (SliceManifold.metric F r 4) Φ =
          (q r).prod (euclideanMetric (E := ℝ)) ∧
        ∀ (n : D.Carrier) (z : ℝ), L.nativeSliceCoordinate ⟨r,hr.trans_le hτ⟩ (Φ (n,z)) = z) ∧
      (∀ r < τ, ∀ y : SliceManifold F r 4, ∃ n : D.Carrier,
        metricScalarAt (SliceManifold.metric F r 4) y = metricScalarAt (q r) n ∧
        ∀ j, curvDerivNorm j (SliceManifold.metric F r 4) y = curvDerivNorm j (q r) n) := by
  intro a A G
  obtain ⟨D,hflow,hcomplete,hprod,hcoord,he⟩ := H
  let q := fun r => (Diffeomorph.pullbackMetricCross (G r) D.product).sliceFst 0
  have hmut {t r : ℝ} (ht : t < τ) (hr : r < τ) (x : SliceManifold F t 4) :=
    slice_survival_on_scalar_bounded_interval hin hc hint hne hall hcone hC htime
      (T := Iio τ) ordConnected_Iio (Iio_subset_Iio hτ) hscalar ht hr x
  have hn : Module.finrank ℝ (MorseModel 3) = 3 := by simp [MorseModel]
  refine ⟨D,hflow,hcomplete,?_,?_,?_,?_⟩
  · intro r hr ht n
    exact full_flowBox_product_factor_rank_one hin hc hcone (hmut s.2 hr) (hrank r hr ht)
      hn (q r) D.product (hprod r hr) n
  · intro l b hlb hb
    obtain ⟨K,_,hK⟩ := native_uniform_scalar_on_past_slab hin hc hall hint hne hcone hC
      htime hlb (hb.trans_le hτ) (fun r hr => hscalar r (hr.2.trans_lt hb))
    refine ⟨K,?_⟩
    intro r hr y
    have hrt := hr.2.trans_lt hb
    have hs := (factor_product_scalar_and_curvature_jets (G r) (q r) D.product
      (hprod r hrt) y 0).1
    have heq := (full_flowBox_curvature_at hin hc (hmut s.2 hrt) (D.product (y,0))).1
    rw [← hs,heq]
    exact hK r hr _
  · intro r hr
    obtain ⟨e,hworld,heq⟩ := he r hr
    refine ⟨D.product.trans e,?_,?_⟩
    · rw [← Diffeomorph.pullbackMetricCross_trans,heq]
      exact hprod r hr
    · intro n z
      exact (L.nativeCoordinate_worldline_diffeomorph hin hc hall hint hcone a ⟨r,hr.trans_le hτ⟩
        e (hmut s.2 hr) hworld (D.product (n,z))).trans (hcoord n z)
  · intro r hr y
    obtain ⟨e,_,heq⟩ := he r hr
    obtain ⟨x,rfl⟩ := e.surjective y
    obtain ⟨⟨n,z⟩,rfl⟩ := D.product.surjective x
    have hG : localPullMetric (SliceManifold.metric F r 4) e e.isLocalDiffeomorph = G r :=
      (Diffeomorph.pullbackMetricCross_eq_localPullMetric _ e).symm.trans heq
    obtain ⟨hS,hj⟩ := factor_product_scalar_and_curvature_jets (G r) (q r) D.product
      (hprod r hr) n z
    refine ⟨n,?_,?_⟩
    · rw [← hG] at hS
      exact (metricScalarAt_localPull _ e e.isLocalDiffeomorph (D.product (n,z))).symm.trans hS
    · intro j
      have hthis := hj j
      rw [← hG] at hthis
      exact (curvDerivNorm_localPullMetric _ e e.isLocalDiffeomorph j (D.product (n,z))).symm.trans
        hthis

end RicciFlow.VolumeDichotomy

