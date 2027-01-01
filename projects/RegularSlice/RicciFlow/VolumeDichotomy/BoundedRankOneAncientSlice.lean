/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.InitialFlowBoxEstimates
import RicciFlow.VolumeDichotomy.CanonicalForwardFactorNative
import RicciFlow.VolumeDichotomy.InitialParallelKernel
import RicciFlow.VolumeDichotomy.RankOneAmbientSliceScalarBound

/-! # A rank-one slice of the ancient limit has bounded scalar curvature -/
noncomputable section
open Set TopologicalSpace Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] SpecificMetricThreeFactor.metricSpace SpecificMetricThreeFactor.charted
  SpecificMetricThreeFactor.smooth SpecificMetricThreeFactor.sigmaCompact

/-- Bounded scalar curvature on the initial slice of any positive-length
rank-one window. Cohn–Vossen is used on the noncompact surface in the
universal cover. All worldlines and products come from the specified limit. -/
theorem InteriorGaussianSplit.scalar_bounded_at_start_of_rank_one_window
    {h : ℝ} {F : MetricFlow.{u} (Iio h)} (L : InteriorGaussianSplit F)
    (hin : (Iio h).Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (hall : ∀ t : Iio h, ∀ y : F.Slice t, F.HasLocalDimension ⟨t, y⟩ 4)
    (hint : F.IsIntrinsic) (hne : ∀ t : Iio h, Nonempty (F.Slice t))
    (hcone : AmbientRegularCurvatureCone F) (hjets : HasRegularCurvatureEstimates F)
    {a d : ℝ} (had : a < d) (hd : d < h)
    (hrank : ∀ r ∈ Icc a d, ∀ x : SliceManifold F r 4,
      ambientRankUpToTwo (SliceManifold.metric F r 4) x = 1 ∧
        0 < metricScalarAt (SliceManifold.metric F r 4) x)
    {κ : ℝ} (hκ : 0 < κ)
    (hnc : let _ := SliceManifold.sigmaCompactSpace (F := F) (t := a) (n := 4) ordConnected_Iio hin
      SpatialScalarNoncollapse (SliceManifold.metric F a 4) κ)
    (hCV : CohnVossenSurfaceStatement.{u}) :
    ∃ B : ℝ, ∀ x : SliceManifold F a 4, metricScalarAt (SliceManifold.metric F a 4) x ≤ B := by
  let A : Opens (SliceManifold F a 4) := ⊤
  let G := SliceManifold.flowBoxMetric ordConnected_Iio hin hc A
  let ta : Iio h := ⟨a,had.trans hd⟩
  obtain ⟨x₀⟩ := hne ta
  let y₀ := ((L.identify ta).symm x₀).ofLp.1
  obtain ⟨D,hprod,_,hflow⟩ := L.exists_canonical_full_forward_factor_native hin hc hall hint hne
    hcone a d had hd y₀
  let : ConnectedSpace D.Carrier := D.connected
  let := SliceManifold.sigmaCompactSpace_opens ordConnected_Iio hin A
  let q := fun r => (Diffeomorph.pullbackMetricCross (G r) D.product).sliceFst 0
  have hsurv := canonicalFullForwardBox_survival hin hc hall hint hne hcone had.le hd
  have hn : Module.finrank ℝ (MorseModel 3) = 3 := by simp [MorseModel]
  have hRC (r : ℝ) (hr : r ∈ Icc a d) (n : D.Carrier) :=
    full_flowBox_product_factor_rank_one hin hc hcone (fun z => hsurv z hr)
      (hrank r hr) hn (q r) D.product (hprod r hr) n
  have hk := nativeWorldline_curvature_kernel_parallel_at_initial hflow hn had Subset.rfl
    (fun r hr y => (hRC r hr y).2) (fun r hr y => (hRC r hr y).1)
  have ha := left_mem_Icc.mpr had.le
  have hqa : q a = D.metric := by
    dsimp only [q]
    rw [D.pullback]
    apply SmoothRiemannianMetric.ext_inner
    intro n v w
    rw [SmoothRiemannianMetric.sliceFst_inner]
    exact (SmoothRiemannianMetric.prod_inner D.metric (flatModelMetric ℝ) (n,0) (v,0) (w,0)).trans
      (by
        change D.metric.inner n v w + (flatModelMetric ℝ).inner 0 0 0 = D.metric.inner n v w
        rw [((flatModelMetric ℝ).inner 0).map_zero,zero_apply,add_zero])
  obtain ⟨hnc',C,hC⟩ := full_initial_flowBox_estimates hin hc hnc hjets
  obtain ⟨B,_,hB⟩ := rankOne_ambient_slice_scalar_bounded (G a) (q a) D.product
    (hqa.symm ▸ D.pullback) (by simp) (hqa.symm ▸ D.complete)
    (fun y => curvatureOperatorEndomorphismAt_inner_nonneg_of_mem_nonnegativeCone hn (q a) y
      _ (hRC a ha y).2) (fun y => (hRC a ha y).1) hk hκ hnc' C hC hCV
  refine ⟨B,?_⟩
  intro x
  let z : A := ⟨x,by trivial⟩
  have he := (full_flowBox_curvature_at hin hc (fun y => hsurv y ha) z).1
  rw [SliceManifold.flowBoxMap_self] at he
  exact he ▸ hB z

end RicciFlow.VolumeDichotomy
