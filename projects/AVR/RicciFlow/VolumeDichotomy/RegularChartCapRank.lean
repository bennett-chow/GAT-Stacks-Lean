/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.LocalAmbientRank
import RicciFlow.VolumeDichotomy.SplitSmoothFactorGeometry

/-! # Rank propagation in the native regular spacetime and on its actual metric slices -/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {h : ℝ} {F : MetricFlow.{u} (Iio h)} {L : InteriorGaussianSplit F}
  {hreg : ∀ t : Iio h, ∀ x : F.Slice t, F.HasLocalDimension ⟨t, x⟩ 4}
  {hint : ∀ t : Iio h, F.IsIntrinsicAt t}

/-- The capped rank agrees across a regular chart and its canonical slice map. -/
theorem ambientRankUpToTwo_toSliceManifold (φ : F.RegularChart) {t : ℝ}
    (ht : t ∈ φ.openTimes) {n : ℕ} (hn : φ.dim = n) (x : φ.Carrier) :
    ambientRankUpToTwo (SliceManifold.metric F t n) (φ.toSliceManifold ht hn x) =
      ambientRankUpToTwo (φ.metric t) x := by
  let g := SliceManifold.metric F t n
  let e := φ.toSliceManifold ht hn
  have he := φ.isLocalDiffeomorph_toSliceManifold ht hn
  exact (congrArg₂ rankUpToTwo (metricScalarAt_localPull g e he x)
    (curvDerivNorm_localPullMetric g e he 0 x)).symm.trans
    (congrArg (fun k => ambientRankUpToTwo k x) (φ.localPullMetric_sliceMetric ht hn))

/-- The actual factor charts compare the chart's ambient curvature rank
in space and forward along each chart worldline. -/
theorem InteriorGaussianSplit.SmoothFactorGeometry.chart_rank_window
    (H : L.SmoothFactorGeometry hreg hint) (hc : AmbientRegularCurvatureCone F)
    (φ : F.RegularChart) (hdim : φ.dim = 4) {t : ℝ} (ht : t ∈ φ.openTimes) (x : φ.Carrier) :
    (∀ᶠ y in 𝓝 x, ambientRankUpToTwo (φ.metric t) y = ambientRankUpToTwo (φ.metric t) x) ∧
    ∃ a b : ℝ, t ∈ Ioo a b ∧ Ioo a b ⊆ φ.openTimes ∧
      MonotoneOn (fun r => ambientRankUpToTwo (φ.metric r) x) (Ioo a b) := by
  have hn := φ.openTimes_mem_nhdsWithin t ht
  rw [nhdsWithin_eq_nhds.mpr (isOpen_Iio.mem_nhds (φ.times_subset ht.1))] at hn
  obtain ⟨s,u,htu,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
  let a := (s+t)/2
  let b := (u+t)/2
  have htab : t ∈ Ioo a b := by dsimp [a,b]; constructor <;> linarith [htu.1,htu.2]
  have hin : Icc a b ⊆ φ.openTimes := fun r hr => hsub (by
    constructor <;> dsimp [a,b] at hr <;> linarith [hr.1,hr.2,htu.1,htu.2])
  have hwin := Ioo_subset_Icc_self.trans hin
  have hp := H.2 φ hdim a b (hin.trans φ.openTimes_subset) hwin t htab x
  have hcomp := hp.rank_comparisons (fun r hr y => hc φ r (hwin hr) y)
  exact ⟨hcomp.1,a,b,htab,hwin,hcomp.2⟩

/-- At every strictly interior time the capped rank is locally constant on
the full canonical slice. In particular it is constant on every connected component. -/
theorem InteriorGaussianSplit.SmoothFactorGeometry.slice_rank_locally_constant
    (H : L.SmoothFactorGeometry hreg hint) (hc : AmbientRegularCurvatureCone F) (t : ℝ) :
    IsLocallyConstant (ambientRankUpToTwo (SliceManifold.metric F t 4)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro z
  obtain ⟨φ,⟨ht,hd⟩,x,rfl⟩ := z.exists_eq_toSliceManifold
  have he := φ.isLocalDiffeomorph_toSliceManifold ht hd
  rw [← he.isLocalHomeomorph.map_nhds_eq,Filter.eventually_map]
  filter_upwards [(H.chart_rank_window hc φ hd ht x).1] with y hy
  rw [ambientRankUpToTwo_toSliceManifold,ambientRankUpToTwo_toSliceManifold]
  exact hy

end RicciFlow.VolumeDichotomy
