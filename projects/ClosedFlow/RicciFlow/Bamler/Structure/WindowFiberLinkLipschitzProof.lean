/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowFiberCompactChildren
import DifferentialGeometry.Geometry.Metric.Completeness

/-! # Child (β2b), proved: a link map is locally `1`-Lipschitz on the fiber

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7138
(the flow is static, `Ric = 0`, on `(-∞, -1/2)`); Bamler II, Theorem 9.24 (worldlines). The
frozen (β2b) `WindowFiberLinkLipschitzStatement` (`CentredLimitWindowFiberCompactChildren.lean`)
is proved by `windowFiberLinkLipschitz`.

*Proof.* Let `c'` be the link chart of the fiber point `x`, `x = c'(β₀, -5/8)`. Both ends of
`[-5/8, -1/2]` are relatively open chart times of every link chart (regular points), so
`[-5/8, -1/2]` lies in the interior of its times and links are unique (time independent
transitions of an `H`-concentrated flow). `c'` has dimension `4`, so `Rm = 0` below `-1/2` and
`c'.metric (-1/2) = c'.metric (-5/8)`. For fiber points `a = c'(βa, -5/8)` near `x`, the link
of `a` is `c(F a, -1/2) = c'(βa, -1/2)`, so near `x`
`d_c(F a, F b) = d_{-1/2}(c'βa, c'βb) = d_{c'(-1/2)}(βa, βb) = d_{c'(-5/8)}(βa, βb)
= d_{g}(a, b) ≤ d_S(a, b)` (local isometries of `c`, `c'` and of the slice map, and restriction
to the open window component).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace RicciFlow.Bamler.Structure

attribute [local instance] neZero_finrank_euclidean_four

section Helpers

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- A closed interval of chart times whose endpoints are relatively open chart times lies in the
relative interior of the chart interval. -/
private theorem wfl_Icc_subset_openTimes (χ : F.RegularChart) {a b : ℝ}
    (hsub : Icc a b ⊆ χ.times) (ha : a ∈ χ.openTimes) (hb : b ∈ χ.openTimes) :
    Icc a b ⊆ χ.openTimes := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h1 | h1
  · exact h1 ▸ ha
  rcases eq_or_lt_of_le ht.2 with h2 | h2
  · exact h2 ▸ hb
  exact ⟨hsub ht, mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (Icc_mem_nhds h1 h2) hsub)⟩

/-- The chart of a window link has `[-5/8, -1/2]` among its relatively open chart times. -/
private theorem wfl_link_openTimes {c : F.RegularChart} {hq : (-1 / 2 : ℝ) ∈ c.times}
    (hint : (-1 / 2 : ℝ) ∈ interior c.times) {q' : c.Carrier} {x : SliceManifold F (-5 / 8) 4}
    {c' : F.RegularChart} {b : c'.Carrier} (h₁ : (-1 / 2 : ℝ) ∈ c'.times)
    (h₂ : (-5 / 8 : ℝ) ∈ c'.times) (hI : uIcc (-5 / 8 : ℝ) (-1 / 2) ⊆ c'.times)
    (h12 : c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩))
    (h58 : c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩) = ((x : F.regularPart) : F.SpaceTime)) :
    Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ c'.openTimes := by
  have hreg12 : F.IsRegularPoint (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) :=
    c.isRegularPoint (q', ⟨-1 / 2, hq⟩)
      (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hint))
  have ho12 : (-1 / 2 : ℝ) ∈ c'.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c' (b, ⟨-1 / 2, h₁⟩) (h12 ▸ hreg12)
  have ho58 : (-5 / 8 : ℝ) ∈ c'.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c' (b, ⟨-5 / 8, h₂⟩)
      (h58 ▸ (x : F.regularPart).2)
  have hIcc : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ c'.times := by
    rw [← uIcc_of_le (by norm_num)]
    exact hI
  exact wfl_Icc_subset_openTimes c' hIcc ho58 ho12

/-- **Uniqueness of links**: a chart worldline over `[-5/8, -1/2]` through the point `x` at
`-5/8` reaches the linked point at `-1/2`. -/
private theorem wfl_link_eq (hTI : F.TransitionsTimeIndependent) {c : F.RegularChart}
    {hq : (-1 / 2 : ℝ) ∈ c.times} (hint : (-1 / 2 : ℝ) ∈ interior c.times) {q' : c.Carrier}
    {x : SliceManifold F (-5 / 8) 4} (hl : WindowFiberLink c hq q' x) (φ : F.RegularChart)
    (hφ : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ φ.openTimes) (β : φ.Carrier)
    (hβ : φ.toSpaceTime (β, ⟨-5 / 8, (hφ ⟨le_rfl, by norm_num⟩).1⟩) =
      ((x : F.regularPart) : F.SpaceTime)) :
    φ.toSpaceTime (β, ⟨-1 / 2, (hφ ⟨by norm_num, le_rfl⟩).1⟩) =
      c.toSpaceTime (q', ⟨-1 / 2, hq⟩) := by
  obtain ⟨c', b, h₁, h₂, hI, h12, h58⟩ := hl
  have hO := wfl_link_openTimes hint h₁ h₂ hI h12 h58
  rw [← h12]
  exact RegularChart.toSpaceTime_eq_of_transitionsTimeIndependent hTI φ c' hφ hO
    ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (hβ.trans h58.symm)

/-- Chart times in the interior of `[-5/8, -1/2]` are interior chart times, and so are its ends
when the flow's times are neighbourhoods of them. -/
private theorem wfl_Icc_subset_interior (χ : F.RegularChart)
    (h : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ χ.openTimes) (h58 : I ∈ 𝓝 (-5 / 8 : ℝ))
    (h12 : I ∈ 𝓝 (-1 / 2 : ℝ)) : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ interior χ.times := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h1 | h1
  · rw [← h1]
    have h' := (h ⟨le_rfl, by norm_num⟩).2
    rw [nhdsWithin_eq_nhds.2 h58] at h'
    exact mem_interior_iff_mem_nhds.2 h'
  rcases eq_or_lt_of_le ht.2 with h2 | h2
  · rw [h2]
    have h' := (h ⟨by norm_num, le_rfl⟩).2
    rw [nhdsWithin_eq_nhds.2 h12] at h'
    exact mem_interior_iff_mem_nhds.2 h'
  exact mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (Ioo_mem_nhds h1 h2)
    fun s hs => (h ⟨hs.1.le, hs.2.le⟩).1)

/-- **The flow is static on the window**: a `4`-dimensional chart whose interior times contain
`[-5/8, -1/2]` has `g(-1/2) = g(-5/8)` when `Rm = 0` below `-1/2`. -/
private theorem wfl_metric_eq
    (hRm : ∀ (c : F.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 → c.dim = 4 →
      ∀ q, metricRm04At (c.metric s) q = 0)
    (χ : F.RegularChart) (hd : χ.dim = 4) (h : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ interior χ.times) :
    χ.metric (-1 / 2) = χ.metric (-5 / 8) := by
  have h12 : (-1 / 2 : ℝ) ∈ interior χ.times := h ⟨by norm_num, le_rfl⟩
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.1 isOpen_interior (-5 / 8 : ℝ) (h ⟨le_rfl, by norm_num⟩)
  have hsub : Ioo (-5 / 8 - ε) (-1 / 2 : ℝ) ⊆ χ.times := by
    intro s hs
    rcases le_or_gt s (-5 / 8) with hs' | hs'
    · apply interior_subset
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1]
    · exact interior_subset (h ⟨hs'.le, hs.2.le⟩)
  have hRm' : ∀ s ∈ Ioo (-5 / 8 - ε) (-1 / 2 : ℝ), ∀ x, metricRm04At (χ.metric s) x = 0 :=
    fun s hs => hRm χ s (hsub hs) hs.2 hd
  have h58 : (-5 / 8 : ℝ) ∈ Ioo (-5 / 8 - ε) (-1 / 2 : ℝ) := ⟨by linarith, by norm_num⟩
  refine SmoothRiemannianMetric.ext_inner fun x v w => ?_
  have hc : ContinuousAt (fun r => (χ.metric r).inner x v w) (-1 / 2) :=
    (χ.isRicciFlowOn.hasDerivAt h12 x v w).continuousAt
  have hlim : Tendsto (fun r => (χ.metric r).inner x v w) (𝓝[<] (-1 / 2))
      (𝓝 ((χ.metric (-5 / 8)).inner x v w)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by linarith : -5 / 8 - ε < (-1 / 2 : ℝ))] with r hr
    rw [metric_eq_of_isRicciFlowOn_rm04_eq_zero χ.isRicciFlowOn hsub hRm' hr h58]
  exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hlim

end Helpers

/-- **Child (β2b), proved.** -/
theorem windowFiberLinkLipschitz : WindowFiberLinkLipschitzStatement.{u} := by
  intro R H hH hRm c₀ q₀ hc₀d hc₀t c hq _ hint yS Fm hF x hx
  have hTI := hH.transitionsTimeIndependent
  obtain ⟨c', β₀, h₁, h₂, hI, h12, h58⟩ := hF x hx
  have hO := wfl_link_openTimes hint h₁ h₂ hI h12 h58
  have ho58 : (-5 / 8 : ℝ) ∈ c'.openTimes := hO ⟨le_rfl, by norm_num⟩
  have hd : c'.dim = 4 := SliceManifold.dim_eq_of_toSpaceTime_eq _ c' h₂ h58
  have hR12 : R.times ∈ 𝓝 (-1 / 2 : ℝ) :=
    Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hint) c.times_subset
  have hR58 : R.times ∈ 𝓝 (-5 / 8 : ℝ) := by
    obtain ⟨c₁, -, -, hJ, -⟩ := windowSliceComponent_subset R.flow _ x.2
    exact Filter.mem_of_superset (Ioo_mem_nhds (by norm_num) (by norm_num))
      (hJ.trans c₁.times_subset)
  have hmet := wfl_metric_eq hRm c' hd (wfl_Icc_subset_interior c' hO hR58 hR12)
  obtain ⟨U58, hU58, hU58e⟩ := c'.exists_mem_nhds_riemannianEDistOf_sliceMetric_eq ho58 hd β₀
  obtain ⟨U12, hU12, hU12e⟩ := c'.localIsometry ⟨-1 / 2, h₁⟩ β₀
  obtain ⟨Uc, hUc, hUce⟩ := c.localIsometry ⟨-1 / 2, hq⟩ (Fm x)
  have hcont : Continuous fun β : c'.Carrier => c'.toSpaceTime (β, ⟨-1 / 2, h₁⟩) :=
    c'.isOpenEmbedding_toSpaceTime.continuous.comp (Continuous.prodMk_left _)
  set V : Set c'.Carrier := (fun β : c'.Carrier => c'.toSpaceTime (β, ⟨-1 / 2, h₁⟩)) ⁻¹'
    (c.toSpaceTime '' (interior Uc ×ˢ univ))
  have hVn : V ∈ 𝓝 β₀ := by
    refine (hcont.isOpen_preimage _ (c.isOpenEmbedding_toSpaceTime.isOpenMap _
      (isOpen_interior.prod isOpen_univ))).mem_nhds ?_
    exact ⟨(Fm x, ⟨-1 / 2, hq⟩), ⟨mem_interior_iff_mem_nhds.2 hUc, mem_univ _⟩, h12.symm⟩
  have hW : U58 ∩ U12 ∩ V ∈ 𝓝 β₀ := inter_mem (inter_mem hU58 hU12) hVn
  have hx0 : (x : SliceManifold R.flow (-5 / 8) 4) = c'.toSliceManifold ho58 hd β₀ :=
    SliceManifold.ext (Subtype.ext h58.symm)
  -- the link of a fiber point near `x`, read through `c'`
  have key : ∀ (z : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t))
      (βz : c'.Carrier), βz ∈ V → c'.toSliceManifold ho58 hd βz = z → windowVec yS z = 0 →
      Fm z ∈ Uc ∧ c.slice ⟨-1 / 2, hq⟩ (Fm z) = c'.slice ⟨-1 / 2, h₁⟩ βz := by
    intro z βz hβzV hβz hz
    have hβ' : c'.toSpaceTime (βz, ⟨-5 / 8, (hO ⟨le_rfl, by norm_num⟩).1⟩) =
        (((z : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart) : R.flow.SpaceTime) :=
      congrArg (fun w : SliceManifold R.flow (-5 / 8) 4 =>
        ((w : R.flow.regularPart) : R.flow.SpaceTime)) hβz
    have heq := wfl_link_eq hTI hint (hF z hz) c' hO βz hβ'
    have hmem : c'.toSpaceTime (βz, ⟨-1 / 2, h₁⟩) ∈ c.toSpaceTime '' (interior Uc ×ˢ univ) :=
      hβzV
    obtain ⟨p, hp1, hp⟩ := hmem
    have hpe : p = (Fm z, ⟨-1 / 2, hq⟩) := c.injective_toSpaceTime (hp.trans heq)
    rw [hpe] at hp1
    exact ⟨interior_subset hp1.1, RegularChart.slice_eq_of_toSpaceTime_eq c c' hq h₁ heq.symm⟩
  refine ⟨Subtype.val ⁻¹' (c'.toSliceManifold ho58 hd '' (U58 ∩ U12 ∩ V)), ?_, ?_⟩
  · apply continuous_subtype_val.continuousAt.preimage_mem_nhds
    rw [hx0]
    exact (c'.isOpenEmbedding_toSliceManifold ho58 hd).isOpenMap.image_mem_nhds hW
  rintro a ⟨βa, hβaW, hβa⟩ b ⟨βb, hβbW, hβb⟩ ha hb
  obtain ⟨hFa, hsa⟩ := key a βa hβaW.2 hβa ha
  obtain ⟨hFb, hsb⟩ := key b βb hβbW.2 hβb hb
  calc riemannianEDistOf (c.metric (-1 / 2)) (Fm a) (Fm b)
      = edist (c.slice ⟨-1 / 2, hq⟩ (Fm a)) (c.slice ⟨-1 / 2, hq⟩ (Fm b)) :=
        (hUce _ hFa _ hFb).symm
    _ = edist (c'.slice ⟨-1 / 2, h₁⟩ βa) (c'.slice ⟨-1 / 2, h₁⟩ βb) := by rw [hsa, hsb]
    _ = riemannianEDistOf (c'.metric (-1 / 2)) βa βb := hU12e _ hβaW.1.2 _ hβbW.1.2
    _ = riemannianEDistOf (c'.metric (-5 / 8)) βa βb := by rw [hmet]
    _ = riemannianEDistOf (SliceManifold.metric R.flow (-5 / 8) 4)
          (c'.toSliceManifold ho58 hd βa) (c'.toSliceManifold ho58 hd βb) :=
        (hU58e _ hβaW.1.1 _ hβbW.1.1).symm
    _ = riemannianEDistOf (SliceManifold.metric R.flow (-5 / 8) 4)
          (a : SliceManifold R.flow (-5 / 8) 4) (b : SliceManifold R.flow (-5 / 8) 4) := by
        rw [hβa, hβb]
    _ ≤ riemannianEDistOf (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) a b :=
        riemannianEDistOf_le_restrictOpen (SliceManifold.metric R.flow (-5 / 8) 4)
          (windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) a b

end RicciFlow.Bamler.Structure
