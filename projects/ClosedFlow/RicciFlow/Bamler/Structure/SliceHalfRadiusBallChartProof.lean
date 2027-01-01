/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceHalfRadiusBallChartChildren
import RicciFlow.Bamler.MetricFlow.RegularParabolicTimeRestriction
import RicciFlow.Bamler.MetricFlow.SliceEDistComparison

/-! # Child 7a-3(i-c-2), a surviving half-radius point has a uniform slice ball

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7142;
Bamler II `synthflow31-arxiv-2.tex`, Definition 9.6 and Theorem 9.58.

The three frozen children of `SliceHalfRadiusBallChartStatement`
(`SliceHalfRadiusBallChartChildren.lean`) are proved here, and with them the statement itself
(`sliceHalfRadiusBallChart`).

Write `J = (-3/4, -1/4)`, `S` for the regular-part spacetime of `F` and `S_J` for that of `F|J`.
The canonical homeomorphism `e` of `restrictRegularPartHomeomorph` identifies the regular part of
`F|J` with the regular points of `F` at times in `J`; it keeps slice distances
(`sliceEDist_restrictRegularPart`), compact closures of slice balls
(`isCompact_closure_sliceBall_restrictRegularPart_iff`) and survival times cut to `J`
(`survivalTimes_restrictRegularPart`). On `N = SliceManifold F (-1/2) 4` the chain distance of `S`
is the distance of the slice metric (`SliceManifold.sliceEDist_eq_riemannianEDistOf`).

* `sliceHalfRadiusChartSurvival`: the chart of `F` through `x` with times `⊇ J` is in the atlas
  of `S`, so `x` survives in `S` to every time of `J`; cut to `J`, this is survival in `S_J`.
* `sliceFullHeightBallCompact`: the full height at `r' = 1/4` gives the compact closure of the
  slice ball `B(x', 1/8)` of `S_J`, hence of `S`; its points have finite distance from `x`, so lie
  in `N`, and the inclusion of `N` into the slice is an embedding.
* `sliceFullHeightBallChart`: for `d_N(x, z') < 1/8`, the point `z''` of `F|J` over `z'` has
  `d(x', z'') < 1/8`, so `B(z'', 1/8) ⊆ B(x', 1/4)`; the full heights make `P(z''; 1/8, -10, 10)`
  unscathed in `S_J`, and `exists_regularChart_of_isUnscathed_restrict_Ioo` gives the chart.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace Topology
open RicciFlow.Geometry
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace RicciFlow.Bamler.Structure

/-! ## Generic steps -/

/-- The window `J = (-3/4, -1/4)` is relatively open in any `I`. -/
theorem halfBallWindow_isOpen {I : Set ℝ} :
    IsOpen (Subtype.val ⁻¹' Ioo (-3 / 4 : ℝ) (-1 / 4) : Set I) :=
  isOpen_Ioo.preimage continuous_subtype_val

/-- Every time of the window `J = (-3/4, -1/4)` is a left accumulation time of `J`. -/
theorem halfBallWindow_leftAccumulation :
    ∀ t : Ioo (-3 / 4 : ℝ) (-1 / 4),
      MetricFlow.IsLeftAccumulationTime (Ioo (-3 / 4 : ℝ) (-1 / 4)) t := by
  intro t
  have h1 : (-3 / 4 : ℝ) < t := t.2.1
  refine MetricFlow.isLeftAccumulationTime_of_ordConnected ordConnected_Ioo t
    ⟨⟨((-3 / 4 : ℝ) + t) / 2, ⟨by linarith, by linarith [t.2.2]⟩⟩, ?_⟩
  exact show ((-3 / 4 : ℝ) + t) / 2 < (t : ℝ) by linarith

/-- **Compact closures of slice balls, in the slice or in the space-time**: the closure in the
slice `𝓜_t`, `t = 𝔱(x)`, of the slice ball `B(x, r)` is compact exactly when its closure in `𝓜`
is (the slice is closed). -/
theorem isCompact_closure_slicePreimage_iff {I : Set ℝ} {𝓜 : Type*} [TopologicalSpace 𝓜]
    (𝓢 : RicciFlowSpacetime I 𝓜) (x : 𝓜) (r : ℝ) :
    IsCompact (closure (((↑) : 𝓢.slice (𝓢.time x) → 𝓜) ⁻¹' 𝓢.sliceBall x r)) ↔
      IsCompact (closure (𝓢.sliceBall x r)) := by
  have hce := (𝓢.isClosed_slice (𝓢.time x)).isClosedEmbedding_subtypeVal
  rw [hce.isInducing.isCompact_iff, ← hce.closure_image_eq, image_preimage_eq_of_subset]
  rw [Subtype.range_coe]
  exact 𝓢.sliceBall_subset_slice x r

/-- **A compact slice ball closure gives a compact ball closure in the slice manifold**: if the
slice ball `B(x₀, a)` of the regular-part spacetime has compact closure in its slice, then the
`g_t`-ball of radius `a` about `x₀` in `SliceManifold F t n` has compact closure. The closure of
the slice ball has finite distance from `x₀`, so lies in the slice manifold
(`exists_val_eq_of_sliceEDist_lt_top`), the inclusion is an embedding, and the `g_t`-ball is the
slice ball (`sliceEDist_eq_riemannianEDistOf`). -/
theorem sliceManifold_isCompact_closure_riemannianBallOf {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    {t : ℝ} {n : ℕ} (x₀ : SliceManifold F t n) {a : ℝ}
    (hK : IsCompact (closure (((↑) : (F.regularPartSpacetime hI hIn hc).slice
      ((F.regularPartSpacetime hI hIn hc).time (x₀ : F.regularPart)) → F.regularPart) ⁻¹'
        (F.regularPartSpacetime hI hIn hc).sliceBall (x₀ : F.regularPart) a))) :
    IsCompact (closure (riemannianBallOf (SliceManifold.metric F t n) x₀ a)) := by
  set S := F.regularPartSpacetime hI hIn hc with hS
  have hxt : S.time (x₀ : F.regularPart) = t := x₀.time_val
  let ι : SliceManifold F t n → S.slice (S.time (x₀ : F.regularPart)) :=
    fun z => ⟨(z : F.regularPart), z.time_val.trans hxt.symm⟩
  have hιc : Continuous ι := SliceManifold.continuous_val.subtype_mk _
  have hιi : IsInducing ι :=
    (IsEmbedding.of_comp hιc continuous_subtype_val SliceManifold.isEmbedding_val).isInducing
  have hr : closure (((↑) : S.slice (S.time (x₀ : F.regularPart)) → F.regularPart) ⁻¹'
      S.sliceBall (x₀ : F.regularPart) a) ⊆ range ι := by
    intro y hy
    have hd := (RicciFlowSpacetime.closure_sliceBall_subset (𝓢 := S)
      (show a < a + 1 by linarith) hy).2
    have hd' : S.sliceEDist t (x₀ : F.regularPart) (y : F.regularPart) < ⊤ :=
      (congrArg (fun s => S.sliceEDist s (x₀ : F.regularPart) (y : F.regularPart))
        hxt).symm.trans_lt (hd.trans ENNReal.ofReal_lt_top)
    obtain ⟨w, hw⟩ := SliceManifold.exists_val_eq_of_sliceEDist_lt_top hI hIn hc x₀ hd'
    exact ⟨w, Subtype.ext hw⟩
  have hK' := hιi.isCompact_preimage' hK hr
  refine hK'.of_isClosed_subset isClosed_closure
    (closure_minimal ?_ (isClosed_closure.preimage hιc))
  intro z hz
  apply subset_closure
  change (z : F.regularPart) ∈ S.sliceBall (x₀ : F.regularPart) a
  refine ⟨z.time_val.trans hxt.symm, ?_⟩
  rw [hxt, SliceManifold.sliceEDist_eq_riemannianEDistOf hI hIn hc]
  exact hz

/-! ## The three children -/

/-- **Child 7a-3(i-c-2b), proved**: a chart of `F` through `x` with times `⊇ J` makes `x'`
survive in `F|J` to every `t(x') + T'`, `0 ≤ T' < 1/4`. The chart is in the atlas of the regular
part `S` of `F` (`survivesTo_chart_of_mem_times`), and survival in `F|J` is survival in `S` cut
to `J` (`survivalTimes_restrictRegularPart`). -/
theorem sliceHalfRadiusChartSurvival : SliceHalfRadiusChartSurvivalStatement.{u} := by
  intro I F H hF hIo hJ hcompat x x' hxx' hc T' hT0 hT1
  obtain ⟨c', b, h₁, hcJ, hb⟩ := hc
  have hIn : I.Nontrivial := halfRadiusWindow_nontrivial.mono hJ
  have hcF : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart :=
    MetricFlow.RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
      (MetricFlow.transitionsTimeIndependent_of_isHConcentrated
        RicciFlow.Analysis.Heat.localInitialRegularity hF)
  have hopen := halfBallWindow_isOpen (I := I)
  have hleft := halfBallWindow_leftAccumulation
  have htime : (((x' : (F.restrict hJ).SpaceTime).time : ℝ)) = -1 / 2 := by
    have h1 := congrArg (fun v : F.SpaceTime => (v.time : ℝ)) hxx'
    exact h1.trans x.time_val
  have he : (restrictRegularPartHomeomorph hJ ordConnected_Ioo hopen hleft x').val =
      (x : F.regularPart) :=
    Subtype.ext ((restrictRegularPartHomeomorph_apply hJ ordConnected_Ioo hopen hleft x').trans
      hxx')
  have hst : ((F.restrict hJ).regularPartSpacetime ordConnected_Ioo halfRadiusWindow_nontrivial
      hcompat).survivalTimes x' =
      (F.regularPartSpacetime hIo hIn hcF).survivalTimes
        (restrictRegularPartHomeomorph hJ ordConnected_Ioo hopen hleft x').val ∩
        Ioo (-3 / 4 : ℝ) (-1 / 4) :=
    survivalTimes_restrictRegularPart hJ ordConnected_Ioo hopen hleft hIo hIn
      halfRadiusWindow_nontrivial hcF hcompat x'
  rw [hst, he, htime]
  have hsJ : (-1 / 2 + T' : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 4) := ⟨by linarith, by linarith⟩
  refine ⟨?_, hsJ⟩
  have hopenT : ∀ s ∈ Ioo (-3 / 4 : ℝ) (-1 / 4), s ∈ c'.openTimes := fun s hs =>
    ⟨hcJ hs, mem_nhdsWithin_of_mem_nhds
      (Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) hcJ)⟩
  have hm : (-1 / 2 : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 4) := ⟨by norm_num, by norm_num⟩
  have hφ : c'.toRegularPartChart ∈ (F.regularPartSpacetime hIo hIn hcF).atlas := ⟨c', rfl⟩
  have h := RicciFlowSpacetime.survivesTo_chart_of_mem_times
    (𝓢 := F.regularPartSpacetime hIo hIn hcF) (φ := c'.toRegularPartChart) hφ b
    (hopenT _ hm) (hopenT _ hsJ)
  have hx : c'.toRegularPartChart (b, ⟨-1 / 2, hopenT _ hm⟩) = (x : F.regularPart) :=
    Subtype.ext hb
  rw [hx] at h
  exact h.mem_survivalTimes

/-- **Child 7a-3(i-c-2a-i), proved**: full heights give the compact closure of the `1/8`-ball of
`N = SliceManifold F (-1/2) 4` about `x`. At `r' = 1/4` the slice ball `B(x', 1/8)` of `F|J`
has compact closure; so does the slice ball `B(x, 1/8)` of `F`
(`isCompact_closure_sliceBall_restrictRegularPart_iff`), and then the `g_t`-ball of `N`
(`sliceManifold_isCompact_closure_riemannianBallOf`). -/
theorem sliceFullHeightBallCompact : SliceFullHeightBallCompactStatement.{u} := by
  intro I F H hF hIo hJ hcompat x x' hxx' hfull
  have hIn : I.Nontrivial := halfRadiusWindow_nontrivial.mono hJ
  have hcF : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart :=
    MetricFlow.RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
      (MetricFlow.transitionsTimeIndependent_of_isHConcentrated
        RicciFlow.Analysis.Heat.localInitialRegularity hF)
  have hopen := halfBallWindow_isOpen (I := I)
  have hleft := halfBallWindow_leftAccumulation
  have he : (restrictRegularPartHomeomorph hJ ordConnected_Ioo hopen hleft x').val =
      (x : F.regularPart) :=
    Subtype.ext ((restrictRegularPartHomeomorph_apply hJ ordConnected_Ioo hopen hleft x').trans
      hxx')
  have hK := (hfull (1 / 4) (by norm_num) (by norm_num)).1 (1 / 8) (by norm_num)
  have hK' := (isCompact_closure_sliceBall_restrictRegularPart_iff hJ ordConnected_Ioo hopen
    hleft hIo hIn halfRadiusWindow_nontrivial hcF hcompat x' (1 / 8)).mp hK
  rw [he] at hK'
  exact sliceManifold_isCompact_closure_riemannianBallOf hIo hIn hcF x hK'

/-- **Child 7a-3(i-c-2a-ii), proved**: full heights give, for every `z'` of `N` within `1/8` of
`x`, a chart of `F` at time `-1/2` with times `⊇ J`. The point `z''` of `F|J` over `z'` has
`d(x', z'') = d_N(x, z') < 1/8`, so `B(z'', 1/8) ⊆ B(x', 1/4)`: its closure lies in the compact
closure of `B(x', 1/4)` (`r' = 3/8`), and its points survive to every `s ∈ J` (the full height at
`r' = √((|s + 1/2| + 1/4)/2) ∈ (1/4, 1/2)`). So `P(z''; 1/8, -10, 10)` is unscathed in `F|J`, and
`exists_regularChart_of_isUnscathed_restrict_Ioo` gives the chart. -/
theorem sliceFullHeightBallChart : SliceFullHeightBallChartStatement.{u} := by
  intro I F H hF hIo hJ hcompat x x' hxx' hfull z' hz'
  have hIn : I.Nontrivial := halfRadiusWindow_nontrivial.mono hJ
  have hcF : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart :=
    MetricFlow.RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
      (MetricFlow.transitionsTimeIndependent_of_isHConcentrated
        RicciFlow.Analysis.Heat.localInitialRegularity hF)
  have hopen := halfBallWindow_isOpen (I := I)
  have hleft := halfBallWindow_leftAccumulation
  set e := restrictRegularPartHomeomorph hJ ordConnected_Ioo hopen hleft with he_def
  set SJ := (F.restrict hJ).regularPartSpacetime ordConnected_Ioo halfRadiusWindow_nontrivial
    hcompat with hSJ
  set S := F.regularPartSpacetime hIo hIn hcF with hS
  have htime : SJ.time x' = -1 / 2 := by
    have h1 := congrArg (fun v : F.SpaceTime => (v.time : ℝ)) hxx'
    exact h1.trans x.time_val
  have he : (e x').val = (x : F.regularPart) :=
    Subtype.ext ((restrictRegularPartHomeomorph_apply hJ ordConnected_Ioo hopen hleft x').trans
      hxx')
  have hzJ : (((z' : F.regularPart) : F.SpaceTime).time : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 4) := by
    rw [z'.time_val]
    constructor <;> norm_num
  set z'' := e.symm ⟨(z' : F.regularPart), hzJ⟩ with hz''
  have hez : (e z'').val = (z' : F.regularPart) := congrArg Subtype.val (e.apply_symm_apply _)
  have hzt : SJ.time z'' = SJ.time x' :=
    (congrArg S.time hez).trans (z'.time_val.trans htime.symm)
  -- the distance from `x'` to `z''`
  have hd : SJ.sliceEDist (SJ.time x') x' z'' < ENNReal.ofReal (1 / 8) := by
    have h1 : SJ.sliceEDist (SJ.time x') x' z'' =
        S.sliceEDist (SJ.time x') (e x').val (e z'').val :=
      sliceEDist_restrictRegularPart hJ ordConnected_Ioo hopen hleft hIo hIn
        halfRadiusWindow_nontrivial hcF hcompat x' z'' hzt
    rw [h1, he, hez, htime, SliceManifold.sliceEDist_eq_riemannianEDistOf hIo hIn hcF]
    exact hz'
  have hball : SJ.sliceBall z'' (1 / 8) ⊆ SJ.sliceBall x' (1 / 4) := by
    intro y hy
    refine ⟨hy.1.trans hzt, ?_⟩
    have hy2 : SJ.sliceEDist (SJ.time x') z'' y < ENNReal.ofReal (1 / 8) := by
      rw [← hzt]
      exact hy.2
    calc SJ.sliceEDist (SJ.time x') x' y
        ≤ SJ.sliceEDist (SJ.time x') x' z'' + SJ.sliceEDist (SJ.time x') z'' y :=
          SJ.sliceEDist_triangle _ _ _ _
      _ < ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) := ENNReal.add_lt_add hd hy2
      _ = ENNReal.ofReal (1 / 4) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
  have hU : SJ.IsUnscathed z'' (1 / 8) 10 10 := by
    refine ⟨?_, ?_⟩
    · rw [isCompact_closure_slicePreimage_iff]
      have hK := (hfull (3 / 8) (by norm_num) (by norm_num)).1 (1 / 4) (by norm_num)
      rw [isCompact_closure_slicePreimage_iff] at hK
      exact hK.of_isClosed_subset isClosed_closure (closure_mono hball)
    · intro q hq s hs
      have hsJ : s ∈ Ioo (-3 / 4 : ℝ) (-1 / 4) := hs.2
      set d : ℝ := |s + 1 / 2| with hd_def
      have hd1 : d < 1 / 4 := by
        rw [hd_def, abs_lt]
        constructor <;> linarith [hsJ.1, hsJ.2]
      have hd0 : 0 ≤ d := abs_nonneg _
      set ρ : ℝ := (d + 1 / 4) / 2 with hρ
      have hρ0 : 0 ≤ ρ := by positivity
      have hsq : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ0
      have hr4 : 1 / 4 < Real.sqrt ρ := by
        rw [Real.lt_sqrt (by norm_num)]
        linarith
      have hr2 : Real.sqrt ρ < 1 / 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        linarith
      have hH := hfull (Real.sqrt ρ) (by linarith) hr2
      refine hH.2 q (SJ.sliceBall_mono x' hr4.le (hball hq)) ⟨?_, hsJ⟩
      rw [hsq, htime]
      have hs1 : -(s + 1 / 2) ≤ d := neg_le_abs _
      have hs2 : s + 1 / 2 ≤ d := le_abs_self _
      constructor <;> linarith
  obtain ⟨c, q, ht, hwin, heq⟩ := exists_regularChart_of_isUnscathed_restrict_Ioo F
    (a := -3 / 4) (b := -1 / 4) (by norm_num) (by norm_num) hJ hcompat z'' (by norm_num) hU
  have hzt' : (((z'' : (F.restrict hJ).SpaceTime).time : ℝ)) = -1 / 2 := hzt.trans htime
  have hq : (-1 / 2 : ℝ) ∈ c.times := by
    rw [← hzt']
    exact ht
  refine ⟨c, q, hq, hwin, ?_⟩
  refine Eq.trans ?_ (heq.trans ?_)
  · exact congrArg (fun s' => c.toSpaceTime (q, s')) (Subtype.ext hzt'.symm)
  · exact congrArg Subtype.val hez

/-! ## The statement -/

/-- **Child 7a-3(i-c-2), proved** (`SliceHalfRadiusBallChartStatement`): a surviving
half-radius point has a uniform slice ball, from its three proved children. -/
theorem sliceHalfRadiusBallChart : SliceHalfRadiusBallChartStatement.{u} :=
  sliceHalfRadiusBallChart_of_children sliceHalfRadiusChartSurvival sliceFullHeightBallCompact
    sliceFullHeightBallChart

end RicciFlow.Bamler.Structure
