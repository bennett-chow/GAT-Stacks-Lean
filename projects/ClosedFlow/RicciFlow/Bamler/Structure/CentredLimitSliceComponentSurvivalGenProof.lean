/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceHalfRadiusBallChartProof
import RicciFlow.Bamler.Structure.CentredLimitCentreSmoothNbhdGenProof
import RicciFlow.Bamler.Structure.CentredLimitFiberFloorLimitGenProof

/-! # Child (a3-ii) in dimension `n`, uniform survival of the floored component, over (a3-iii)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7142
("hence a uniform `ρ`"); Bamler II `synthflow31-arxiv-2.tex`, `Thm_conv_parab_nbhd` = Theorem 9.58.
Target: `CentredLimitSliceComponentSurvivalStatementGen E n`
(`CentredLimitFiberTubeGenSplit.lean:154`), the port of the `n = 4`
`CentredLimitSliceComponentSurvivalStatement`, which is derived by
`centredLimitSliceComponentSurvival_of_component` (`CentredLimitSliceComponentSurvivalProof.lean`)
from P2 with `ρ = 1/8`. Here, with `n - 2` coordinates:

* `sliceHalfRadiusBallChartGen` (**proved**): the port of `sliceHalfRadiusBallChart`
  (`SliceHalfRadiusBallChartProof.lean`) to `N = SliceManifold F (-1/2) n`; the three children
  are copied with `4 ↦ n` (the dimension enters only through the type of `N`);
* `centredLimitHalfRadiusSmoothNbhdGen` (**proved**): 7a-5a in dimension `n`, the port of
  `centredLimitHalfRadiusSmoothNbhd_of_general` over the proved `centredLimitSmoothNbhdGen`
  (`r = 1/2`, `t₀ = -1/2`, `b = -1/4`; row time `sᵢ + 1/2 - 1/2 = sᵢ`);
* `centredLimitSliceComponentSurvivalGen_of_component`: (a3-ii) over (a3-iii)
  (`CentredLimitComponentForwardSurvivalStatementGen`, the port of P2), with the proved chart
  cover `centredLimitSliceComponentChartCoverGen` (J240);
* `centredLimitFiberTubeSurvivalGen_of_component`: (a3) over (a3-iii) alone, with the proved
  (a3-i) `centredLimitFiberFloorLimitGen` (J245).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace Topology
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The slice ball in dimension `n` (port of `SliceHalfRadiusBallChartProof.lean`) -/

/-- **Survival from a chart, slice of dimension `n`** (port of `sliceHalfRadiusChartSurvival`):
a chart of `F` through `x` with times `⊇ J = (-3/4, -1/4)` makes the point `x'` of `F|J` over `x`
survive in `F|J` to every `t(x') + T'`, `0 ≤ T' < 1/4`. -/
theorem sliceHalfRadiusChartSurvivalGen {n : ℕ} {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0}
    (hF : F.IsHConcentrated H) (hIo : I.OrdConnected) (hJ : Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ I)
    (hcompat : ∀ c d : (F.restrict hJ).RegularChart,
      c.toRegularPartChart.Compatible d.toRegularPartChart)
    (x : SliceManifold F (-1 / 2) n) (x' : (F.restrict hJ).regularPart)
    (hxx' : (F.restrictSpaceTimeEquiv hJ (x' : (F.restrict hJ).SpaceTime)).val =
      ((x : F.regularPart) : F.SpaceTime))
    (hc : ∃ (c' : F.RegularChart) (b : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
      Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ c'.times ∧
        c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = ((x : F.regularPart) : F.SpaceTime))
    (T' : ℝ) (hT0 : 0 ≤ T') (hT1 : T' < 1 / 4) :
    ((((x' : (F.restrict hJ).SpaceTime).time : ℝ)) + T') ∈
      ((F.restrict hJ).regularPartSpacetime ordConnected_Ioo halfRadiusWindow_nontrivial
        hcompat).survivalTimes x' := by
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

/-- **Full heights give a compact slice ball, slice of dimension `n`** (port of
`sliceFullHeightBallCompact`). -/
theorem sliceFullHeightBallCompactGen {n : ℕ} {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0}
    (hF : F.IsHConcentrated H) (hIo : I.OrdConnected) (hJ : Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ I)
    (hcompat : ∀ c d : (F.restrict hJ).RegularChart,
      c.toRegularPartChart.Compatible d.toRegularPartChart)
    (x : SliceManifold F (-1 / 2) n) (x' : (F.restrict hJ).regularPart)
    (hxx' : (F.restrictSpaceTimeEquiv hJ (x' : (F.restrict hJ).SpaceTime)).val =
      ((x : F.regularPart) : F.SpaceTime))
    (hfull : ∀ r' : ℝ, 0 < r' → r' < 1 / 2 →
      ((F.restrict hJ).regularPartSpacetime ordConnected_Ioo halfRadiusWindow_nontrivial
        hcompat).IsOpenUnscathed x' r' (r' ^ 2) (r' ^ 2)) :
    IsCompact (closure (riemannianBallOf (SliceManifold.metric F (-1 / 2) n) x (1 / 8))) := by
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

/-- **Full heights give charts over `J` near `x`, slice of dimension `n`** (port of
`sliceFullHeightBallChart`). -/
theorem sliceFullHeightBallChartGen {n : ℕ} {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0}
    (hF : F.IsHConcentrated H) (hIo : I.OrdConnected) (hJ : Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ I)
    (hcompat : ∀ c d : (F.restrict hJ).RegularChart,
      c.toRegularPartChart.Compatible d.toRegularPartChart)
    (x : SliceManifold F (-1 / 2) n) (x' : (F.restrict hJ).regularPart)
    (hxx' : (F.restrictSpaceTimeEquiv hJ (x' : (F.restrict hJ).SpaceTime)).val =
      ((x : F.regularPart) : F.SpaceTime))
    (hfull : ∀ r' : ℝ, 0 < r' → r' < 1 / 2 →
      ((F.restrict hJ).regularPartSpacetime ordConnected_Ioo halfRadiusWindow_nontrivial
        hcompat).IsOpenUnscathed x' r' (r' ^ 2) (r' ^ 2))
    (z' : SliceManifold F (-1 / 2) n)
    (hz' : riemannianEDistOf (SliceManifold.metric F (-1 / 2) n) x z' < ENNReal.ofReal (1 / 8)) :
    ∃ (c' : F.RegularChart) (b : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
      Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ c'.times ∧
        c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = ((z' : F.regularPart) : F.SpaceTime) := by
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

/-- **A surviving half-radius point has a uniform slice ball, slice of dimension `n`** (port of
`sliceHalfRadiusBallChart_of_children`, Bamler II Theorem 9.58 read in
`N = SliceManifold F (-1/2) n`): with the heights of 7a-5a at `x'` and a chart of `F` through `x`
with times `⊇ J`, the closed `1/8`-ball of `N` about `x` is compact and every point of `N` within
`1/8` of `x` lies at time `-1/2` on a regular chart of `F` with times `⊇ J`. -/
theorem sliceHalfRadiusBallChartGen {n : ℕ} {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0}
    (hF : F.IsHConcentrated H) (hIo : I.OrdConnected) (hJ : Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ I)
    (hcompat : ∀ c d : (F.restrict hJ).RegularChart,
      c.toRegularPartChart.Compatible d.toRegularPartChart)
    (x : SliceManifold F (-1 / 2) n) (x' : (F.restrict hJ).regularPart)
    (hxx' : (F.restrictSpaceTimeEquiv hJ (x' : (F.restrict hJ).SpaceTime)).val =
      ((x : F.regularPart) : F.SpaceTime))
    (hheight : ∀ r' : ℝ, 0 < r' → r' < 1 / 2 → ∃ T' : ℝ, 0 < T' ∧ T' ≤ r' ^ 2 ∧
      ((F.restrict hJ).regularPartSpacetime ordConnected_Ioo halfRadiusWindow_nontrivial
        hcompat).IsOpenUnscathed x' r' (r' ^ 2) T' ∧
      (T' < r' ^ 2 → ((((x' : (F.restrict hJ).SpaceTime).time : ℝ)) + T') ∉
        ((F.restrict hJ).regularPartSpacetime ordConnected_Ioo halfRadiusWindow_nontrivial
          hcompat).survivalTimes x'))
    (hc : ∃ (c' : F.RegularChart) (b : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
      Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ c'.times ∧
        c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = ((x : F.regularPart) : F.SpaceTime)) :
    IsCompact (closure (riemannianBallOf (SliceManifold.metric F (-1 / 2) n) x (1 / 8))) ∧
    ∀ z' : SliceManifold F (-1 / 2) n,
      riemannianEDistOf (SliceManifold.metric F (-1 / 2) n) x z' < ENNReal.ofReal (1 / 8) →
      ∃ (c' : F.RegularChart) (b : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
        Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ c'.times ∧
          c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = ((z' : F.regularPart) : F.SpaceTime) := by
  have hs := sliceHalfRadiusChartSurvivalGen F hF hIo hJ hcompat x x' hxx' hc
  have hfull : ∀ r' : ℝ, 0 < r' → r' < 1 / 2 →
      ((F.restrict hJ).regularPartSpacetime ordConnected_Ioo halfRadiusWindow_nontrivial
        hcompat).IsOpenUnscathed x' r' (r' ^ 2) (r' ^ 2) := by
    intro r' h0 h1
    obtain ⟨T', hT0, hTle, hU, hdeath⟩ := hheight r' h0 h1
    have hTeq : T' = r' ^ 2 := by
      by_contra hne
      have hlt : T' < r' ^ 2 := lt_of_le_of_ne hTle hne
      exact hdeath hlt (hs T' hT0.le (by nlinarith))
    rw [hTeq] at hU
    exact hU
  exact ⟨sliceFullHeightBallCompactGen F hF hIo hJ hcompat x x' hxx' hfull,
    sliceFullHeightBallChartGen F hF hIo hJ hcompat x x' hxx' hfull⟩

/-! ## 7a-5a in dimension `n` -/

/-- **7a-5a in dimension `n`: Theorem 9.58 at every radius `r' < 1/2`, in `R|J`** (port of
`centredLimitHalfRadiusSmoothNbhd_of_general`, over the proved `centredLimitSmoothNbhdGen` with
`r = 1/2`, `t₀ = -1/2`, `b = -1/4`). For row points `xⱼ` with `r_Rm(xⱼ, sᵢ) ≥ 1/2` converging
within `C` to `x` at time `-1/2`: `x` is a regular point `x'` of `R|J`, `J = (-3/4, -1/4)`, with
the heights of Theorem 9.58 and the death alternative. -/
theorem centredLimitHalfRadiusSmoothNbhdGen {n : ℕ} [NeZero (Module.finrank ℝ E)]
    (hdim : Module.finrank ℝ E = n) (hn : 2 ≤ n)
    (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ)))
    (hlim : IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (xs : ∀ j, (X (φ (σ j))).data.M)
    (hrad : ∀ j, ENNReal.ofReal (1 / 2) ≤
      curvatureRadius (X (φ (σ j))).data.S (xs j) (s (φ (σ j))))
    (x : R.flow.SpaceTime) (hx : CentredLimitPointsConverge C σ (fun _ => -1 / 2) xs x)
    (hJ : Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ R.times)
    (hcompat : ∀ c d : (R.flow.restrict hJ).RegularChart,
      c.toRegularPartChart.Compatible d.toRegularPartChart) :
    ∃ x' : (R.flow.restrict hJ).regularPart,
      (R.flow.restrictSpaceTimeEquiv hJ (x' : (R.flow.restrict hJ).SpaceTime)).val = x ∧
      ∀ r' : ℝ, 0 < r' → r' < 1 / 2 → ∃ T' : ℝ, 0 < T' ∧ T' ≤ r' ^ 2 ∧
        ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo halfRadiusWindow_nontrivial
          hcompat).IsOpenUnscathed x' r' (r' ^ 2) T' ∧
        (T' < r' ^ 2 → ((((x' : (R.flow.restrict hJ).SpaceTime).time : ℝ)) + T') ∉
          ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo halfRadiusWindow_nontrivial
            hcompat).survivalTimes x') := by
  have hrad' : ∀ j, ENNReal.ofReal (1 / 2) ≤ curvatureRadius (X (φ (σ j))).data.S (xs j)
      (s (φ (σ j)) + 1 / 2 + -1 / 2) := by
    intro j
    have e1 : s (φ (σ j)) + 1 / 2 + -1 / 2 = s (φ (σ j)) := by ring
    rw [e1]
    exact hrad j
  have key : ∀ a : ℝ, ∀ ha : a = -1 / 2 - (1 / 2) ^ 2,
      ∀ (hJ : Ioo a (-1 / 4) ⊆ R.times)
        (hcompat : ∀ c d : (R.flow.restrict hJ).RegularChart,
          c.toRegularPartChart.Compatible d.toRegularPartChart),
      ∃ x' : (R.flow.restrict hJ).regularPart,
        (R.flow.restrictSpaceTimeEquiv hJ (x' : (R.flow.restrict hJ).SpaceTime)).val = x ∧
        ∀ r' : ℝ, 0 < r' → r' < 1 / 2 → ∃ T' : ℝ, 0 < T' ∧ T' ≤ r' ^ 2 ∧
          ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
            (Ioo_nontrivial_of_lt (show a < -1 / 4 by rw [ha]; norm_num)) hcompat).IsOpenUnscathed
              x' r' (r' ^ 2) T' ∧
          (T' < r' ^ 2 → ((((x' : (R.flow.restrict hJ).SpaceTime).time : ℝ)) + T') ∉
            ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
              (Ioo_nontrivial_of_lt (show a < -1 / 4 by rw [ha]; norm_num)) hcompat).survivalTimes
                x') := by
    intro a ha hJ hcompat
    subst ha
    obtain ⟨x', hx', hT⟩ := centredLimitSmoothNbhdGen hdim hn (1 / 2) (-1 / 2) (-1 / 4)
      (by norm_num) (by norm_num) (by norm_num) A X y s p B δ D h Y hent φ R C hlim σ hσ xs hrad'
      x hx hJ hcompat
    refine ⟨x', hx', fun r' hr' hr'2 => ?_⟩
    obtain ⟨T', hT', hTr, -, hU, hd⟩ := hT r' hr' hr'2
    have hr2 : r' ^ 2 < 1 / 4 := by nlinarith
    exact ⟨T', hT', hTr, hU, fun hlt => hd hlt (by linarith)⟩
  exact key (-3 / 4) (by norm_num) hJ hcompat

/-! ## The assemblies -/

/-- **Child (a3-ii) in dimension `n` over (a3-iii)** (port of
`centredLimitSliceComponentSurvival_of_component`), with `ρ = 1/8`. For `x' ∈ Σ⁰∞`: the proved
chart cover `centredLimitSliceComponentChartCoverGen` places `x'` in the fiber component of a
chart through `x∞`; (a3-iii) gives a chart through `x'` over `(-3/4, -1/4)`; the floor hypothesis
gives row points of radius `≥ 1/2` converging to `x'`, so 7a-5a in dimension `n` gives the heights
in `R|J`; `sliceHalfRadiusBallChartGen` turns these into the compact `1/8`-ball and the charts
within `1/8`, whose window `(-3/4, -1/4)` contains `(-1/2 - 1/64, -1/2 + 1/64)`. -/
theorem centredLimitSliceComponentSurvivalGen_of_component {n : ℕ}
    (hP2 : CentredLimitComponentForwardSurvivalStatementGen.{u} E n) :
    CentredLimitSliceComponentSurvivalStatementGen.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
    κ' hκ' yfun hT s₀ hs₀ hfloor
  have hR : R.times = Iic 0 := hlim.2.1
  obtain ⟨hI, -, -⟩ := iic_zero_window_facts hR
  have hJ : Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ R.times := by
    rw [hR]
    intro r hr
    exact (show r ≤ 0 by linarith [hr.2])
  have hconc := (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated
  have hcompat := restrict_regularCharts_compatible R.flow hconc hJ
  have key : ∀ x' ∈ connectedComponentIn
      {z' : SliceManifold R.flow (-1 / 2) n |
        ∀ a, yfun a ((z' : R.flow.regularPart) : R.flow.SpaceTime) = 0} s₀,
      IsCompact (closure (riemannianBallOf (SliceManifold.metric R.flow (-1 / 2) n) x'
        (1 / 8))) ∧
      ∀ z' : SliceManifold R.flow (-1 / 2) n,
        riemannianEDistOf (SliceManifold.metric R.flow (-1 / 2) n) x' z' <
          ENNReal.ofReal (1 / 8) →
        ∃ (c' : R.flow.RegularChart) (b : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
          Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ c'.times ∧
            c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩) =
              ((z' : R.flow.regularPart) : R.flow.SpaceTime) := by
    intro x' hx'
    obtain ⟨c, hc, hint, hcd, q, hq, q', hq', hq'x⟩ :=
      centredLimitSliceComponentChartCoverGen hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ
        c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ' yfun hT s₀ hs₀ x' hx'
    obtain ⟨c', b, h₁, hw, he⟩ :=
      hP2 hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
        κ' hκ' yfun hT c hc hint hcd q hq q' hq'
    obtain ⟨κ'', hκ'', xs, hrad, hxs⟩ := hfloor x' hx'
    obtain ⟨x'', hx''eq, hfin⟩ := centredLimitHalfRadiusSmoothNbhdGen hdim hn A X y s p B δ D
      h Y hent φ R C hlim (κ ∘ κ' ∘ κ'') (hκ.comp (hκ'.comp hκ'')) xs hrad _ hxs hJ hcompat
    exact sliceHalfRadiusBallChartGen R.flow hconc hI hJ hcompat x' x'' hx''eq hfin
      ⟨c', b, h₁, hw, he.trans hq'x⟩
  have hwin : Ioo (-1 / 2 - (1 / 8 : ℝ) ^ 2) (-1 / 2 + (1 / 8) ^ 2) ⊆
      Ioo (-3 / 4 : ℝ) (-1 / 4) := by
    intro r hr
    constructor <;> nlinarith [hr.1, hr.2]
  refine ⟨1 / 8, by norm_num, by norm_num, fun x' hx' => (key x' hx').1, ?_⟩
  rintro z' ⟨x', hx', hd⟩
  obtain ⟨c', b, h₁, hw, he⟩ := (key x' hx').2 z' hd
  exact ⟨c', b, h₁, hwin.trans hw, he⟩

/-- **(a3) in dimension `n` over (a3-iii) alone**: (a3-i) is the proved
`centredLimitFiberFloorLimitGen` (J245, through `centredLimitFiberTubeSurvivalGen_of_floorLimit`)
and (a3-ii) is `centredLimitSliceComponentSurvivalGen_of_component`. -/
theorem centredLimitFiberTubeSurvivalGen_of_component {n : ℕ}
    (hcomp : CentredLimitComponentForwardSurvivalStatementGen.{u} E n) :
    CentredLimitFiberTubeSurvivalStatementGen.{u} E n :=
  centredLimitFiberTubeSurvivalGen_of_floorLimit centredLimitFiberFloorLimitGen
    (centredLimitSliceComponentSurvivalGen_of_component hcomp) hcomp

end RicciFlow.Bamler.Structure
