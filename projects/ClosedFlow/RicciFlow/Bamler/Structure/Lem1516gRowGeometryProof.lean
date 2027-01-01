/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Lem1516gProof
import RicciFlow.Bamler.Structure.NashFloorRow
import RicciFlow.Bamler.MetricFlow.RegularChartRelativeOpenUnscathed
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRegularClauses
import RicciFlow.Bamler.Spacetime.RegularPartDistance

/-! # The row-side hypotheses of Theorem 9.24 for Lemma 15.16(g)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm` (g), l.4830–4844,
feeding Bamler II, Theorem 9.24 (`SYNConvParabNbhd`).

* `isRicciFlowOn_modelChanged_of_isOpen`: on an open time set, a Ricci flow read in the model
  `ℝ^{dim E}` is a Ricci flow (locally a closed slab).
* `NashSupportRow'.rowWindowGeometry_of_eq`: for a restriction-branch row and an open window
  `J'` of its times strictly below the pole time, the model-changed identity chart on `J'` gives,
  at every row point with curvature radius `> R` and relative window inside `J'`, regularity,
  open unscathedness of `P°(z; R, -Tm, Tp)` and `|Rm| ≤ R⁻²` on it, at the unchanged radius.
* `lem1516gRowGeometry`: `Lem1516gRowGeometryStatement E`, with `C = r⁻²`; the volume comes
  from the uniform Nash floor and the row chart `NashSupportRow'.exists_rowRegularChart` at a
  small scale.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic RicciFlow.Geometry.ModelChange
open DifferentialGeometry.Geometry.Curvature RicciFlow.Geometry
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume RicciFlow.Analysis.Heat.Evolving
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Model change of a Ricci flow on an open time set.** Each time of an open set lies inside
a nondegenerate closed slab of the set, where `isRicciFlowOn_modelChanged` applies; the local
coefficient extensions and the one-sided derivatives are local in time. -/
theorem isRicciFlowOn_modelChanged_of_isOpen {M : Type u} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {J : Set ℝ} (hJ : IsOpen J)
    (hg : RicciFlow.Geometry.Flow.IsRicciFlowOn g J) :
    RicciFlow.Geometry.Flow.IsRicciFlowOn (fun t => modelChangedMetric (g t)) J := by
  have hslab : ∀ t ∈ J, ∃ a b : ℝ, a < t ∧ t < b ∧
      RicciFlow.Geometry.Flow.IsRicciFlowOn (fun t => modelChangedMetric (g t)) (Icc a b) := by
    intro t ht
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJ t ht
    have hsub : Icc (t - ε / 2) (t + ε / 2) ⊆ J := fun s hs => hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2])
    exact ⟨t - ε / 2, t + ε / 2, by linarith, by linarith,
      isRicciFlowOn_modelChanged (by linarith) (hg.mono hsub)⟩
  refine ⟨fun p hp => ?_, fun t ht x v w => ?_⟩
  · obtain ⟨a, b, hat, htb, hf⟩ := hslab p.1 hp.1
    obtain ⟨U, hU, l, hl, heq⟩ := hf.metric_local_extension p ⟨⟨hat.le, htb.le⟩, trivial⟩
    refine ⟨U ∩ (Ioo a b ×ˢ univ),
      inter_mem hU (prod_mem_nhds (Ioo_mem_nhds hat htb) univ_mem), l,
      hl.mono inter_subset_left, fun z hz _ => heq z hz.1 ⟨Ioo_subset_Icc_self hz.2.1, trivial⟩⟩
  · obtain ⟨a, b, hat, htb, hf⟩ := hslab t ht
    exact (hf.equation t ⟨hat.le, htb.le⟩ x v w).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hat htb))

/-- An order-connected set of reals without least element, cut below one of its points, is
open. -/
theorem isOpen_inter_Iio_of_leftOpen {T : Set ℝ} (hc : T.OrdConnected)
    (hl : ∀ t ∈ T, ∃ s ∈ T, s < t) {d : ℝ} (hd : d ∈ T) : IsOpen (T ∩ Iio d) := by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  obtain ⟨s, hs, hst⟩ := hl t ht.1
  refine Filter.mem_of_superset (Ioo_mem_nhds hst ht.2) fun y hy => ⟨?_, hy.2⟩
  exact hc.out hs hd ⟨hy.1.le, hy.2.le⟩

variable [NeZero (Module.finrank ℝ E)]

namespace NashSupportRow'

variable {τ₀ Y₀ : ℝ} {I : Set ℝ} {P : MetricFlowPair.{u} I}

/-- **The row geometry on an open window below the pole time**, for any pair `P'` equal to the
restricted support pair and any point `z` of `P'` with row point `q`. Let `J'` be an open,
order-connected, left-accumulating set of times of `P'` below the pole time, containing `t(z)`
and the relative window `(t(z) - Tm, t(z) + Tp) ∩ times`. If `r_Rm(q, t(z)) > R` with
`Tm, Tp ≤ R²`, then `z` is regular, `P°(z; R, -Tm, Tp)` is open unscathed and `|Rm| ≤ R⁻²` on
it. The chart is the model-changed identity chart on `J'`; the slice distance of the regular
part dominates the Riemannian distance of the row, so `P°` lies over `B_{g_t}(q, R)`. -/
theorem rowWindowGeometry_of_eq (ρ : NashSupportRow'.{u} E τ₀ Y₀ P)
    {P' : MetricFlowPair.{u} I} (hP' : P' = ρ.supportPair) (hI : P'.times.OrdConnected)
    (hIn : P'.times.Nontrivial)
    (hc : ∀ a b : P'.flow.RegularChart, a.toRegularPartChart.Compatible b.toRegularPartChart)
    (z : P'.flow.SpaceTime) (q : ρ.M)
    (hq : ∀ z' : ρ.supportPair.flow.SpaceTime, HEq z z' → q = z'.point.val)
    {J' : Set ℝ} (hJ'o : IsOpen J') (hJ'c : OrdConnected J')
    (hJ'l : ∀ s ∈ J', ∃ s' ∈ J', s' < s) (hJ'P : J' ⊆ P'.times) (hJ'T : J' ⊆ Iio ρ.top)
    (hzJ : (z.time : ℝ) ∈ J') {R Tm Tp : ℝ} (hR : 0 < R) (hm : Tm ≤ R ^ 2) (hp : Tp ≤ R ^ 2)
    (hwin : Ioo ((z.time : ℝ) - Tm) (z.time + Tp) ∩ P'.times ⊆ J')
    (hcurv : ENNReal.ofReal R < curvatureRadius ρ.toNashSupportRow.solution q z.time) :
    ∃ h : z ∈ P'.flow.regularPart,
      (P'.flow.regularPartSpacetime hI hIn hc).IsOpenUnscathed ⟨z, h⟩ R Tm Tp ∧
      (P'.flow.regularPartSpacetime hI hIn hc).RmBoundedOn
        ((P'.flow.regularPartSpacetime hI hIn hc).openParabolicNbhd ⟨z, h⟩ R Tm Tp)
          (R ^ 2)⁻¹ := by
  subst hP'
  have hqz : q = z.point.val := hq z HEq.rfl
  subst hqz
  rcases z with ⟨t, a⟩
  have hJ'P' : J' ⊆ I ∩ ρ.D := hJ'P
  have hJ's : J' ⊆ ρ.D := hJ'P'.trans inter_subset_right
  have hflowE := ρ.isRicciFlowOn.mono hJ's
  have hKE := ρ.isKernel.mono hJ's
  have hflowR : RicciFlow.Geometry.Flow.IsRicciFlowOn (fun s => modelChangedMetric (ρ.metric s))
      J' := isRicciFlowOn_modelChanged_of_isOpen hJ'o hflowE
  have hKR : IsEvolvingHeatKernelOn (fun s => modelChangedMetric (ρ.metric s)) J'
      (ρ.kernel : KernelFunction (ModelChanged E ρ.M)) :=
    isEvolvingHeatKernelOn_modelChanged hKE hflowE.metric_local_extension
  have hT : IsGreatest ρ.D ρ.top := ρ.isGreatest
  let O := metricFlowOfRicciFlowOn ρ.ordConnected ρ.isRicciFlowOn ρ.isKernel
  let ν := O.conjugateHeatKernelOfGreatest hT ρ.pole
  have hfull : ∀ s : J', (ν.probability ⟨s, hJ's s.2⟩ :
      Measure (O.Slice ⟨s, hJ's s.2⟩)).support = univ := by
    intro s
    have hsT : (⟨s, hJ's s.2⟩ : ρ.D) < ⟨ρ.top, hT.1⟩ :=
      show (s : ℝ) < ρ.top from hJ'T s.2
    rw [MetricFlow.ConjugateHeatFlow.support_eq_sliceSupport _ _ _ ⟨ρ.top, hT.1⟩ hsT]
    unfold O metricFlowOfRicciFlowOn
    exact sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ _ _ _ _ hsT
  let iso : FlowIsometry (metricFlowOfRicciFlowOn hJ'c hflowR hKR)
      (ρ.supportPair.flow.restrict hJ'P') :=
    (modelChangeFlowIsometry hJ'c hflowE hKE hflowR hKR).trans
      (ofConjugateHeatFlowSupportFlowIsometry ν hJ's hfull).symm
  have hopen : IsOpen (Subtype.val ⁻¹' J' : Set (I ∩ ρ.D : Set ℝ)) :=
    hJ'o.preimage continuous_subtype_val
  have hleft : ∀ s : J', IsLeftAccumulationTime J' s := by
    intro s
    apply MetricFlow.isLeftAccumulationTime_of_ordConnected hJ'c s
    obtain ⟨s', hs', hss⟩ := hJ'l s s.2
    exact ⟨⟨s', hs'⟩, hss⟩
  let ψ : ρ.supportPair.flow.RegularChart :=
    ((regularChartOfRicciFlowOn hJ'c hJ'l hflowR hKR).mapFlowIsometry iso
      ).liftTimeRestrictionOfLeftAccumulation hopen hleft
  have ho : ∀ s ∈ J', s ∈ ψ.openTimes := fun s hs =>
    ⟨hs, mem_nhdsWithin_of_mem_nhds (hJ'o.mem_nhds hs)⟩
  have ht : (t : ℝ) ∈ ψ.openTimes := ho _ hzJ
  have hreg : (⟨t, a⟩ : ρ.supportPair.flow.SpaceTime) ∈ ρ.supportPair.flow.regularPart :=
    ψ.isRegularPoint ((a.val : ModelChanged E ρ.M), ⟨_, ht.1⟩) ht.2
  have hcenter : ψ.toRegularPartChart ((a.val : ModelChanged E ρ.M), ⟨t, ht⟩) =
      ⟨⟨t, a⟩, hreg⟩ := Subtype.ext rfl
  have hwin' : Ioo ((t : ℝ) - Tm) (t + Tp) ∩ ρ.supportPair.times ⊆ ψ.openTimes :=
    fun s hs => ho s (hwin hs)
  let S := ρ.supportPair.flow.regularPartSpacetime hI hIn hc
  refine ⟨hreg, ?_, ?_⟩
  · rw [← hcenter]
    let : CompactSpace ψ.Carrier := (inferInstance : CompactSpace ρ.M)
    exact ψ.isOpenUnscathed_toRegularPartChart_of_relative_window hI hIn hc _ ht hR
      (isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _)) hwin'
  · apply ψ.rmBoundedOn_of_curvDerivNorm_le hI hIn hc
    intro zz hz
    obtain ⟨y, hy, s, _, hsurv⟩ := S.mem_parabolicNbhd.mp hz.1
    have hyt : y.val.time = t := Subtype.ext hy.1
    rcases y with ⟨⟨ty, b⟩, hyreg⟩
    dsimp only at hyt
    subst ty
    have hball := hy.2
    change S.sliceEDist t ⟨⟨t, a⟩, hreg⟩ ⟨⟨t, b⟩, hyreg⟩ < ENNReal.ofReal R at hball
    rw [ρ.supportPair.flow.regularPartSpacetime_sliceEDist hI hIn hc t a b hreg hyreg] at hball
    have hd : edist a b < ENNReal.ofReal R :=
      (ρ.supportPair.flow.edist_le_regularSliceEDist (t := t) a b).trans_lt hball
    have hd' : riemannianEDistOf (ρ.metric t) a.val b.val < ENNReal.ofReal R := hd
    have hs : s ∈ Ioo ((t : ℝ) - Tm) ((t : ℝ) + Tp) := hsurv.time_eq ▸ hz.2
    have hsD := hsurv.mem_interval
    have hcs : s ∈ ψ.openTimes := hwin' ⟨hs, hsD⟩
    have hby : ψ.toRegularPartChart ((b.val : ModelChanged E ρ.M), ⟨t, ht⟩) =
        ⟨⟨t, b⟩, hyreg⟩ := Subtype.ext rfl
    have hez : ψ.toRegularPartChart ((b.val : ModelChanged E ρ.M), ⟨s, hcs⟩) = zz := by
      have hw := RicciFlowSpacetime.survivesTo_chart_of_mem_times (𝓢 := S)
        (φ := ψ.toRegularPartChart) ⟨ψ, rfl⟩ (b.val : ModelChanged E ρ.M) ht hcs
      rw [hby] at hw
      exact hw.unique hsurv
    refine ⟨((b.val : ModelChanged E ρ.M), ⟨s, hcs.1⟩), hcs, congrArg Subtype.val hez, ?_⟩
    have hb := isCurvatureRadius_of_lt ρ.toNashSupportRow.solution hR hcurv
    have h2 := hb.2 s (hsD.2 : s ∈ ρ.D)
      (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩) b.val hd'
    rw [inv_pow] at h2
    exact (curvatureNorm_modelChanged (ρ.metric s) (b.val : ModelChanged E ρ.M)).le.trans h2

end NashSupportRow'

/-- The regular ball volume is monotone in the radius. -/
theorem regularBallVolume_mono_radius {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P) (o : Option ℕ) (x : (P o).flow.SpaceTime)
    {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    regularBallVolume hI hIn hcompat o x r₁ ≤ regularBallVolume hI hIn hcompat o x r₂ := by
  unfold regularBallVolume
  by_cases hx : x ∈ (P o).flow.regularPart
  · rw [dite_eq_left hx, dite_eq_left hx]
    exact (regularSpacetime hI hIn hcompat o).sliceVolume_mono
      ((regularSpacetime hI hIn hcompat o).sliceBall_mono _ h)
  · rw [dite_eq_right hx, dite_eq_right hx]

/-- **The row-side hypotheses of Theorem 9.24** (`Lem1516gRowGeometryStatement`), with
`C = r⁻²`. Choose limit times `s₁ < t(x_∞) < s` with `t(x_∞) + T⁺ < s`; eventually
`[s₁, s]` consists of row times. The chart on the open window `times ∩ (-∞, s)` below the pole
time gives regularity, unscathedness and the curvature bound
(`NashSupportRow'.rowWindowGeometry_of_eq`); the uniform Nash floor and the row chart at a small
scale `r'` give `|B(x_k, r'/2)| ≥ c` (`regularClauses_of_bounds`), and `r'/2 ≤ r`. -/
theorem lem1516gRowGeometry : Lem1516gRowGeometryStatement.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ hTop X hXc r Tp hr hTp hTpr hs hrad
  obtain ⟨δ, hδ, B, hB⟩ := nashSupportRowUniformNashFloor P C W hS τ₀ Y₀ hτ₀ ρ hTop X hXc
  obtain ⟨s, hsI, hslt⟩ := hs
  have htI : ((X none).time : ℝ) ∈ I none := (P none).subset (X none).time.2
  obtain ⟨s₁, hs₁, hs₁t⟩ := hS.leftOpen none _ htI
  have hIcc : Icc s₁ s ⊆ I none := (hS.ordConnected none).out hs₁ hsI
  have hrows : ∀ᶠ k in atTop, Icc s₁ s ⊆ I (some k) :=
    (hS.converges s₁ s hIcc).2.1.mono fun _ hk => hk.1
  set t : ℝ := ((X none).time : ℝ) with ht
  have hn : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast NeZero.pos (Module.finrank ℝ E)
  set a : ℝ := min δ (min ((t - s₁) / 2) ((s - t) / 2)) with ha
  have hapos : 0 < a := lt_min hδ (lt_min (by linarith) (by linarith))
  set r' : ℝ := min (min 1 a) (r / Module.finrank ℝ E) with hr'_def
  have hr' : 0 < r' := lt_min (lt_min one_pos hapos) (by positivity)
  have hr'1 : r' ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hr'a : r' ≤ a := (min_le_left _ _).trans (min_le_right _ _)
  have hr'r : r' ≤ r / Module.finrank ℝ E := min_le_right _ _
  have hr'2 : r' ^ 2 ≤ a := by nlinarith
  have hr'2δ : r' ^ 2 ≤ δ := hr'2.trans (min_le_left _ _)
  have hr'2l : r' ^ 2 ≤ (t - s₁) / 2 :=
    hr'2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr'2r : r' ^ 2 ≤ (s - t) / 2 :=
    hr'2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hnr : (Module.finrank ℝ E : ℝ) * r' ≤ r := by
    have h1 := mul_le_mul_of_nonneg_left hr'r hn.le
    rwa [mul_div_cancel₀ r hn.ne'] at h1
  have hr'2r' : r' / 2 ≤ r := by
    have : r' ≤ (Module.finrank ℝ E : ℝ) * r' := by
      have h1 : (1 : ℝ) ≤ Module.finrank ℝ E := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (Module.finrank ℝ E))
      nlinarith
    linarith
  have htime : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 t) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hXc).1
  have hα : 0 < noncollapseVolumeConstant (Module.finrank ℝ E) * Real.exp (-B) *
      (r' / 2) ^ Module.finrank ℝ E := by
    have := noncollapseVolumeConstant_pos (Module.finrank ℝ E)
    positivity
  refine ⟨(r ^ 2)⁻¹, _, hα, ?_⟩
  filter_upwards [hrad, hrows, hB r' hr' hr'2δ,
    htime.eventually (eventually_gt_nhds (by linarith : s₁ + r' ^ 2 < t)),
    htime.eventually (eventually_lt_nhds (by linarith : t < s - r' ^ 2)),
    htime.eventually (eventually_lt_nhds (by linarith : t < s - Tp))]
    with k hk hkI hkN hk₁ hk₂ hk₃
  have hkT : Icc s₁ s ⊆ (P (some k)).times := hkI.trans (hS.fullyDefined (some k))
  -- the volume, from the row chart at the small scale `r'`
  have hcurv' : ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * r') < (ρ k).radius (X (some k)) :=
    (ENNReal.ofReal_le_ofReal hnr).trans_lt hk
  obtain ⟨ψ, y, hty, he, hb, hw⟩ := (ρ k).exists_rowRegularChart (X (some k)) r' B s₁ s hr'
    (hs₁t.trans (by linarith)) hkT hcurv'
    (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩) hkN
  have hcl := regularClauses_of_bounds hS.ordConnected_times hIn hS.regularPartsCompatible' ψ y
    hty hr' hb hw
  rw [he] at hcl
  obtain ⟨-, -, -, hvol⟩ := hcl
  -- the geometry, from the chart on `times ∩ (-∞, s)`
  have hsT : s ∈ (P (some k)).times := hkT ⟨by linarith, le_rfl⟩
  have hTI : (P (some k)).times = I (some k) :=
    subset_antisymm (P (some k)).subset (hS.fullyDefined (some k))
  have hlo : ∀ x ∈ (P (some k)).times, ∃ y ∈ (P (some k)).times, y < x := by
    intro x hx
    rw [hTI] at hx ⊢
    exact hS.leftOpen (some k) x hx
  have hstop : s ≤ (ρ k).top :=
    (ρ k).isGreatest.2 ((ρ k).ambient_subset ((P (some k)).subset hsT))
  obtain ⟨h, hU, hRm⟩ := (ρ k).rowWindowGeometry_of_eq (ρ k).realize.1
    (hS.ordConnected_times (some k)) (hIn (some k)) (hS.regularPartsCompatible' (some k))
    (X (some k)) ((ρ k).point (X (some k))) ((ρ k).realize.2 (X (some k)))
    (J' := (P (some k)).times ∩ Iio s)
    (isOpen_inter_Iio_of_leftOpen (hS.ordConnected_times (some k)) hlo hsT)
    ((hS.ordConnected_times (some k)).inter ordConnected_Iio)
    (fun x hx => by
      obtain ⟨y, hy, hyx⟩ := hlo x hx.1
      exact ⟨y, ⟨hy, hyx.trans hx.2⟩, hyx⟩)
    inter_subset_left (fun x hx => lt_of_lt_of_le hx.2 hstop)
    ⟨(X (some k)).time.2, mem_Iio.2 (by linarith)⟩ hr le_rfl hTpr
    (fun x hx => ⟨hx.2, mem_Iio.2 (by linarith [hx.1.2])⟩) hk
  exact ⟨h, hU, hRm, hvol.trans (regularBallVolume_mono_radius _ _ _ _ _ hr'2r')⟩

end RicciFlow.Bamler.Structure
