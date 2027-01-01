/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashSubseqRadiusProof
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitTdrrmUnique

/-! # The uniqueness child of `NashSubseqRadiusStatement'`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_RRstar_conv` (b), l.4778–4791, in
the general setting `Setting P C W H_n` with restriction-branch rows `NashSupportRow'`.
`NashRowRadiusUniqueStatement'` is proved (`nashRowRadiusUnique'`); with it,
`NashSubseqRadiusStatement'` rests on the extension child alone
(`nashSubseqRadius'_of_extension`).

This is the port of `noncollapsedRFLimitTdrrmUnique` (`NoncollapsedRFLimitTdrrmUnique.lean`).

* Generic, reused unchanged: the uniform chart clause of Lemma 9.23
  (`lemma923_chart_uniform_bounded`, `uniformChartAt_of_export`), the subsequence principle,
  interior chart times (`ConvergenceChart.mem_interior_times`) and the radius comparison
  `curvatureRadius_liminf_limsup_eq_of_tendsto`.
* Generic, adapted: `tendsto_edist_of_interior_worldline` is `tendsto_edist_of_worldline` with
  the worldline hypothesis asked only on closed windows in the interior of the chart times. A
  Nash row has a greatest time (the pole slice `{p}`) and possibly a least time, where no
  identity chart is available; the windows used lie in the interior anyway.
* Row-specific (`NashSupportRow'` counterparts of `NoncollapsedRFLimit.rowIdChart` and
  `row_chart_worldline`): `NashSupportRow'.exists_refChart` (a chart of the restricted support
  pair over an open window below the pole time, with fixed worldlines and full slices, from the
  full support of the conjugate heat kernel below the pole time),
  `NashSupportRow'.interior_worldline` (time independence of the slice transitions of the
  `H_n`-concentrated row flow) and `NashSupportRow'.slice_edist` (the slice distances are those
  of `g_t`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature RicciFlow.Geometry.ModelChange
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology ENNReal NNReal Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-! ## Spatial proximity with interior worldlines -/

section Proximity

universe u v w

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- Near an interior chart point, stage slices of nearby chart points are eventually close. -/
private theorem chart_spatial_proximity'' (K : ConvergenceChart P C J) {t₀ : ℝ}
    (ht₀ : t₀ ∈ interior K.lim.times)
    (p : K.lim.Carrier) {q : ℕ → K.lim.Carrier} {t : ℕ → ℝ}
    (hq : Tendsto q atTop (𝓝 p)) (ht : Tendsto t atTop (𝓝 t₀)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ hk : t k ∈ (K.chart k).times,
      edist ((K.chart k).slice ⟨t k, hk⟩ (K.toCarrier k p))
        ((K.chart k).slice ⟨t k, hk⟩ (K.toCarrier k (q k))) < ENNReal.ofReal ε := by
  obtain ⟨R, hR, _, δ, hδ, _, hb⟩ := K.exists_local_eventually_edist_le ht₀ p
  have htime : ∀ᶠ k in atTop, t k ∈ Icc (t₀ - δ) (t₀ + δ) :=
    ht.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hqR := hq.eventually (RicciFlow.Geometry.eventually_riemannianEDistOf_lt (K.lim.metric t₀) p
    (ENNReal.ofReal_pos.mpr hR))
  have hqε := hq.eventually (RicciFlow.Geometry.eventually_riemannianEDistOf_lt (K.lim.metric t₀) p
    (ENNReal.ofReal_pos.mpr (half_pos hε)))
  filter_upwards [hb, htime, hqR, hqε] with k hbk htk hRk hεk hk
  obtain ⟨hw, hh⟩ := hbk
  calc
    _ ≤ ENNReal.ofReal 2 * riemannianEDistOf (K.lim.metric t₀) p (q k) :=
      hh ⟨t k, htk⟩ (q k) hRk
    _ < ENNReal.ofReal 2 * ENNReal.ofReal (ε / 2) := by
      simpa only [mul_comm] using ENNReal.mul_lt_mul_left
        (by norm_num : ENNReal.ofReal (2 : ℝ) ≠ 0) ENNReal.ofReal_ne_top hεk
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring

/-- **Spatial proximity in a convergence chart, for flows with fixed interior worldlines.**
`tendsto_edist_of_worldline` with the worldline hypothesis asked only on closed windows in the
interior of the chart times: if two families converge within `C` to a point `lim(p, t₀)` with
`t₀` interior, their projections become close. -/
theorem tendsto_edist_of_interior_worldline {M : ℕ → Type w}
    (pt : ∀ k, (P (some k)).flow.SpaceTime → M k) (d : ∀ k, ℝ → M k → M k → ℝ≥0∞)
    (hcomm : ∀ k t x y, d k t x y = d k t y x)
    (htri : ∀ k t x y z, d k t x z ≤ d k t x y + d k t y z)
    (hd : ∀ k (φ : (P (some k)).flow.RegularChart) (t : ℝ) (ht : t ∈ φ.times) (y z : φ.Carrier),
      edist (φ.slice ⟨t, ht⟩ y) (φ.slice ⟨t, ht⟩ z) =
        d k t (pt k (φ.toSpaceTime (y, ⟨t, ht⟩))) (pt k (φ.toSpaceTime (z, ⟨t, ht⟩))))
    (hwl : ∀ k (φ : (P (some k)).flow.RegularChart) {a b : ℝ} (hab : Icc a b ⊆ interior φ.times)
      (y : φ.Carrier) (s t : Icc a b),
      pt k (φ.toSpaceTime (y, ⟨s, interior_subset (hab s.2)⟩)) =
        pt k (φ.toSpaceTime (y, ⟨t, interior_subset (hab t.2)⟩)))
    (Q : ConvergenceChart P C J) (p : Q.lim.Carrier) {t₀ : ℝ} (ht₀ : t₀ ∈ interior Q.lim.times)
    (xs ys : ∀ k, (P (some k)).flow.SpaceTime)
    (hx : C.PointConvergesWithin
      (fun o => (extend (Q.lim.toSpaceTime (p, ⟨t₀, interior_subset ht₀⟩)) xs o).time)
      (fun o => (extend (Q.lim.toSpaceTime (p, ⟨t₀, interior_subset ht₀⟩)) xs o).point) J)
    (hy : C.PointConvergesWithin
      (fun o => (extend (Q.lim.toSpaceTime (p, ⟨t₀, interior_subset ht₀⟩)) ys o).time)
      (fun o => (extend (Q.lim.toSpaceTime (p, ⟨t₀, interior_subset ht₀⟩)) ys o).point) J) :
    Tendsto (fun k => d k (xs k).time (pt k (xs k)) (pt k (ys k))) atTop (𝓝 0) := by
  obtain ⟨qx, hex, hqx⟩ := (Q.convergesIff_self p ⟨t₀, interior_subset ht₀⟩ xs).mp hx
  obtain ⟨qy, hey, hqy⟩ := (Q.convergesIff_self p ⟨t₀, interior_subset ht₀⟩ ys).mp hy
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds ht₀)
  let a := t₀ - δ / 2
  let b := t₀ + δ / 2
  have hwindow : Icc a b ⊆ interior Q.lim.times := by
    intro z hz
    apply hδsub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp only [a, b] at hz
    constructor <;> linarith [hz.1, hz.2]
  have hstage : ∀ᶠ k in atTop, Icc a b ⊆ interior (Q.chart k).times := by
    filter_upwards [Q.eventually_embedding] with k hk
    exact hwindow.trans (interior_mono hk.1)
  have hhood : Icc a b ∈ 𝓝 t₀ :=
    Icc_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith)
  have hxtime : ∀ᶠ k in atTop, (qx k).2 ∈ Icc a b :=
    ((continuous_snd.tendsto (p, t₀)).comp hqx).eventually hhood
  have hytime : ∀ᶠ k in atTop, (qy k).2 ∈ Icc a b :=
    ((continuous_snd.tendsto (p, t₀)).comp hqy).eventually hhood
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨e, -, he, heε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hepos : 0 < e := ENNReal.ofReal_pos.mp he
  have hpx := chart_spatial_proximity'' Q ht₀ p ((continuous_fst.tendsto (p, t₀)).comp hqx)
    ((continuous_snd.tendsto (p, t₀)).comp hqx) (half_pos hepos)
  have hpy := chart_spatial_proximity'' Q ht₀ p ((continuous_fst.tendsto (p, t₀)).comp hqy)
    ((continuous_snd.tendsto (p, t₀)).comp hqx) (half_pos hepos)
  filter_upwards [hex, hey, hstage, hxtime, hytime, hpx, hpy] with k hxk hyk hsk hxw hyw hpxk hpyk
  obtain ⟨hkx, -, hxeq⟩ := hxk
  obtain ⟨hky, -, hyeq⟩ := hyk
  have hw := hwl k (Q.chart k) hsk (Q.toCarrier k (qy k).1) ⟨(qx k).2, hxw⟩ ⟨(qy k).2, hyw⟩
  have hdx := hpxk hkx
  rw [hd] at hdx
  have hdy := hpyk hkx
  rw [hd] at hdy
  have hsum : ENNReal.ofReal (e / 2) + ENNReal.ofReal (e / 2) = ENNReal.ofReal e := by
    rw [← ENNReal.ofReal_add (half_pos hepos).le (half_pos hepos).le]
    congr 1
    ring
  rw [← hxeq, ← hyeq, ← hw]
  refine (le_of_lt ?_).trans heε.le
  rw [← hsum]
  refine (htri k _ _ _ _).trans_lt (ENNReal.add_lt_add ?_ hdy)
  rw [hcomm]
  exact hdx

end Proximity

/-! ## Row-specific facts for restriction-branch rows -/

universe u uE

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

namespace NashSupportRow'

variable {τ₀ Y₀ : ℝ} {I : Set ℝ} {P : MetricFlowPair.{u} I}

/-- **A reference chart of the restricted support pair** over an open window `(c, d)` with
`[c, d]` among its times: its open times contain `(c, d)`, its worldlines are fixed in `M`, and
it reaches every point at the times of `(c, d)`. -/
theorem exists_refChart (ρ : NashSupportRow'.{u} E τ₀ Y₀ P) {c d : ℝ} (hcd : c < d)
    (hsub : Icc c d ⊆ ρ.supportPair.times) :
    ∃ ψ : ρ.supportPair.flow.RegularChart, Ioo c d ⊆ ψ.openTimes ∧
      (∀ (x : ψ.Carrier) (s t : ℝ) (hs : s ∈ ψ.times) (ht : t ∈ ψ.times),
        (ψ.toSpaceTime (x, ⟨s, hs⟩)).point.val = (ψ.toSpaceTime (x, ⟨t, ht⟩)).point.val) ∧
      ∀ z : ρ.supportPair.flow.SpaceTime, (z.time : ℝ) ∈ Ioo c d →
        ∃ (x : ψ.Carrier) (hx : (z.time : ℝ) ∈ ψ.times), ψ.toSpaceTime (x, ⟨_, hx⟩) = z := by
  let J' : Set ℝ := Ioo c d
  have hJ'o : IsOpen J' := isOpen_Ioo
  have hJ'c : OrdConnected J' := ordConnected_Ioo
  have hJ'P : J' ⊆ I ∩ ρ.D := Ioo_subset_Icc_self.trans hsub
  have hJ's : J' ⊆ ρ.D := hJ'P.trans inter_subset_right
  have hIcc : Icc c d ⊆ ρ.D := hsub.trans inter_subset_right
  have hJ'l : ∀ s ∈ J', ∃ s' ∈ J', s' < s := by
    intro s hs
    exact ⟨(c + s) / 2, ⟨by linarith [hs.1], by linarith [hs.1, hs.2]⟩, by linarith [hs.1]⟩
  have hflowI := ρ.isRicciFlowOn.mono hIcc
  have hflowE := ρ.isRicciFlowOn.mono hJ's
  have hKE := ρ.isKernel.mono hJ's
  have hflowR := (isRicciFlowOn_modelChanged hcd hflowI).mono
    (Ioo_subset_Icc_self : J' ⊆ Icc c d)
  have hKR := (isEvolvingHeatKernelOn_modelChanged (ρ.isKernel.mono hIcc)
      hflowI.metric_local_extension).mono (Ioo_subset_Icc_self : J' ⊆ Icc c d)
  have hT : IsGreatest ρ.D ρ.top := ρ.isGreatest
  let O := metricFlowOfRicciFlowOn ρ.ordConnected ρ.isRicciFlowOn ρ.isKernel
  let ν := O.conjugateHeatKernelOfGreatest hT ρ.pole
  have hdT : d ≤ ρ.top := hT.2 (hIcc ⟨hcd.le, le_rfl⟩)
  have hfull : ∀ s : J', (ν.probability ⟨s, hJ's s.2⟩ :
      Measure (O.Slice ⟨s, hJ's s.2⟩)).support = univ := by
    intro s
    have hsT : (⟨s, hJ's s.2⟩ : ρ.D) < ⟨ρ.top, hT.1⟩ :=
      show (s : ℝ) < ρ.top from s.2.2.trans_le hdT
    rw [MetricFlow.ConjugateHeatFlow.support_eq_sliceSupport _ _ _ ⟨ρ.top, hT.1⟩ hsT]
    unfold O metricFlowOfRicciFlowOn
    exact sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ _ _ _ _ hsT
  let iso : FlowIsometry (metricFlowOfRicciFlowOn hJ'c hflowR hKR)
      (ρ.supportPair.flow.restrict hJ'P) :=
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
  have hsurj : ∀ (z : ρ.supportPair.flow.SpaceTime) (hz : (z.time : ℝ) ∈ Ioo c d),
      ψ.toSpaceTime ((z.point.val : ModelChanged E ρ.M), ⟨_, hz⟩) = z := fun z hz => rfl
  have hval : ∀ (x : ψ.Carrier) (s : ℝ) (hs : s ∈ ψ.times),
      ((ψ.toSpaceTime (x, ⟨s, hs⟩)).point.val : ModelChanged E ρ.M) = x := fun x s hs =>
    congrArg Prod.fst (ψ.isOpenEmbedding_toSpaceTime.injective
      (hsurj (ψ.toSpaceTime (x, ⟨s, hs⟩)) hs))
  exact ⟨ψ, fun s hs => ⟨hs, mem_nhdsWithin_of_mem_nhds (hJ'o.mem_nhds hs)⟩,
    fun x s t hs ht => (hval x s hs).trans (hval x t ht).symm,
    fun z hz => ⟨(z.point.val : ModelChanged E ρ.M), hz, hsurj z hz⟩⟩

/-- **Interior worldlines of the restricted support pair**, for any pair `P'` equal to it and
any point map `pt` agreeing with the inclusion: a regular chart of the `H`-concentrated flow
keeps its point of `M` on each closed window in the interior of its times. -/
theorem interior_worldline_of_eq (ρ : NashSupportRow'.{u} E τ₀ Y₀ P)
    {P' : MetricFlowPair.{u} I} (hP' : P' = ρ.supportPair) (pt : P'.flow.SpaceTime → ρ.M)
    (hpt : ∀ (z : P'.flow.SpaceTime) (z' : ρ.supportPair.flow.SpaceTime), HEq z z' →
      pt z = z'.point.val)
    {H : ℝ≥0} (hH : P'.flow.IsHConcentrated H) (φ : P'.flow.RegularChart) {a b : ℝ}
    (hab : Icc a b ⊆ interior φ.times) (y : φ.Carrier) (s t : Icc a b) :
    pt (φ.toSpaceTime (y, ⟨s, interior_subset (hab s.2)⟩)) =
      pt (φ.toSpaceTime (y, ⟨t, interior_subset (hab t.2)⟩)) := by
  subst hP'
  have hpt' : ∀ z, pt z = z.point.val := fun z => hpt z z HEq.rfl
  simp only [hpt']
  have hF := MetricFlow.transitionsTimeIndependent_of_isHConcentrated
    RicciFlow.Analysis.Heat.localInitialRegularity hH
  let f : Icc a b → ρ.M := fun q =>
    (φ.toSpaceTime (y, ⟨q, interior_subset (hab q.2)⟩)).point.val
  have hloc : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).mpr
    intro q
    have hqi := hab q.2
    obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hqi)
    have hIcc : Icc ((q : ℝ) - δ / 2) (q + δ / 2) ⊆ ρ.supportPair.times := by
      intro r hr
      refine φ.times_subset (interior_subset (hδsub ?_))
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.1, hr.2]
    obtain ⟨ψ, hψo, hψw, hψs⟩ := ρ.exists_refChart (c := (q : ℝ) - δ / 2) (d := q + δ / 2)
      (by linarith) hIcc
    have hqJ : (q : ℝ) ∈ Ioo ((q : ℝ) - δ / 2) (q + δ / 2) :=
      ⟨by linarith, by linarith⟩
    have hqφ : (q : ℝ) ∈ φ.openTimes :=
      ⟨interior_subset hqi, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hqi)⟩
    obtain ⟨x, hx, hxz⟩ := hψs (φ.toSpaceTime (y, ⟨q, interior_subset hqi⟩)) hqJ
    obtain ⟨χ, U, hU, V, hV, hmap⟩ := hF φ ψ y x q hqφ (hψo hqJ) hxz.symm
    have hqV : (q : ℝ) ∈ V := mem_of_mem_nhdsWithin (φ.times_subset hqφ.1) hV
    have hyU : y ∈ U := mem_of_mem_nhds hU
    have heq : f q = (ψ.toSpaceTime (χ y, ⟨q, (hψo hqJ).1⟩)).point.val :=
      congrArg (fun z => z.point.val) (hmap y hyU q (interior_subset hqi) (hψo hqJ).1 hqV)
    have hnear : Ioo ((q : ℝ) - δ / 2) (q + δ / 2) ∈ 𝓝 (q : ℝ) := isOpen_Ioo.mem_nhds hqJ
    have hc : Tendsto (fun r : Icc a b => (r : ℝ)) (𝓝 q) (𝓝[ρ.supportPair.times] (q : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.tendsto q,
        Eventually.of_forall fun r => φ.times_subset (interior_subset (hab r.2))⟩
    have hc' : Tendsto (fun r : Icc a b => (r : ℝ)) (𝓝 q) (𝓝 (q : ℝ)) :=
      continuous_subtype_val.tendsto q
    filter_upwards [hc hV, hc' hnear] with r hrV hrJ
    have hrψ : (r : ℝ) ∈ ψ.times := (hψo hrJ).1
    exact (congrArg (fun z => z.point.val)
      (hmap y hyU r (interior_subset (hab r.2)) hrψ hrV)).trans
        ((hψw (χ y) r q hrψ (hψo hqJ).1).trans heq.symm)
  let : PreconnectedSpace (Icc a b) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  exact hloc.apply_eq_of_preconnectedSpace s t

/-- **Interior worldlines of a restriction-branch row**: a regular chart of the
`H`-concentrated row flow keeps its row point on each closed window in the interior of its
times. -/
theorem interior_worldline (ρ : NashSupportRow'.{u} E τ₀ Y₀ P) {H : ℝ≥0}
    (hH : P.flow.IsHConcentrated H) (φ : P.flow.RegularChart) {a b : ℝ}
    (hab : Icc a b ⊆ interior φ.times) (y : φ.Carrier) (s t : Icc a b) :
    ρ.point (φ.toSpaceTime (y, ⟨s, interior_subset (hab s.2)⟩)) =
      ρ.point (φ.toSpaceTime (y, ⟨t, interior_subset (hab t.2)⟩)) :=
  ρ.interior_worldline_of_eq ρ.realize.1 ρ.point ρ.realize.2 hH φ hab y s t

/-- The slice distances of the restricted support pair, for any pair `P'` equal to it and any
point map `pt` agreeing with the inclusion, are those of `g_t`. -/
theorem slice_edist_of_eq (ρ : NashSupportRow'.{u} E τ₀ Y₀ P)
    {P' : MetricFlowPair.{u} I} (hP' : P' = ρ.supportPair) (pt : P'.flow.SpaceTime → ρ.M)
    (hpt : ∀ (z : P'.flow.SpaceTime) (z' : ρ.supportPair.flow.SpaceTime), HEq z z' →
      pt z = z'.point.val)
    (t : P'.times) (x y : P'.flow.Slice t) :
    edist x y = riemannianEDistOf (ρ.metric t) (pt ⟨t, x⟩) (pt ⟨t, y⟩) := by
  subst hP'
  rw [hpt _ _ HEq.rfl, hpt _ _ HEq.rfl]
  rfl

/-- **The slice distances of a restriction-branch row are those of `g_t`.** -/
theorem slice_edist (ρ : NashSupportRow'.{u} E τ₀ Y₀ P) (t : P.times)
    (x y : P.flow.Slice t) :
    edist x y = riemannianEDistOf (ρ.metric t) (ρ.point ⟨t, x⟩) (ρ.point ⟨t, y⟩) :=
  ρ.slice_edist_of_eq ρ.realize.1 ρ.point ρ.realize.2 t x y

/-- The rows are Ricci flow solutions in the sense of `IsSolutionOn`, given two times. -/
theorem isSolutionOn_solution (ρ : NashSupportRow'.{u} E τ₀ Y₀ P) (hIn : P.times.Nontrivial) :
    IsSolutionOn ρ.toNashSupportRow.solution := by
  obtain ⟨s, hs, t, ht, hst⟩ := hIn
  have hsD : (s : ℝ) ∈ ρ.D := ρ.ambient_subset (P.subset hs)
  have htD : (t : ℝ) ∈ ρ.D := ρ.ambient_subset (P.subset ht)
  rcases lt_or_gt_of_ne hst with h | h
  · exact RicciFlow.Geometry.Flow.IsRicciFlowOn.isSolutionOn_of_ordConnected
      (S := ρ.toNashSupportRow.solution) ρ.isRicciFlowOn ρ.ordConnected h
      (ρ.ordConnected.out hsD htD)
  · exact RicciFlow.Geometry.Flow.IsRicciFlowOn.isSolutionOn_of_ordConnected
      (S := ρ.toNashSupportRow.solution) ρ.isRicciFlowOn ρ.ordConnected h
      (ρ.ordConnected.out htD hsD)

end NashSupportRow'

/-! ## The uniqueness child -/

/-- **`NashRowRadiusUniqueStatement'`** (`Cl_rrm_RRstar_conv` (b), l.4778–4791), the port of
`noncollapsedRFLimitTdrrmUnique` to restriction-branch rows. -/
theorem nashRowRadiusUnique' : NashRowRadiusUniqueStatement'.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ hTop z hz hsm X X' v hX hX' hv
  obtain ⟨s₀, hs₀, hzs₀⟩ := hz
  obtain ⟨Wn, hWn, hcharts⟩ := uniformChartAt_of_export (P := P) (C := C) (J := W) _ _ _
    (lemma923_chart_uniform_bounded hS _ _ _) z hsm ⟨s₀, (P none).subset hs₀, hzs₀⟩
  have hprox : Tendsto (fun k => riemannianEDistOf ((ρ k).metric (X k).time)
      ((ρ k).point (X k)) ((ρ k).point (X' k))) atTop (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    apply _root_.Bamler.MetricFlow.SmoothConvergence.eventually_of_forall_subseq
    intro σ hσ
    obtain ⟨ns, hns, Q, hcover, hbelow⟩ := hcharts σ hσ
    have hm : StrictMono (σ ∘ ns) := hσ.comp hns
    obtain ⟨⟨p, t⟩, hpt⟩ := hcover (mem_of_mem_nhds hWn)
    obtain ⟨s, hs, hts⟩ := hbelow (Q.lim.toSpaceTime (p, t)) ⟨(p, t), rfl⟩
    have hti := Q.mem_interior_times (hS.comp_strictMono hm) p t.2 (hS.fullyDefined none hs) hts
    have hXm := (pointConvergesWithin_congr (C := C.reindex (Option.map (σ ∘ ns)))
      (extend_comp (P := P) (σ ∘ ns) z X) W).mp (hX.comp_strictMono hm)
    have hXm' := (pointConvergesWithin_congr (C := C.reindex (Option.map (σ ∘ ns)))
      (extend_comp (P := P) (σ ∘ ns) z X') W).mp (hX'.comp_strictMono hm)
    rw [← hpt] at hXm hXm'
    have hd := tendsto_edist_of_interior_worldline
      (M := fun k => (ρ ((σ ∘ ns) k)).M)
      (fun k w => (ρ ((σ ∘ ns) k)).point w)
      (fun k t => riemannianEDistOf ((ρ ((σ ∘ ns) k)).metric t))
      (fun k t => riemannianEDistOf_comm ((ρ ((σ ∘ ns) k)).metric t))
      (fun k t => riemannianEDistOf_triangle ((ρ ((σ ∘ ns) k)).metric t))
      (fun k φ t ht y z => (ρ ((σ ∘ ns) k)).slice_edist ⟨t, φ.times_subset ht⟩ _ _)
      (fun k φ _ _ hab y s t => (ρ ((σ ∘ ns) k)).interior_worldline
        (hS.hConcentrated (some ((σ ∘ ns) k))) φ hab y s t)
      Q p hti (fun k => X ((σ ∘ ns) k)) (fun k => X' ((σ ∘ ns) k)) hXm hXm'
    exact ⟨ns, hns, ENNReal.tendsto_nhds_zero.mp hd ε hε⟩
  have hgap : Tendsto (fun k => |((X' k).time : ℝ) - (X k).time|) atTop (𝓝 0) := by
    simpa only [SmoothConvergence.extend, sub_self, abs_zero] using (hX'.1.sub hX.1).abs
  obtain ⟨hli, hls⟩ := curvatureRadius_liminf_limsup_eq_of_tendsto
    (fun k => (ρ k).toNashSupportRow.solution)
    (fun k => (ρ k).isSolutionOn_solution (hIn (some k)))
    (fun k => (ρ k).ordConnected) (fun k => subset_rfl)
    (fun k => (ρ k).point (X k)) (fun k => (ρ k).point (X' k))
    (fun k => (X' k).time) (fun k => (X k).time)
    (Eventually.of_forall fun k => ⟨(ρ k).ambient_subset ((P (some k)).subset (X' k).time.2),
      (ρ k).ambient_subset ((P (some k)).subset (X k).time.2)⟩) hgap hprox
  have h1 : liminf (fun k => (ρ k).radius (X' k)) atTop = v :=
    hli.symm.trans hv.liminf_eq
  have h2 : limsup (fun k => (ρ k).radius (X' k)) atTop = v :=
    hls.symm.trans hv.limsup_eq
  exact tendsto_of_liminf_eq_limsup h1 h2

/-- **`NashSubseqRadiusStatement'` over the extension child alone.** -/
theorem nashSubseqRadius'_of_extension (hext : NashRowRadiusExtensionStatement'.{u} E) :
    NashSubseqRadiusStatement'.{u} E :=
  nashSubseqRadius'_of_children nashRowRadiusUnique' hext

end RicciFlow.Bamler.Structure
