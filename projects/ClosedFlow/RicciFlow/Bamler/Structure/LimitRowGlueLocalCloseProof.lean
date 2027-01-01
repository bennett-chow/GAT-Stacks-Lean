/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueLocal
import RicciFlow.Bamler.Structure.LimitRowGlueJointSmooth
import RicciFlow.Bamler.Structure.LimitRowRegularStarParabolic
import RicciFlow.Bamler.MetricFlow.ConvergenceChartLocalDistance

/-! # Closeness of two atlas members on overlaps (Claim 9.21.1)

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21, Claim 9.21.1), proof l.6018–6186, in atlas form.

`limitRowGlueLocalClose` proves `LimitRowGlueLocalCloseStatement E`.

* `lrglc_spatial_proximity`: near an interior chart time, stage slices of chart
  points converging to `p` are eventually close to the stage slice of `p`
  (`ConvergenceChart.exists_local_eventually_edist_le`).
* `lrglc_close_uniform`: for two atlas members `Kα`, `Kβ` and a compact set `L`
  of the window limit in both chart images, at times interior to the chart times of `Kβ`, the
  stage points of `Kα` and `Kβ` over the same point of `L` are eventually `ε`-close, uniformly
  on `L`. By contradiction there are stages `n_j` and points of `L` where they are `ε`-apart;
  after a further subsequence the `Kα`-coordinates `p_j` converge to `p` (the preimage of `L`
  is compact), and the `Kβ`-coordinates `q_j` converge to the `Kβ`-coordinates `q` of the same
  point (the chart maps are embeddings). The `Kα`-stage points converge to the limit point
  within the correspondence (field (c) of `Kα`), so by field (c) of `Kβ` they are `Kβ`-stage
  points at coordinates `q'_j → q`. The `Kβ`-stage points at `q_j` and at `q'_j` are both close
  to the one at `q`: a contradiction.
* `lrgl_time_mem_interior`: the times of `W_K` are interior to the times of `K.lim`
  (`limitRowChartTimesNhd`).
* `limitRowGlueLocalClose`: the row form. The compact `L ⊆ W_α ∩ W_β` moves to the window limit
  by `restrictSpaceTimeHomeomorph` (as in `limitRowGlueLocalKernel_of_children`), the local maps
  are read through `lrglMap_eq`, and the window slice distance is the Riemannian distance of
  the row metric at time `T + t` (`LimitRow.shiftMetric_apply`; by definition of the window).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u v uE
namespace RicciFlow.Bamler.Structure

section Generic

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **Stage slices of convergent chart points are eventually close to the stage slice of the
limit point**, near an interior chart time (as `convergenceChart_spatial_proximity`). -/
theorem lrglc_spatial_proximity (K : ConvergenceChart P C J) {t₀ : ℝ}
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

/-- **Equal chart points at equal times have equal slices**: if `c(y, s) = c'(y', s')`, then
`s` is a time of `c'` and `c_s(y) = c'_s(y')`. -/
theorem lrglc_slice_eq_of_toSpaceTime_eq {I' : Set ℝ} {F : MetricFlow.{u} I'}
    (c c' : F.RegularChart) {y : c.Carrier} {y' : c'.Carrier} {s s' : ℝ} {hs : s ∈ c.times}
    {hs' : s' ∈ c'.times}
    (h : c.toSpaceTime (y, ⟨s, hs⟩) = c'.toSpaceTime (y', ⟨s', hs'⟩)) :
    ∃ hs'' : s ∈ c'.times, c.slice ⟨s, hs⟩ y = c'.slice ⟨s, hs''⟩ y' := by
  have hss : s = s' := congrArg (fun w => (w.time : ℝ)) h
  subst hss
  exact ⟨hs', eq_of_heq (SpaceTime.mk.inj h).2⟩

/-- **Claim 9.21.1, uniformly on compacta, in the abstract setting.** See the module
docstring. -/
theorem lrglc_close_uniform (Kα Kβ : ConvergenceChart P C J)
    (L : Set (P none).flow.SpaceTime) (hL : IsCompact L)
    (hLd : ∀ w ∈ L, w ∈ range Kα.lim.toSpaceTime ∧ w ∈ range Kβ.lim.toSpaceTime ∧
      (w.time : ℝ) ∈ interior Kβ.lim.times) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (p : Kα.lim.Carrier × Kα.lim.times) (q : Kβ.lim.Carrier × Kβ.lim.times),
      Kα.lim.toSpaceTime p ∈ L → Kα.lim.toSpaceTime p = Kβ.lim.toSpaceTime q →
      ∀ (hsn : (p.2 : ℝ) ∈ (Kα.chart n).times) (htn : (p.2 : ℝ) ∈ (Kβ.chart n).times),
        edist ((Kα.chart n).slice ⟨p.2, hsn⟩ (Kα.toCarrier n p.1))
          ((Kβ.chart n).slice ⟨p.2, htn⟩ (Kβ.toCarrier n q.1)) < ENNReal.ofReal ε := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin Kα.lim.dim))
    Kα.lim.Carrier
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin Kβ.lim.dim))
    Kβ.lim.Carrier
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  simp only [not_forall, not_lt] at hcon
  obtain ⟨φ, hφ, hφP⟩ := extraction_of_frequently_atTop hcon
  choose p q hpL hpq hsn htn hbad using hφP
  have hiα : IsInducing Kα.lim.toSpaceTime := Kα.lim.isOpenEmbedding.isInducing
  have hiβ : IsInducing Kβ.lim.toSpaceTime := Kβ.lim.isOpenEmbedding.isInducing
  have hLc : IsCompact (Kα.lim.toSpaceTime ⁻¹' L) :=
    hiα.isCompact_preimage' hL fun w hw => (hLd w hw).1
  obtain ⟨pw, hpw, ψ, hψ, hconv⟩ := hLc.tendsto_subseq (x := p) hpL
  obtain ⟨-, ⟨qw, hqw⟩, hint⟩ := hLd _ hpw
  have hint' : (pw.2 : ℝ) ∈ interior Kβ.lim.times := hint
  set ν : ℕ → ℕ := φ ∘ ψ with hνdef
  have hν : StrictMono ν := hφ.comp hψ
  -- the `Kβ`-coordinates converge
  have hq' : Tendsto (fun k => q (ψ k)) atTop (𝓝 qw) := by
    rw [hiβ.tendsto_nhds_iff, hqw]
    refine ((Kα.lim.isOpenEmbedding.continuous.tendsto pw).comp hconv).congr fun k => ?_
    exact hpq (ψ k)
  set ts : ℕ → ℝ := fun k => ((p (ψ k)).2 : ℝ) with htsdef
  have hts : Tendsto ts atTop (𝓝 (pw.2 : ℝ)) :=
    ((continuous_subtype_val.comp continuous_snd).tendsto pw).comp hconv
  -- the `Kα`-stage points converge within the correspondence
  let xs : ∀ k, ((fun o => P (o.map ν)) (some k)).flow.SpaceTime := fun k =>
    (Kα.chart (ν k)).toSpaceTime (Kα.toCarrier (ν k) (p (ψ k)).1, ⟨ts k, hsn (ψ k)⟩)
  have hα := (Kα.converges_iff ν hν pw.1 pw.2 xs).2
    ⟨fun k => ((p (ψ k)).1, ts k), Eventually.of_forall fun k =>
      ⟨hsn (ψ k), (p (ψ k)).2.2, rfl⟩,
      ((continuous_fst.tendsto pw).comp hconv).prodMk_nhds hts⟩
  have hpw' : Kα.lim.toSpaceTime (pw.1, pw.2) = Kβ.lim.toSpaceTime (qw.1, qw.2) := hqw.symm
  rw [hpw'] at hα
  -- so they are `Kβ`-stage points at convergent coordinates
  obtain ⟨q', hq'ev, hq'lim⟩ := (Kβ.converges_iff ν hν qw.1 qw.2 xs).1 hα
  have hq'1 : Tendsto (fun k => (q' k).1) atTop (𝓝 qw.1) :=
    (continuous_fst.tendsto _).comp hq'lim
  have hq1 : Tendsto (fun k => (q (ψ k)).1) atTop (𝓝 qw.1) :=
    (continuous_fst.tendsto _).comp hq'
  have h1 := lrglc_spatial_proximity (Kβ.comp hν) hint' qw.1 hq1 hts (half_pos hε)
  have h2 := lrglc_spatial_proximity (Kβ.comp hν) hint' qw.1 hq'1 hts (half_pos hε)
  obtain ⟨k, hk1, hk2, hk3⟩ := (h1.and (h2.and hq'ev)).exists
  obtain ⟨hk3, -, hk4⟩ := hk3
  obtain ⟨hk5, hk6⟩ :=
    lrglc_slice_eq_of_toSpaceTime_eq (Kα.chart (ν k)) (Kβ.chart (ν k)) hk4.symm
  have hb := hbad (ψ k)
  change ENNReal.ofReal ε ≤ edist
    ((Kα.chart (ν k)).slice ⟨ts k, hsn (ψ k)⟩ (Kα.toCarrier (ν k) (p (ψ k)).1))
    ((Kβ.chart (ν k)).slice ⟨ts k, htn (ψ k)⟩ (Kβ.toCarrier (ν k) (q (ψ k)).1)) at hb
  rw [hk6] at hb
  have e1 : edist ((Kβ.chart (ν k)).slice ⟨ts k, htn (ψ k)⟩ (Kβ.toCarrier (ν k) qw.1))
      ((Kβ.chart (ν k)).slice ⟨ts k, htn (ψ k)⟩ (Kβ.toCarrier (ν k) (q (ψ k)).1)) <
      ENNReal.ofReal (ε / 2) := hk1 (htn (ψ k))
  have e2 : edist ((Kβ.chart (ν k)).slice ⟨ts k, htn (ψ k)⟩ (Kβ.toCarrier (ν k) qw.1))
      ((Kβ.chart (ν k)).slice ⟨ts k, htn (ψ k)⟩ (Kβ.toCarrier (ν k) (q' k).1)) <
      ENNReal.ofReal (ε / 2) := hk2 (htn (ψ k))
  have htri := edist_triangle_left
    ((Kβ.chart (ν k)).slice ⟨ts k, htn (ψ k)⟩ (Kβ.toCarrier (ν k) (q' k).1))
    ((Kβ.chart (ν k)).slice ⟨ts k, htn (ψ k)⟩ (Kβ.toCarrier (ν k) (q (ψ k)).1))
    ((Kβ.chart (ν k)).slice ⟨ts k, htn (ψ k)⟩ (Kβ.toCarrier (ν k) qw.1))
  have hsum : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  have hlt := htri.trans_lt (hsum ▸ ENNReal.add_lt_add e2 e1)
  exact absurd hb (not_le.2 hlt)

end Generic

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The times of `W_K` are interior to the chart times of `K.lim`.** -/
theorem lrgl_time_mem_interior [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {a : ℝ} {M : ℕ} {τ : ℕ → ℕ}
    (K : ConvergenceChart (fun o => limitRowWindow Z φ R M a (o.map τ))
      ((limitRowWindowCorrespondence Z φ R C M a).reindex (Option.map τ)) (∅ ∩ Ioo a 0))
    {x : R.flow.SpaceTime} (hx : x ∈ lrglChartDom K) :
    (x.time : ℝ) ∈ interior K.lim.times := by
  have hR : R.times = Iic 0 := hZ.2.1
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hopen : IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) : Set R.times) =
        {t : R.times | a < (t : ℝ)} ∩ {t : R.times | (t : ℝ) < 0} := by
      ext t
      exact ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩,
        fun h => ⟨⟨(show (t : ℝ) < 0 from h.2).le, h.1, h.2⟩, t.2⟩⟩
    rw [he]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hJ : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter (by rw [hR]; exact ordConnected_Iic)
  have hleft : ∀ t : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) t := by
    intro t
    have h1 : a < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    refine isLeftAccumulationTime_of_ordConnected hJ t ⟨⟨(a + t) / 2, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · exact show (a + t) / 2 ≤ 0 by linarith
    · linarith
    · linarith
    · exact hmem _ (by linarith)
    · exact show (a + t) / 2 < (t : ℝ) by linarith
  let K' : R.flow.RegularChart :=
    RegularChart.liftTimeRestrictionOfLeftAccumulation (F := R.flow)
      (hJI := inter_subset_right) K.lim hopen hleft
  obtain ⟨hsw, p₀, hp₀⟩ := hx
  have hp₀s : ((p₀.2 : K.lim.times) : ℝ) = x.time := congrArg (fun w => (w.time : ℝ)) hp₀
  have htK : (x.time : ℝ) ∈ K.lim.times := hp₀s ▸ p₀.2.2
  have hIic : R.times ∈ 𝓝 (x.time : ℝ) := mem_of_superset (Iic_mem_nhds hsw.2) hmem
  have hK'w : K'.times ∈ 𝓝[R.times] (x.time : ℝ) :=
    limitRowChartTimesNhd Y Z hlim φ R C hZ K' _ htK hsw.2 ⟨p₀.1⟩
  rw [nhdsWithin_eq_nhds.2 hIic] at hK'w
  exact mem_interior_iff_mem_nhds.2 hK'w

/-- **`LimitRowGlueLocalCloseStatement E`** (Claim 9.21.1 on compacta of overlaps). See the
module docstring. -/
theorem limitRowGlueLocalClose : LimitRowGlueLocalCloseStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M _ _ τ _ Kα Kβ L hL hLd ε hε
  have hR : R.times = Iic 0 := hZ.2.1
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  set Jw : Set ℝ := (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times with hJwdef
  have hJc : Jw.OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter (by rw [hR]; exact ordConnected_Iic)
  have hJ : ∀ t : Jw, IsLeftAccumulationTime Jw t := by
    intro t
    have h1 : a < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    refine isLeftAccumulationTime_of_ordConnected hJc t ⟨⟨(a + t) / 2, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · exact show (a + t) / 2 ≤ 0 by linarith
    · linarith
    · linarith
    · exact hmem _ (by linarith)
    · exact show (a + t) / 2 < (t : ℝ) by linarith
  set e := R.flow.restrictSpaceTimeHomeomorph (inter_subset_right : Jw ⊆ R.times) hJ
  have hJmem : ∀ x : R.flow.SpaceTime, (x.time : ℝ) ∈ Ioo a 0 → (x.time : ℝ) ∈ Jw :=
    fun x h => ⟨⟨h.2.le, h⟩, x.time.2⟩
  set Ls : Set {x : R.flow.SpaceTime // (x.time : ℝ) ∈ Jw} := Subtype.val ⁻¹' L with hLsdef
  have hLs : IsCompact Ls := by
    rw [IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset
      (fun x hx => ⟨⟨x, hJmem _ (hLd hx).1.choose⟩, rfl⟩)]
    exact hL
  set L' : Set (limitRowWindow Z φ R M a none).flow.SpaceTime := e.symm '' Ls with hL'def
  have hL' : IsCompact L' := hLs.image e.symm.continuous
  have hL'd : ∀ w ∈ L', w ∈ range Kα.lim.toSpaceTime ∧ w ∈ range Kβ.lim.toSpaceTime ∧
      (w.time : ℝ) ∈ interior Kβ.lim.times := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨⟨h1, hxα⟩, ⟨h2, hxβ⟩⟩ := hLd hx
    exact ⟨hxα, hxβ, lrgl_time_mem_interior hlim hZ Kβ (hLd hx).2⟩
  have hev := lrglc_close_uniform Kα Kβ L' hL' hL'd hε
  filter_upwards [hev, Kα.eventually_embedding, Kβ.eventually_embedding] with n hn hαn hβn
  intro x hx
  obtain ⟨hxα, hxβ⟩ := hLd hx
  obtain ⟨qα, hqα⟩ := hxα.choose_spec
  obtain ⟨qβ, hqβ⟩ := hxβ.choose_spec
  have htα : (qα.2 : ℝ) = x.time := congrArg (fun w => (w.time : ℝ)) hqα
  have htβ : (qβ.2 : ℝ) = x.time := congrArg (fun w => (w.time : ℝ)) hqβ
  have hsn : (qα.2 : ℝ) ∈ (Kα.chart n).times := hαn.1 qα.2.2
  have hqβt : (qα.2 : ℝ) ∈ Kβ.lim.times := by rw [htα, ← htβ]; exact qβ.2.2
  have htn : (qα.2 : ℝ) ∈ (Kβ.chart n).times := hβn.1 hqβt
  set qβ' : Kβ.lim.Carrier × Kβ.lim.times := (qβ.1, ⟨qα.2, hqβt⟩) with hqβ'def
  have hqq : qβ' = qβ := Prod.ext rfl (Subtype.ext (htα.trans htβ.symm))
  have hqβ' : Kβ.lim.toSpaceTime qβ' =
      limitRowWindowPoint Z φ R M a x.time.2 hxβ.choose x.point := by rw [hqq]; exact hqβ
  rw [lrglMap_eq Kα n hxα qα hqα hsn, lrglMap_eq Kβ n hxβ qβ' hqβ' htn]
  have hxL' : e.symm ⟨x, hJmem _ hxα.choose⟩ ∈ L' := ⟨_, hx, rfl⟩
  have hαL : Kα.lim.toSpaceTime qα ∈ L' := by rw [hqα]; exact hxL'
  have hαβ : Kα.lim.toSpaceTime qα = Kβ.lim.toSpaceTime qβ' := by rw [hqα, hqβ']
  have h := hn qα qβ' hαL hαβ hsn htn
  have h' : riemannianEDistOf (I := 𝓘(ℝ, E)) ((Z (φ (τ n + M))).shiftMetric qα.2)
      (((Kα.chart n).slice ⟨qα.2, hsn⟩ (Kα.toCarrier n qα.1)).val : (Z (φ (τ n + M))).M)
      (((Kβ.chart n).slice ⟨qα.2, htn⟩ (Kβ.toCarrier n qβ'.1)).val : (Z (φ (τ n + M))).M) <
      ENNReal.ofReal ε := h
  rw [← htα, ← LimitRow.shiftMetric_apply]
  exact h'

end RicciFlow.Bamler.Structure
