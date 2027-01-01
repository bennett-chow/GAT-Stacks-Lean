/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq
import RicciFlow.Bamler.MetricFlow.RegularChartMeasure
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicBall
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealization

/-!
# Within-limits of two atlas members agree

Lane B2 of Theorem 9.24 (Bamler, *Compactness theory of the space of super Ricci flows*,
Inventiones 2023, `Thm_conv_parab_nbhd`, arXiv v2 `synthflow31-arxiv-2.tex`), planned by scout
S-924B (§2, B2; probe l.292–310). Claim 9.24.1 (TeX l.6254–6255) identifies the limit flow on
`P°(x_∞)` with the corresponding part of the Hamilton limit `P′`, both limits of the same
sequence, and the proof iterates it (l.6266). In the atlas form of Theorem 9.21 (owner decision
2026-11-01) this is the uniqueness of within-limits across two atlas members `Kα`, `Kβ` (F0's
`ConvergenceChart`) whose chart intervals overlap in more than a point.

## Main results

- `RegularChart.toSpaceTime_eq_of_eq_of_mem_inter`: two chart lines of one flow (regular charts
  with compatible restrictions, over an interval) that meet at one common chart time meet at
  every common chart time, provided the common interval has interior. Label P.
- `ConvergenceChart.within_limit_unique`: if `x_n → Kα.lim(p, t)` and `x_n → Kβ.lim(q, t)`
  within the correspondence and both members satisfy the chartwise Theorem 9.21(d)
  (`TimewiseTendsto`), then `Kα.lim(p, t) = Kβ.lim(q, t)`. Label C (given the atlas form).

## Deviation from S-924B

The common time `t`, and the stage times `𝔱(x_n)`, may be endpoints of the common chart interval
that are not relatively open in the time set, where the chart worldlines are not worldlines of
the regular part. The generic lemma treats them by an `R₁` closure argument (the natural
topology is `R₁`, chart images are open, chart domains are Hausdorff) instead of
`survivalPoint_eq_chart`.
-/

open Set Filter MeasureTheory Topology RicciFlow.Geometry
open scoped NNReal ENNReal

noncomputable section

namespace Bamler.MetricFlow

universe u v

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- **Chart lines that meet once agree on the common chart interval** (Theorem 9.24, Claim
9.24.1 and its iteration, TeX l.6254–6255 and l.6266, the identification of worldlines in two
charts; scout S-924B's lane B2, generic step). Let `I` be an interval and `φ`, `ψ` regular charts
of `F` with compatible restrictions to their relatively open times, whose common interval
`T = φ.times ∩ ψ.times` has interior. If `φ(a, b) = ψ(a', b)` for one `b ∈ T`, then
`φ(a, r) = ψ(a', r)` for every `r ∈ T`. Route: on `interior T` both lines are worldlines of the
regular part (`regularPartSpacetime`) and survival is unique; at the other points of
`T ⊆ closure (interior T)` the two lines have inseparable limits in the `R₁` natural topology, and
inseparable points of an open chart image are equal. Label P. -/
theorem RegularChart.toSpaceTime_eq_of_eq_of_mem_inter (hI : I.OrdConnected)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    {φ ψ : F.RegularChart} {a : φ.Carrier} {a' : ψ.Carrier} {b r : ℝ}
    (hb : b ∈ φ.times ∩ ψ.times) (hr : r ∈ φ.times ∩ ψ.times)
    (hint : (interior (φ.times ∩ ψ.times)).Nonempty)
    (h : φ.toSpaceTime (a, ⟨b, hb.1⟩) = ψ.toSpaceTime (a', ⟨b, hb.2⟩)) :
    φ.toSpaceTime (a, ⟨r, hr.1⟩) = ψ.toSpaceTime (a', ⟨r, hr.2⟩) := by
  classical
  set T := φ.times ∩ ψ.times
  obtain ⟨r₀, hr₀⟩ := hint
  have hφo : ∀ r ∈ interior T, r ∈ φ.openTimes := fun r hr =>
    ⟨(interior_subset hr).1, mem_nhdsWithin_of_mem_nhds
      (mem_of_superset (mem_interior_iff_mem_nhds.1 hr) inter_subset_left)⟩
  have hψo : ∀ r ∈ interior T, r ∈ ψ.openTimes := fun r hr =>
    ⟨(interior_subset hr).2, mem_nhdsWithin_of_mem_nhds
      (mem_of_superset (mem_interior_iff_mem_nhds.1 hr) inter_subset_right)⟩
  have hIn : I.Nontrivial := by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hr₀)
    refine ⟨r₀, φ.times_subset (hball (Metric.mem_ball_self hε)).1, r₀ + ε / 2,
      φ.times_subset (hball ?_).1, (by linarith : r₀ < r₀ + ε / 2).ne⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  -- on `interior T` the chart lines are worldlines of the regular part
  have hline : ∀ {c : ψ.Carrier} {r₁ r₂ : ℝ} (h₁ : r₁ ∈ interior T) (h₂ : r₂ ∈ interior T),
      φ.toSpaceTime (a, ⟨r₁, (interior_subset h₁).1⟩) =
        ψ.toSpaceTime (c, ⟨r₁, (interior_subset h₁).2⟩) →
      φ.toSpaceTime (a, ⟨r₂, (interior_subset h₂).1⟩) =
        ψ.toSpaceTime (c, ⟨r₂, (interior_subset h₂).2⟩) := by
    intro c r₁ r₂ h₁ h₂ e
    have hφs := RicciFlowSpacetime.survivesTo_chart_of_mem_times
      (𝓢 := F.regularPartSpacetime hI hIn hcompat) ⟨φ, rfl⟩ a (hφo r₁ h₁) (hφo r₂ h₂)
    have hψs := RicciFlowSpacetime.survivesTo_chart_of_mem_times
      (𝓢 := F.regularPartSpacetime hI hIn hcompat) ⟨ψ, rfl⟩ c (hψo r₁ h₁) (hψo r₂ h₂)
    have e' : φ.toRegularPartChart (a, ⟨r₁, hφo r₁ h₁⟩) =
        ψ.toRegularPartChart (c, ⟨r₁, hψo r₁ h₁⟩) := Subtype.ext e
    rw [e'] at hφs
    exact congrArg Subtype.val (hφs.unique hψs)
  -- chart lines are continuous on the chart interval
  have hL : ∀ (χ : F.RegularChart) (c : χ.Carrier), ∃ L : ℝ → F.SpaceTime,
      ContinuousOn L χ.times ∧ ∀ r (h : r ∈ χ.times), L r = χ.toSpaceTime (c, ⟨r, h⟩) := by
    intro χ c
    refine ⟨fun r => if h : r ∈ χ.times then χ.toSpaceTime (c, ⟨r, h⟩) else
      φ.toSpaceTime (a, ⟨b, hb.1⟩), ?_, fun r h => dite_eq_left h⟩
    rw [continuousOn_iff_continuous_domRestrict]
    have : χ.times.domRestrict (fun r => if h : r ∈ χ.times then χ.toSpaceTime (c, ⟨r, h⟩) else
        φ.toSpaceTime (a, ⟨b, hb.1⟩)) = fun r : χ.times => χ.toSpaceTime (c, r) := by
      funext r
      simp [Set.domRestrict, r.2]
    rw [this]
    exact χ.isOpenEmbedding_toSpaceTime.continuous.comp (Continuous.prodMk_right c)
  have hcl : T ⊆ closure (interior T) := by
    have hconv : Convex ℝ T := (φ.ordConnected_times.inter ψ.ordConnected_times).convex
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior ⟨r₀, hr₀⟩]
    exact subset_closure
  -- lines agreeing on `interior T` agree on `T` (`R₁` limits and the open image of `ψ`)
  have hsep : ∀ {c : ψ.Carrier} {r : ℝ} (hr : r ∈ T),
      (∀ r' (h' : r' ∈ interior T), φ.toSpaceTime (a, ⟨r', (interior_subset h').1⟩) =
        ψ.toSpaceTime (c, ⟨r', (interior_subset h').2⟩)) →
      φ.toSpaceTime (a, ⟨r, hr.1⟩) = ψ.toSpaceTime (c, ⟨r, hr.2⟩) := by
    intro c r hr hagree
    obtain ⟨Lφ, hLφc, hLφ⟩ := hL φ a
    obtain ⟨Lψ, hLψc, hLψ⟩ := hL ψ c
    have : (𝓝[interior T] r).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl hr)
    have h₁ : Tendsto Lφ (𝓝[interior T] r) (𝓝 (Lφ r)) :=
      ((hLφc r hr.1).mono (interior_subset.trans inter_subset_left)).tendsto
    have h₂ : Tendsto Lφ (𝓝[interior T] r) (𝓝 (Lψ r)) :=
      ((hLψc r hr.2).mono (interior_subset.trans inter_subset_right)).tendsto.congr'
        (eventually_nhdsWithin_of_forall fun r' h' => by
          rw [hLψ r' (interior_subset h').2, hLφ r' (interior_subset h').1]
          exact (hagree r' h').symm)
    have hins := tendsto_nhds_unique_inseparable h₁ h₂
    rw [hLφ r hr.1, hLψ r hr.2] at hins
    obtain ⟨p, hp⟩ := (hins.mem_open_iff ψ.isOpen_range_toSpaceTime).2 ⟨_, rfl⟩
    rw [← hp] at hins ⊢
    exact congrArg ψ.toSpaceTime
      (ψ.isOpenEmbedding_toSpaceTime.isInducing.inseparable_iff.1 hins).eq
  -- near `b`, the line of `φ` enters the open image of `ψ` at an interior time
  obtain ⟨Lφ, hLφc, hLφ⟩ := hL φ a
  have : (𝓝[interior T] b).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl hb)
  have hev : ∀ᶠ r' in 𝓝[interior T] b, Lφ r' ∈ range ψ.toSpaceTime :=
    ((hLφc b hb.1).mono (interior_subset.trans inter_subset_left)).tendsto
      (ψ.isOpen_range_toSpaceTime.mem_nhds (by rw [hLφ b hb.1, h]; exact ⟨_, rfl⟩))
  obtain ⟨r₁, ⟨⟨c, ⟨r₁', hr₁'⟩⟩, hc⟩, hr₁⟩ := (hev.and self_mem_nhdsWithin).exists
  rw [hLφ r₁ (interior_subset hr₁).1] at hc
  obtain rfl : r₁' = r₁ := congrArg (fun z : F.SpaceTime => (z.time : ℝ)) hc
  have hagree : ∀ r' (h' : r' ∈ interior T), φ.toSpaceTime (a, ⟨r', (interior_subset h').1⟩) =
      ψ.toSpaceTime (c, ⟨r', (interior_subset h').2⟩) := fun r' h' => hline hr₁ h' hc.symm
  obtain rfl : c = a' :=
    congrArg Prod.fst (ψ.injective_toSpaceTime ((hsep hb hagree).symm.trans h))
  exact hsep hr hagree

namespace SmoothConvergence

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **Within-limits of two atlas members agree** (Theorem 9.24, Claim 9.24.1, TeX l.6254–6255,
and its iteration, l.6266, in the atlas form of Theorem 9.21; scout S-924B's lane B2, probe
statement verbatim). If `x_n → Kα.lim(p, t)` and `x_n → Kβ.lim(q, t)` within the correspondence,
both members satisfy the chartwise Theorem 9.21(d) (`TimewiseTendsto`, given), and the two chart
intervals overlap in more than a point, then `Kα.lim(p, t) = Kβ.lim(q, t)`. Route: pick a time
`s` interior to the overlap that is time-wise along a subsequence (`Setting.exists_timewise`); by
Theorem 9.21(c) (`ConvergenceChart.convergesIff_self`) the stage points are `x_n` in both stage
charts, so the stage chart lines agree at `s`
(`RegularChart.toSpaceTime_eq_of_eq_of_mem_inter`); Theorem 9.21(d) at `s` gives one ambient
limit for `Kα.lim(p, s)` and `Kβ.lim(q, s)`, the embedding is isometric, and the limit chart lines
agree at `t`. V-9's corrections of Theorem 9.24 do not concern Claim 9.24.1. Label C: given the
atlas form (the hypotheses `TimewiseTendsto` are the atlas members' Theorem 9.21(d), A4's
output). -/
theorem ConvergenceChart.within_limit_unique {H : ℝ≥0} (hS : Setting P C J H)
    (Kα Kβ : ConvergenceChart P C J) (hdα : TimewiseTendsto Kα) (hdβ : TimewiseTendsto Kβ)
    (p : Kα.lim.Carrier) (q : Kβ.lim.Carrier) (t : ℝ) (htα : t ∈ Kα.lim.times)
    (htβ : t ∈ Kβ.lim.times) (hnt : (Kα.lim.times ∩ Kβ.lim.times).Nontrivial)
    (xs : ∀ n, (P (some n)).flow.SpaceTime)
    (hxα : C.PointConvergesWithin (fun o => (extend (Kα.lim.toSpaceTime (p, ⟨t, htα⟩)) xs o).time)
      (fun o => (extend (Kα.lim.toSpaceTime (p, ⟨t, htα⟩)) xs o).point) J)
    (hxβ : C.PointConvergesWithin (fun o => (extend (Kβ.lim.toSpaceTime (q, ⟨t, htβ⟩)) xs o).time)
      (fun o => (extend (Kβ.lim.toSpaceTime (q, ⟨t, htβ⟩)) xs o).point) J) :
    Kα.lim.toSpaceTime (p, ⟨t, htα⟩) = Kβ.lim.toSpaceTime (q, ⟨t, htβ⟩) := by
  set T := Kα.lim.times ∩ Kβ.lim.times
  have hTc : T.OrdConnected := Kα.lim.ordConnected_times.inter Kβ.lim.ordConnected_times
  obtain ⟨lo, hlo, hi, hhi, hlohi⟩ : ∃ lo ∈ T, ∃ hi ∈ T, lo < hi := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hnt
    rcases lt_or_gt_of_ne hxy with h | h
    exacts [⟨x, hx, y, hy, h⟩, ⟨y, hy, x, hx, h⟩]
  have hTo : Ioo lo hi ⊆ interior T :=
    interior_maximal (Ioo_subset_Icc_self.trans (hTc.out hlo hhi)) isOpen_Ioo
  -- a time-wise time `s` interior to the overlap
  obtain ⟨κ, hκ, E, hE, htw⟩ := hS.exists_timewise strictMono_id
  obtain ⟨s, hs, hsE⟩ : ∃ s ∈ Ioo lo hi, s ∉ E := by
    by_contra hcon
    push Not at hcon
    have h0 : volume (Ioo lo hi) = 0 := measure_mono_null hcon hE
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
    linarith
  have hsT : s ∈ T := hTc.out hlo hhi (Ioo_subset_Icc_self hs)
  have hconv : MetricFlowPair.ConvergesWithinOnCompacts (fun o => P (o.map κ))
      (C.reindex (Option.map κ)) (J ∪ {s}) :=
    (htw s ⟨(P none).subset (Kα.lim.times_subset hsT.1), hsE⟩ id strictMono_id).converges
  have hlt : ∀ tm, IsGreatest (I none) tm → s < tm := fun tm htm =>
    hs.2.trans_le (htm.2 ((P none).subset (Kα.lim.times_subset hhi.1)))
  -- the stage chart lines of `x_n` agree at `s`
  obtain ⟨qα, hqα, hqαt⟩ := (Kα.convergesIff_self p ⟨t, htα⟩ xs).1 hxα
  obtain ⟨qβ, hqβ, hqβt⟩ := (Kβ.convergesIff_self q ⟨t, htβ⟩ xs).1 hxβ
  have hstage : ∀ᶠ n in atTop, ∃ (hα : s ∈ (Kα.chart n).times) (hβ : s ∈ (Kβ.chart n).times),
      (Kα.chart n).slice ⟨s, hα⟩ (Kα.toCarrier n (qα n).1) =
        (Kβ.chart n).slice ⟨s, hβ⟩ (Kβ.toCarrier n (qβ n).1) := by
    filter_upwards [hqα, hqβ, Kα.eventually_embedding, Kβ.eventually_embedding] with n
      hnα hnβ hembα hembβ
    obtain ⟨hα, -, eα⟩ := hnα
    obtain ⟨hβ, -, eβ⟩ := hnβ
    obtain ⟨hsubα, -, -⟩ := hembα
    obtain ⟨hsubβ, -, -⟩ := hembβ
    have htn : (qα n).2 = (qβ n).2 :=
      (congrArg (fun z : (P (some n)).flow.SpaceTime => (z.time : ℝ)) eα).trans
        (congrArg (fun z : (P (some n)).flow.SpaceTime => (z.time : ℝ)) eβ).symm
    have hβ' : (qα n).2 ∈ (Kβ.chart n).times := by rw [htn]; exact hβ
    have e : (Kα.chart n).toSpaceTime (Kα.toCarrier n (qα n).1, ⟨(qα n).2, hα⟩) =
        (Kβ.chart n).toSpaceTime (Kβ.toCarrier n (qβ n).1, ⟨(qα n).2, hβ'⟩) := by
      have : (⟨(qβ n).2, hβ⟩ : (Kβ.chart n).times) = ⟨(qα n).2, hβ'⟩ := Subtype.ext htn.symm
      rw [eα, ← this, eβ]
    have hTn : T ⊆ (Kα.chart n).times ∩ (Kβ.chart n).times := inter_subset_inter hsubα hsubβ
    have key := RegularChart.toSpaceTime_eq_of_eq_of_mem_inter (hS.ordConnected_times (some n))
      (hS.regularPartsCompatible' (some n)) ⟨hα, hβ'⟩ (hTn hsT)
      ⟨s, interior_mono hTn (hTo hs)⟩ e
    exact ⟨(hTn hsT).1, (hTn hsT).2,
      (RegularChart.toSpaceTime_eq_iff_slice_eq _ _ (hTn hsT).1 (hTn hsT).2 _ _).1 key⟩
  -- Theorem 9.21(d) at `s` for both members
  have hpα : Tendsto (fun n => (qα n).1) atTop (𝓝 p) := (continuous_fst.tendsto _).comp hqαt
  have hpβ : Tendsto (fun n => (qβ n).1) atTop (𝓝 q) := (continuous_fst.tendsto _).comp hqβt
  have hdα' := hdα κ hκ s hsT.1 hconv hlt _ hpα.isCompact_insert_range
  have hdβ' := hdβ κ hκ s hsT.2 hconv hlt _ hpβ.isCompact_insert_range
  have hsC : s ∈ C.times none := by
    obtain ⟨k, hk⟩ := (hdα' 1 one_pos).exists
    obtain ⟨-, hc, -⟩ := hk p (mem_insert _ _)
    exact hc.2
  have hcα : Tendsto (fun k => C.embedding none ⟨s, hsC⟩ (Kα.lim.slice ⟨s, hsT.1⟩ (qα (κ k)).1))
      atTop (𝓝 (C.embedding none ⟨s, hsC⟩ (Kα.lim.slice ⟨s, hsT.1⟩ p))) :=
    (((C.continuous_embedding none _).comp (Kα.lim.continuous_slice _)).tendsto p).comp
      (hpα.comp hκ.tendsto_atTop)
  have hcβ : Tendsto (fun k => C.embedding none ⟨s, hsC⟩ (Kβ.lim.slice ⟨s, hsT.2⟩ (qβ (κ k)).1))
      atTop (𝓝 (C.embedding none ⟨s, hsC⟩ (Kβ.lim.slice ⟨s, hsT.2⟩ q))) :=
    (((C.continuous_embedding none _).comp (Kβ.lim.continuous_slice _)).tendsto q).comp
      (hpβ.comp hκ.tendsto_atTop)
  have hy : C.embedding none ⟨s, hsC⟩ (Kα.lim.slice ⟨s, hsT.1⟩ p) =
      C.embedding none ⟨s, hsC⟩ (Kβ.lim.slice ⟨s, hsT.2⟩ q) := by
    refine eq_of_forall_dist_le fun ε hε => ?_
    have hε4 : 0 < ε / 4 := by positivity
    obtain ⟨k, ⟨hα, hβ, hst⟩, h₂, h₃, h₄, h₅⟩ := ((hκ.tendsto_atTop.eventually hstage).and
      ((hdα' _ hε4).and ((hdβ' _ hε4).and ((Metric.tendsto_nhds.1 hcα _ hε4).and
        (Metric.tendsto_nhds.1 hcβ _ hε4))))).exists
    obtain ⟨hnα, hcα', e₂⟩ := h₂ _ (mem_insert_of_mem _ ⟨κ k, rfl⟩)
    obtain ⟨hnβ, hcβ', e₃⟩ := h₃ _ (mem_insert_of_mem _ ⟨κ k, rfl⟩)
    rw [edist_lt_ofReal] at e₂ e₃
    have hmid : C.embedding (some (κ k)) ⟨s, hcα'.1⟩
        ((Kα.chart (κ k)).slice ⟨s, hnα⟩ (Kα.toCarrier (κ k) (qα (κ k)).1)) =
        C.embedding (some (κ k)) ⟨s, hcβ'.1⟩
          ((Kβ.chart (κ k)).slice ⟨s, hnβ⟩ (Kβ.toCarrier (κ k) (qβ (κ k)).1)) :=
      congrArg (C.embedding (some (κ k)) ⟨s, hcα'.1⟩) hst
    rw [dist_comm] at h₄ e₂
    rw [hmid] at e₂
    linarith [dist_triangle4 (C.embedding none ⟨s, hsC⟩ (Kα.lim.slice ⟨s, hsT.1⟩ p))
      (C.embedding none ⟨s, hsC⟩ (Kα.lim.slice ⟨s, hsT.1⟩ (qα (κ k)).1))
      (C.embedding (some (κ k)) ⟨s, hcβ'.1⟩
        ((Kβ.chart (κ k)).slice ⟨s, hnβ⟩ (Kβ.toCarrier (κ k) (qβ (κ k)).1)))
      (C.embedding none ⟨s, hsC⟩ (Kβ.lim.slice ⟨s, hsT.2⟩ (qβ (κ k)).1)),
      dist_triangle (C.embedding none ⟨s, hsC⟩ (Kα.lim.slice ⟨s, hsT.1⟩ p))
      (C.embedding none ⟨s, hsC⟩ (Kβ.lim.slice ⟨s, hsT.2⟩ (qβ (κ k)).1))
      (C.embedding none ⟨s, hsC⟩ (Kβ.lim.slice ⟨s, hsT.2⟩ q))]
  -- the limit chart lines agree at `s`, hence at `t`
  have hlim : Kα.lim.toSpaceTime (p, ⟨s, hsT.1⟩) = Kβ.lim.toSpaceTime (q, ⟨s, hsT.2⟩) :=
    (RegularChart.toSpaceTime_eq_iff_slice_eq _ _ hsT.1 hsT.2 _ _).2
      ((C.isometry_embedding none _).injective hy)
  exact RegularChart.toSpaceTime_eq_of_eq_of_mem_inter (hS.ordConnected_times none)
    (hS.regularPartsCompatible' none) hsT ⟨htα, htβ⟩ ⟨s, hTo hs⟩ hlim

end SmoothConvergence

end Bamler.MetricFlow

end
