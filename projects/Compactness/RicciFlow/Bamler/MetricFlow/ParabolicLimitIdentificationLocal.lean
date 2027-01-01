/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicStage
import RicciFlow.Bamler.MetricFlow.ConvergenceChartLocalIdentification
import RicciFlow.Bamler.MetricFlow.ConvergenceChartUniqueSetting
import RicciFlow.Bamler.MetricFlow.ConvergenceChartAtlas

/-!
# Claim 9.24.1 (a), (b) on a parabolic stage: the local steps

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 9.24,
Claim 9.24.1 (TeX `synthflow31-arxiv-2.tex` l.6244–6256). Lane B4ab, checkpoint B4ab-1: route
steps R0–R5 of the B4ab plan.

Throughout, `St` is a parabolic stage, `ns` a strictly increasing sequence, and the stage chart
line of `(σ, y)` along `ns` is `k ↦ ψ′_{ns k}(y, σ) = (St.chart (ns k))(St.toCarrier (ns k) y,
t_{sub (ns k)} + σ)`. "It converges within `𝔉` to `w`" is written in the universal form of B3's
clause (b): every sequence equal to the chart line where the chart time exists converges within
`C.reindex (Option.map (St.sub ∘ ns))` to `w` (journal Definition 6.10).

## Main results

- R0: `ParabolicStage.setting_comp`, `ParabolicStage.metric_tendsto_comp`,
  `ParabolicStage.tendsto_time_of_pointConvergesWithin` (the stage data along `ns`).
- R1: `exists_atlas_point`, `ParabolicStage.exists_atlas_point` (a member point at an interior
  chart time at every point of `R*` below a time of `I^∞`, along a further subsequence).
- R2: `ParabolicStage.local_identification` (B3 on the stage; clause (b) in nested form).
- R3: `pointConvergesWithin_reindex_map_map_iff`, `pointConvergesWithin_reindex_map_map`,
  `pointConvergesWithin_reindex_comp`, `ParabolicStage.pointConvergesWithin_comp`,
  `ParabolicStage.pointConvergesWithin_comp_of_reindex` (passing to further subsequences, and the
  one conversion of the nested form).
- R4: `ConvergenceChart.eq_of_pointConvergesWithin`, `eq_of_pointConvergesWithin_of_mem_smoothSet`,
  `pointConvergesWithin_unique_of_mem_smoothSet`, `ParabolicStage.eq_of_pointConvergesWithin`
  (pinning by B2; the chart representation of a within-limit).
- R5: `ConvergenceChart.pointConvergesWithin_chartLine` (moving a within-limit along a chart line
  of one member, with no further subsequence) and
  `ParabolicStage.pointConvergesWithin_of_survivesTo` (along a worldline segment in `R*` below a
  time of `I^∞`, by a chain of members).

## Labels

All declarations are helpers, label **P**. No definition (no D), no K.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence

open RicciFlow.Geometry

attribute [local instance] borelOf

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-! ## R3 (generic): the nested reindex and the single reindex -/

/-- Convergence within `C.reindex f` depends on `f` only through its values, for heterogeneously
equal families of points. -/
private theorem pointConvergesWithin_reindex_congr {f f' : Option ℕ → Option ℕ} (hf : f = f')
    {x : ∀ o, (P (f o)).flow.SpaceTime} {x' : ∀ o, (P (f' o)).flow.SpaceTime} (hx : HEq x x')
    (hc : (C.reindex f).PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) J) :
    (C.reindex f').PointConvergesWithin (fun o => (x' o).time) (fun o => (x' o).point) J := by
  subst hf
  cases hx
  exact hc

/-- The times of points converging within `𝔉` converge (journal Definition 6.10). -/
private theorem tendsto_time_of_pointConvergesWithin' {xInf : (P none).flow.SpaceTime}
    {ys : ∀ n, (P (some n)).flow.SpaceTime}
    (h : C.PointConvergesWithin (fun o => (extend xInf ys o).time)
      (fun o => (extend xInf ys o).point) J) :
    Tendsto (fun n => ((ys n).time : ℝ)) atTop (𝓝 (xInf.time : ℝ)) :=
  ((MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 h).1

/-- **Convergence within the double reindex is convergence within the single reindex** (R3):
along `Option.map σ` then `Option.map κ`, and along `Option.map (σ ∘ κ)`. The two index maps agree
on `none` and on every `some k` by reduction, but not definitionally as functions. -/
theorem pointConvergesWithin_reindex_map_map_iff {σ κ : ℕ → ℕ}
    (xInf : (P none).flow.SpaceTime) (ys : ∀ k, (P (some (σ (κ k)))).flow.SpaceTime) :
    ((C.reindex (Option.map σ)).reindex (Option.map κ)).PointConvergesWithin
      (fun o => (extend (P := fun o => P ((o.map κ).map σ)) xInf ys o).time)
      (fun o => (extend (P := fun o => P ((o.map κ).map σ)) xInf ys o).point) J ↔
    (C.reindex (Option.map (σ ∘ κ))).PointConvergesWithin
      (fun o => (extend (P := fun o => P (o.map (σ ∘ κ))) xInf ys o).time)
      (fun o => (extend (P := fun o => P (o.map (σ ∘ κ))) xInf ys o).point) J := by
  have hf : (fun o : Option ℕ => (o.map κ).map σ) = Option.map (σ ∘ κ) :=
    funext fun o => Option.map_map σ κ o
  have hx : HEq (extend (P := fun o => P ((o.map κ).map σ)) xInf ys)
      (extend (P := fun o => P (o.map (σ ∘ κ))) xInf ys) := by
    refine Function.hfunext rfl fun o o' ho => ?_
    cases ho
    cases o <;> rfl
  exact ⟨pointConvergesWithin_reindex_congr hf hx,
    pointConvergesWithin_reindex_congr hf.symm hx.symm⟩

/-- **The nested reindex converted once** (R3, R-B3 A2): convergence within
`(C.reindex (Option.map σ)).reindex (Option.map κ)` gives convergence within
`C.reindex (Option.map (σ ∘ κ))`. -/
theorem pointConvergesWithin_reindex_map_map {σ κ : ℕ → ℕ}
    (xInf : (P none).flow.SpaceTime) (ys : ∀ k, (P (some (σ (κ k)))).flow.SpaceTime)
    (h : ((C.reindex (Option.map σ)).reindex (Option.map κ)).PointConvergesWithin
      (fun o => (extend (P := fun o => P ((o.map κ).map σ)) xInf ys o).time)
      (fun o => (extend (P := fun o => P ((o.map κ).map σ)) xInf ys o).point) J) :
    (C.reindex (Option.map (σ ∘ κ))).PointConvergesWithin
      (fun o => (extend (P := fun o => P (o.map (σ ∘ κ))) xInf ys o).time)
      (fun o => (extend (P := fun o => P (o.map (σ ∘ κ))) xInf ys o).point) J :=
  (pointConvergesWithin_reindex_map_map_iff xInf ys).1 h

/-- **Convergence within a reindex passes to further subsequences** (R3), in the flat form: from
`C.reindex (Option.map σ)` to `C.reindex (Option.map (σ ∘ κ))`. -/
theorem pointConvergesWithin_reindex_comp {σ κ : ℕ → ℕ} (hκ : StrictMono κ)
    {xInf : (P none).flow.SpaceTime} {ys : ∀ k, (P (some (σ k))).flow.SpaceTime}
    (h : (C.reindex (Option.map σ)).PointConvergesWithin
      (fun o => (extend (P := fun o => P (o.map σ)) xInf ys o).time)
      (fun o => (extend (P := fun o => P (o.map σ)) xInf ys o).point) J) :
    (C.reindex (Option.map (σ ∘ κ))).PointConvergesWithin
      (fun o => (extend (P := fun o => P (o.map (σ ∘ κ))) xInf (fun k => ys (κ k)) o).time)
      (fun o => (extend (P := fun o => P (o.map (σ ∘ κ))) xInf (fun k => ys (κ k)) o).point)
      J :=
  pointConvergesWithin_reindex_map_map xInf _
    ((pointConvergesWithin_congr (extend_comp (P := fun o => P (o.map σ)) κ xInf ys) J).mp
      (h.comp_strictMono hκ))

/-! ## R1: a member point at an interior chart time -/

/-- **A member point at an interior chart time** (R1; R-B3 A1). Along a further subsequence
`σ ∘ ns` of any `σ`, every point of `R*` below a time of `I^∞` is `K.lim(p, t)` for an atlas member
`K` along `σ ∘ ns` and a chart time `t` interior to the chart times. From
`thm921_atlas_of_setting_isOpen`. -/
theorem exists_atlas_point {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ x ∈ smoothSet C J hI hIn hcompat,
      (∃ s ∈ I none, (x.time : ℝ) < s) →
      ∃ K : ConvergenceChart (fun o => P (o.map (σ ∘ ns))) (C.reindex (Option.map (σ ∘ ns))) J,
        ∃ p : K.lim.Carrier, ∃ t : K.lim.times,
          K.lim.toSpaceTime (p, t) = x ∧ (t : ℝ) ∈ interior K.lim.times := by
  obtain ⟨ns, hns, ι, -, K, hU, -, -, -, -, hopen⟩ :=
    thm921_atlas_of_setting_isOpen hS hI hIn hcompat σ hσ
  refine ⟨ns, hns, fun x hx hlt => ?_⟩
  have hx' : x ∈ ⋃ α, range (K α).lim.toSpaceTime := hU ▸ ⟨hx, hlt⟩
  obtain ⟨α, ⟨p, t⟩, hpt⟩ := mem_iUnion.1 hx'
  exact ⟨K α, p, t, hpt, (hopen α).interior_eq.symm ▸ t.2⟩

/-! ## R4 (generic): pinning by B2 -/

/-- **Within-limits through two members agree** (R4, B2 pinning). If `x_n → Kα.lim(p, t)` and
`x_n → Kβ.lim(q, t')` within `𝔉`, at chart times interior to the chart times, then the two limit
points are equal. The times agree since the times of `x_n` converge to both; the overlap of the
chart times is then nontrivial, and `within_limit_unique_of_setting` applies. -/
theorem ConvergenceChart.eq_of_pointConvergesWithin {H : ℝ≥0} (hS : Setting P C J H)
    (Kα Kβ : ConvergenceChart P C J) {p : Kα.lim.Carrier} {q : Kβ.lim.Carrier}
    {t : Kα.lim.times} {t' : Kβ.lim.times} (ht : (t : ℝ) ∈ interior Kα.lim.times)
    (ht' : (t' : ℝ) ∈ interior Kβ.lim.times) {xs : ∀ n, (P (some n)).flow.SpaceTime}
    (hα : C.PointConvergesWithin (fun o => (extend (Kα.lim.toSpaceTime (p, t)) xs o).time)
      (fun o => (extend (Kα.lim.toSpaceTime (p, t)) xs o).point) J)
    (hβ : C.PointConvergesWithin (fun o => (extend (Kβ.lim.toSpaceTime (q, t')) xs o).time)
      (fun o => (extend (Kβ.lim.toSpaceTime (q, t')) xs o).point) J) :
    Kα.lim.toSpaceTime (p, t) = Kβ.lim.toSpaceTime (q, t') := by
  obtain ⟨t', ht'm⟩ := t'
  obtain rfl : (t : ℝ) = t' :=
    tendsto_nhds_unique (tendsto_time_of_pointConvergesWithin' hα)
      (tendsto_time_of_pointConvergesWithin' hβ)
  have hi : (t : ℝ) ∈ interior (Kα.lim.times ∩ Kβ.lim.times) := by
    rw [interior_inter]
    exact ⟨ht, ht'⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hi)
  have hnt : (Kα.lim.times ∩ Kβ.lim.times).Nontrivial := by
    refine ⟨t, hball (Metric.mem_ball_self hε), t + ε / 2, hball ?_,
      (by linarith : (t : ℝ) < t + ε / 2).ne⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact ConvergenceChart.within_limit_unique_of_setting hS Kα Kβ p q t t.2 ht'm hnt xs hα hβ

/-- **A within-limit in `R*` is the member point** (R4, B2 pinning). Along a strictly increasing
`σ`, if `y_k → w` and `y_k → K.lim(q, t)` within `𝔉`, with `w ∈ R*` and `t` interior to the chart
times of a member `K` along `σ`, then `w = K.lim(q, t)`. The time of `w` is `t`, so `w` lies below
a time of `I^∞` and is a member point along a further subsequence (R1); B2 there. -/
theorem eq_of_pointConvergesWithin_of_mem_smoothSet {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => P (o.map σ)) (C.reindex (Option.map σ)) J)
    {q : K.lim.Carrier} {t : K.lim.times} (ht : (t : ℝ) ∈ interior K.lim.times)
    {w : (P none).flow.SpaceTime} (hw : w ∈ smoothSet C J hI hIn hcompat)
    {ys : ∀ k, (P (some (σ k))).flow.SpaceTime}
    (h : (C.reindex (Option.map σ)).PointConvergesWithin
      (fun o => (extend (P := fun o => P (o.map σ)) w ys o).time)
      (fun o => (extend (P := fun o => P (o.map σ)) w ys o).point) J)
    (hK : (C.reindex (Option.map σ)).PointConvergesWithin
      (fun o => (extend (P := fun o => P (o.map σ)) (K.lim.toSpaceTime (q, t)) ys o).time)
      (fun o => (extend (P := fun o => P (o.map σ)) (K.lim.toSpaceTime (q, t)) ys o).point) J) :
    w = K.lim.toSpaceTime (q, t) := by
  have h₁ : Tendsto (fun n => ((ys n).time : ℝ)) atTop (𝓝 (w.time : ℝ)) :=
    tendsto_time_of_pointConvergesWithin' h
  have h₂ : Tendsto (fun n => ((ys n).time : ℝ)) atTop (𝓝 (t : ℝ)) :=
    tendsto_time_of_pointConvergesWithin' hK
  have htw : (w.time : ℝ) = t := tendsto_nhds_unique h₁ h₂
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 ht)
  have hmem : (t : ℝ) + ε / 2 ∈ K.lim.times := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith)
  obtain ⟨ns₂, hns₂, hat⟩ := exists_atlas_point hS hI hIn hcompat hσ
  obtain ⟨Kw, pw, tw, hpw, htw'⟩ := hat w hw
    ⟨_, (P none).subset (K.lim.times_subset hmem), by rw [htw]; linarith⟩
  subst hpw
  exact ConvergenceChart.eq_of_pointConvergesWithin (hS.comp_strictMono (hσ.comp hns₂)) Kw
    (K.comp hns₂).ofMapMap htw' ht (pointConvergesWithin_reindex_comp hns₂ h)
    (pointConvergesWithin_reindex_comp hns₂ hK)

/-- **Within-limits in `R*` below a time of `I^∞` are unique** (R4, B2 pinning). Along a strictly
increasing `σ`, if `y_k → w` and `y_k → w′` within `𝔉`, with `w, w′ ∈ R*` and `w` below a time
of `I^∞`, then `w = w′`. -/
theorem pointConvergesWithin_unique_of_mem_smoothSet {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    {w w' : (P none).flow.SpaceTime} (hw : w ∈ smoothSet C J hI hIn hcompat)
    (hw' : w' ∈ smoothSet C J hI hIn hcompat) (htop : ∃ s ∈ I none, (w.time : ℝ) < s)
    {ys : ∀ k, (P (some (σ k))).flow.SpaceTime}
    (h : (C.reindex (Option.map σ)).PointConvergesWithin
      (fun o => (extend (P := fun o => P (o.map σ)) w ys o).time)
      (fun o => (extend (P := fun o => P (o.map σ)) w ys o).point) J)
    (h' : (C.reindex (Option.map σ)).PointConvergesWithin
      (fun o => (extend (P := fun o => P (o.map σ)) w' ys o).time)
      (fun o => (extend (P := fun o => P (o.map σ)) w' ys o).point) J) :
    w = w' := by
  obtain ⟨ns₂, hns₂, hat⟩ := exists_atlas_point hS hI hIn hcompat hσ
  obtain ⟨K, p, t, hpt, ht⟩ := hat w hw htop
  subst hpt
  exact (eq_of_pointConvergesWithin_of_mem_smoothSet hS hI hIn hcompat (hσ.comp hns₂) K ht hw'
    (pointConvergesWithin_reindex_comp hns₂ h') (pointConvergesWithin_reindex_comp hns₂ h)).symm

/-! ## R5 (generic): along a chart line of one member -/

/-- **Within-limits move along a chart line of one member, with no further subsequence** (R5).
Let `K` be a member and `(chart' k, ι' k)` a second family of stage charts with offsets `τ k → τ∞`
whose chart times contain `τ k + [a, b]`. If the chart line of `y` converges within `𝔉` to
`K.lim(p, τ∞ + σ₁)` at a window time `σ₁`, it converges to `K.lim(p, τ∞ + σ₂)` at every window
time `σ₂`, provided both limit times are interior to the chart times of `K`. Route:
`K.convergesIff_self` (⇒) gives coordinates `(q_k, τ_k + σ₁) → (p, τ∞ + σ₁)`; the chart lines of
`K.chart k` and `chart' k` meet at `τ_k + σ₁`, so they agree at `τ_k + σ₂`
(`RegularChart.toSpaceTime_eq_of_eq_of_mem_inter`); then `K.convergesIff_self` (⇐) with
`(q_k, τ_k + σ₂) → (p, τ∞ + σ₂)`. -/
theorem ConvergenceChart.pointConvergesWithin_chartLine {H : ℝ≥0} (hS : Setting P C J H)
    (K : ConvergenceChart P C J) {Q : Type w} (τ : ℕ → ℝ) {τInf : ℝ}
    (hτ : Tendsto τ atTop (𝓝 τInf)) (chart' : ∀ k, (P (some k)).flow.RegularChart)
    (ι' : ∀ k, Q → (chart' k).Carrier) {a b : ℝ}
    (htimes : ∀ k, ∀ σ ∈ Icc a b, τ k + σ ∈ (chart' k).times)
    (y : Q) (p : K.lim.Carrier) {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ∈ Ioo a b) (hσ₂ : σ₂ ∈ Ioo a b)
    (h₁int : τInf + σ₁ ∈ interior K.lim.times) (h₂int : τInf + σ₂ ∈ interior K.lim.times)
    (h₁ : ∀ ys : ∀ k, (P (some k)).flow.SpaceTime,
      (∀ k (h : τ k + σ₁ ∈ (chart' k).times), ys k = (chart' k).toSpaceTime (ι' k y, ⟨_, h⟩)) →
      C.PointConvergesWithin
        (fun o => (extend (K.lim.toSpaceTime (p, ⟨_, interior_subset h₁int⟩)) ys o).time)
        (fun o => (extend (K.lim.toSpaceTime (p, ⟨_, interior_subset h₁int⟩)) ys o).point) J) :
    ∀ ys : ∀ k, (P (some k)).flow.SpaceTime,
      (∀ k (h : τ k + σ₂ ∈ (chart' k).times), ys k = (chart' k).toSpaceTime (ι' k y, ⟨_, h⟩)) →
      C.PointConvergesWithin
        (fun o => (extend (K.lim.toSpaceTime (p, ⟨_, interior_subset h₂int⟩)) ys o).time)
        (fun o => (extend (K.lim.toSpaceTime (p, ⟨_, interior_subset h₂int⟩)) ys o).point) J := by
  intro ys hys
  obtain rfl : ys = fun k => (chart' k).toSpaceTime
      (ι' k y, ⟨_, htimes k σ₂ (Ioo_subset_Icc_self hσ₂)⟩) := funext fun k => hys k _
  obtain ⟨q, hqev, hq⟩ := (K.convergesIff_self p ⟨_, interior_subset h₁int⟩ _).1
    (h₁ (fun k => (chart' k).toSpaceTime (ι' k y, ⟨_, htimes k σ₁ (Ioo_subset_Icc_self hσ₁)⟩))
      fun _ _ => rfl)
  refine (K.convergesIff_self p ⟨_, interior_subset h₂int⟩ _).2 ⟨fun n => ((q n).1, τ n + σ₂),
    ?_, ((continuous_fst.tendsto _).comp hq).prodMk_nhds (hτ.add_const σ₂)⟩
  filter_upwards [hqev, K.eventually_embedding,
    (hτ.add_const σ₁).eventually (isOpen_interior.mem_nhds h₁int),
    (hτ.add_const σ₂).eventually (isOpen_interior.mem_nhds h₂int)] with n hn hemb hi1 hi2
  obtain ⟨hn1, -, e1⟩ := hn
  obtain ⟨hsub, -, -⟩ := hemb
  have htn : (q n).2 = τ n + σ₁ := by
    simpa only [RegularChart.toSpaceTime_time] using
      congrArg (fun z : (P (some n)).flow.SpaceTime => (z.time : ℝ)) e1
  have hb1 : τ n + σ₁ ∈ (K.chart n).times := htn ▸ hn1
  have e1' : (K.chart n).toSpaceTime (K.toCarrier n (q n).1, ⟨_, hb1⟩) =
      (chart' n).toSpaceTime (ι' n y, ⟨_, htimes n σ₁ (Ioo_subset_Icc_self hσ₁)⟩) :=
    (congrArg (fun u : (K.chart n).times => (K.chart n).toSpaceTime (K.toCarrier n (q n).1, u))
      (Subtype.ext htn.symm)).trans e1
  have hOT : Ioo (τ n + a) (τ n + b) ⊆ (chart' n).times := fun s hs => by
    simpa using htimes n (s - τ n) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hne : (interior ((K.chart n).times ∩ (chart' n).times)).Nonempty := by
    refine ⟨τ n + σ₁, ?_⟩
    rw [interior_inter]
    exact ⟨interior_mono hsub hi1, interior_maximal hOT isOpen_Ioo
      ⟨by linarith [hσ₁.1], by linarith [hσ₁.2]⟩⟩
  exact ⟨hsub (interior_subset hi2), interior_subset hi2,
    RegularChart.toSpaceTime_eq_of_eq_of_mem_inter (hS.ordConnected_times (some n))
      (hS.regularPartsCompatible' (some n)) ⟨hb1, htimes n σ₁ (Ioo_subset_Icc_self hσ₁)⟩
      ⟨hsub (interior_subset hi2), htimes n σ₂ (Ioo_subset_Icc_self hσ₂)⟩ hne e1'⟩

/-! ## The stage -/

section Stage

variable {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
  {D Tm Tp a b r : ℝ}

/-! ### R0: the stage data along `ns` -/

/-- **The `Setting` along the stage subsequence** (R0): `Setting.comp_strictMono` along
`St.sub ∘ ns`. It restates the fields `sub` and `strictMono_sub` of `ParabolicStage.reindex`
(`ParabolicStagePredicate.lean`): its statement is that of
`hS.comp_strictMono (St.reindex ns hns).strictMono_sub`, as `(St.reindex ns hns).sub` is
definitionally `St.sub ∘ ns`. -/
theorem ParabolicStage.setting_comp {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {ns : ℕ → ℕ} (hns : StrictMono ns) :
    Setting (fun o => P (o.map (St.sub ∘ ns))) (C.reindex (Option.map (St.sub ∘ ns))) J H :=
  hS.comp_strictMono (St.strictMono_sub.comp hns)

/-- **The stage metric clause along `ns`** (R0; R-B3's `stage_hmetric`): B3's `hmetric` for the
stage charts along any strictly increasing `ns`. It restates the field `metric_tendsto` of
`ParabolicStage.reindex` (`ParabolicStagePredicate.lean`): it is definitionally
`(St.reindex ns hns).metric_tendsto`. -/
theorem ParabolicStage.metric_tendsto_comp (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r)
    {ns : ℕ → ℕ} (hns : StrictMono ns) :
    ∀ L : Set St.domain, IsCompact L → ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ σ ∈ Icc a b, metricDerivNormSupOn L j
        (localPullMetric ((St.chart (ns k)).metric (((xs (St.sub (ns k))).time : ℝ) + σ))
          (St.toCarrier (ns k)) (St.isLocalDiffeomorph (ns k))) (St.limit σ) (St.limit σ) < ε :=
  fun L hL j ε hε => hns.tendsto_atTop.eventually (St.metric_tendsto L hL j ε hε)

/-- **The base times converge** (R0): if the chart line of `(σ₀, y₀)` along `ns` converges within
`𝔉` to a point `w` of time `τ∞ + σ₀`, then `t_{sub (ns k)} → τ∞`. -/
theorem ParabolicStage.tendsto_time_of_pointConvergesWithin
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {ns : ℕ → ℕ} {σ₀ τInf : ℝ}
    (hσ₀ : σ₀ ∈ Icc a b) {y₀ : St.domain} {w : (P none).flow.SpaceTime}
    (hw : (w.time : ℝ) = τInf + σ₀)
    (hconv : ∀ ys : ∀ k, (P (some (St.sub (ns k)))).flow.SpaceTime,
      (∀ k (h : ((xs (St.sub (ns k))).time : ℝ) + σ₀ ∈ (St.chart (ns k)).times),
        ys k = (St.chart (ns k)).toSpaceTime (St.toCarrier (ns k) y₀, ⟨_, h⟩)) →
      (C.reindex (Option.map (St.sub ∘ ns))).PointConvergesWithin
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns))) w ys o).time)
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns))) w ys o).point) J) :
    Tendsto (fun k => ((xs (St.sub (ns k))).time : ℝ)) atTop (𝓝 τInf) := by
  have h : Tendsto (fun k => ((xs (St.sub (ns k))).time : ℝ) + σ₀) atTop (𝓝 (τInf + σ₀)) := by
    rw [← hw]
    exact tendsto_time_of_pointConvergesWithin' (hconv (fun k => (St.chart (ns k)).toSpaceTime
      (St.toCarrier (ns k) y₀, ⟨_, St.times_mem (ns k) σ₀ hσ₀⟩)) fun _ _ => rfl)
  simpa using h.sub_const σ₀

/-! ### R1 on the stage -/

/-- **A member point at an interior chart time, on the stage** (R1): `exists_atlas_point` along
`St.sub ∘ ns`, with the members over the flat family `fun o => P (o.map (St.sub ∘ ns ∘ ns₂))`. -/
theorem ParabolicStage.exists_atlas_point {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {ns : ℕ → ℕ} (hns : StrictMono ns) :
    ∃ ns₂ : ℕ → ℕ, StrictMono ns₂ ∧ ∀ x ∈ smoothSet C J hI hIn hcompat,
      (∃ s ∈ I none, (x.time : ℝ) < s) →
      ∃ K : ConvergenceChart (fun o => P (o.map (St.sub ∘ ns ∘ ns₂)))
          (C.reindex (Option.map (St.sub ∘ ns ∘ ns₂))) J,
        ∃ p : K.lim.Carrier, ∃ t : K.lim.times,
          K.lim.toSpaceTime (p, t) = x ∧ (t : ℝ) ∈ interior K.lim.times :=
  SmoothConvergence.exists_atlas_point hS hI hIn hcompat (St.strictMono_sub.comp hns)

/-! ### R3 on the stage: further subsequences -/

/-- **Convergence of a stage chart line passes to further subsequences** (R3), in the flat form:
from `ns` to `ns ∘ κ`. -/
theorem ParabolicStage.pointConvergesWithin_comp
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {ns κ : ℕ → ℕ} (hκ : StrictMono κ)
    {σ : ℝ} (hσ : σ ∈ Icc a b) {y : St.domain} {w : (P none).flow.SpaceTime}
    (h : ∀ ys : ∀ k, (P (some (St.sub (ns k)))).flow.SpaceTime,
      (∀ k (h : ((xs (St.sub (ns k))).time : ℝ) + σ ∈ (St.chart (ns k)).times),
        ys k = (St.chart (ns k)).toSpaceTime (St.toCarrier (ns k) y, ⟨_, h⟩)) →
      (C.reindex (Option.map (St.sub ∘ ns))).PointConvergesWithin
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns))) w ys o).time)
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns))) w ys o).point) J) :
    ∀ ys : ∀ k, (P (some (St.sub (ns (κ k))))).flow.SpaceTime,
      (∀ k (h : ((xs (St.sub (ns (κ k)))).time : ℝ) + σ ∈ (St.chart (ns (κ k))).times),
        ys k = (St.chart (ns (κ k))).toSpaceTime (St.toCarrier (ns (κ k)) y, ⟨_, h⟩)) →
      (C.reindex (Option.map (St.sub ∘ ns ∘ κ))).PointConvergesWithin
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns ∘ κ))) w ys o).time)
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns ∘ κ))) w ys o).point) J := by
  intro ys hys
  obtain rfl : ys = fun k => (St.chart (ns (κ k))).toSpaceTime
      (St.toCarrier (ns (κ k)) y, ⟨_, St.times_mem (ns (κ k)) σ hσ⟩) := funext fun k => hys k _
  exact pointConvergesWithin_reindex_comp hκ (h (fun k => (St.chart (ns k)).toSpaceTime
    (St.toCarrier (ns k) y, ⟨_, St.times_mem (ns k) σ hσ⟩)) fun _ _ => rfl)

/-- **The nested form of B3's clause (b), converted once** (R3, R-B3 A2): convergence of the stage
chart line along `κ` within `(C.reindex (Option.map (St.sub ∘ ns))).reindex (Option.map κ)` is
convergence within `C.reindex (Option.map (St.sub ∘ ns ∘ κ))`, in the universal form along
`ns ∘ κ`. With the member `(K.comp hκ).ofMapMap` it is the `hbase` of the next application of
`ParabolicStage.local_identification` along `ns ∘ κ` (the continuation). -/
theorem ParabolicStage.pointConvergesWithin_comp_of_reindex
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {ns κ : ℕ → ℕ}
    {σ : ℝ} (hσ : σ ∈ Icc a b) {y : St.domain} {w : (P none).flow.SpaceTime}
    (h : ∀ ys : ∀ k, (P (some (St.sub (ns k)))).flow.SpaceTime,
      (∀ k (h : ((xs (St.sub (ns k))).time : ℝ) + σ ∈ (St.chart (ns k)).times),
        ys k = (St.chart (ns k)).toSpaceTime (St.toCarrier (ns k) y, ⟨_, h⟩)) →
      ((C.reindex (Option.map (St.sub ∘ ns))).reindex (Option.map κ)).PointConvergesWithin
        (fun o => (extend (P := fun o => P ((o.map κ).map (St.sub ∘ ns))) w
          (fun k => ys (κ k)) o).time)
        (fun o => (extend (P := fun o => P ((o.map κ).map (St.sub ∘ ns))) w
          (fun k => ys (κ k)) o).point) J) :
    ∀ ys : ∀ k, (P (some (St.sub (ns (κ k))))).flow.SpaceTime,
      (∀ k (h : ((xs (St.sub (ns (κ k)))).time : ℝ) + σ ∈ (St.chart (ns (κ k))).times),
        ys k = (St.chart (ns (κ k))).toSpaceTime (St.toCarrier (ns (κ k)) y, ⟨_, h⟩)) →
      (C.reindex (Option.map (St.sub ∘ ns ∘ κ))).PointConvergesWithin
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns ∘ κ))) w ys o).time)
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns ∘ κ))) w ys o).point) J := by
  intro ys hys
  obtain rfl : ys = fun k => (St.chart (ns (κ k))).toSpaceTime
      (St.toCarrier (ns (κ k)) y, ⟨_, St.times_mem (ns (κ k)) σ hσ⟩) := funext fun k => hys k _
  exact pointConvergesWithin_reindex_map_map w _ (h (fun k => (St.chart (ns k)).toSpaceTime
    (St.toCarrier (ns k) y, ⟨_, St.times_mem (ns k) σ hσ⟩)) fun _ _ => rfl)

/-! ### R2: B3 on the stage -/

/-- **B3 on a parabolic stage** (R2; R-B1R A5, R-B3 A1). Let `K` be a member along `St.sub ∘ ns`
and `K.lim(p₀, t₀) = w` with `t₀` interior to the chart times, and let the chart line of
`(σ₀, y₀)`, `σ₀ ∈ (a, b)`, converge within `𝔉` to `w`, of time `τ∞ + σ₀`. Then
`ConvergenceChart.local_identification` applies with the stage data along `ns`: along a further
subsequence `κ` there are `W ∋ y₀`, `δ > 0` and a smooth injective isometry `χ : W → K.lim` with
`χ y₀ = p₀`, (b) the stage chart lines of `W` converge along `κ` to `K.lim ∘ χ`, in the nested form
of the reindex (R-B3 A2; `ParabolicStage.pointConvergesWithin_comp_of_reindex` converts it), and
(a) every locally uniform limit of the stage densities along `ns` is `v^∞ ∘ K.lim ∘ χ`. -/
theorem ParabolicStage.local_identification {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {ns : ℕ → ℕ} (hns : StrictMono ns)
    (K : ConvergenceChart (fun o => P (o.map (St.sub ∘ ns)))
      (C.reindex (Option.map (St.sub ∘ ns))) J)
    (y₀ : St.domain) (p₀ : K.lim.Carrier) (t₀ : K.lim.times)
    (hint : (t₀ : ℝ) ∈ interior K.lim.times) {σ₀ τInf : ℝ} (hσ₀ : σ₀ ∈ Ioo a b)
    {w : (P none).flow.SpaceTime} (hpw : K.lim.toSpaceTime (p₀, t₀) = w)
    (hw : (w.time : ℝ) = τInf + σ₀)
    (hbase : ∀ ys : ∀ k, (P (some (St.sub (ns k)))).flow.SpaceTime,
      (∀ k (h : ((xs (St.sub (ns k))).time : ℝ) + σ₀ ∈ (St.chart (ns k)).times),
        ys k = (St.chart (ns k)).toSpaceTime (St.toCarrier (ns k) y₀, ⟨_, h⟩)) →
      (C.reindex (Option.map (St.sub ∘ ns))).PointConvergesWithin
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns))) w ys o).time)
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns))) w ys o).point) J) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ W : Set St.domain, IsOpen W ∧ y₀ ∈ W ∧ ∃ δ : ℝ, 0 < δ ∧
      Ioo (σ₀ - δ) (σ₀ + δ) ⊆ Ioo a b ∧
      (∀ σ ∈ Ioo (σ₀ - δ) (σ₀ + δ), τInf + σ ∈ interior K.lim.times) ∧
      ∃ χ : St.domain → K.lim.Carrier, χ y₀ = p₀ ∧
        ContMDiffOn (𝓡 St.dim) (𝓡 K.lim.dim) ∞ χ W ∧ InjOn χ W ∧
        -- `χ` is isometric at every time of the window
        (∀ σ ∈ Ioo (σ₀ - δ) (σ₀ + δ), ∀ y ∈ W, ∀ e₁ e₂ : TangentSpace (𝓡 St.dim) y,
          (K.lim.metric (τInf + σ)).inner (χ y) (mfderiv (𝓡 St.dim) (𝓡 K.lim.dim) χ y e₁)
              (mfderiv (𝓡 St.dim) (𝓡 K.lim.dim) χ y e₂) = (St.limit σ).inner y e₁ e₂) ∧
        -- Claim 9.24.1(b), locally, along `κ`, nested
        (∀ y ∈ W, ∀ σ ∈ Ioo (σ₀ - δ) (σ₀ + δ), ∀ hσ : τInf + σ ∈ K.lim.times,
          ∀ ys : ∀ k, (P (some (St.sub (ns k)))).flow.SpaceTime,
          (∀ k (h : ((xs (St.sub (ns k))).time : ℝ) + σ ∈ (St.chart (ns k)).times),
            ys k = (St.chart (ns k)).toSpaceTime (St.toCarrier (ns k) y, ⟨_, h⟩)) →
          ((C.reindex (Option.map (St.sub ∘ ns))).reindex (Option.map κ)).PointConvergesWithin
            (fun o => (extend (P := fun o => P ((o.map κ).map (St.sub ∘ ns)))
              (K.lim.toSpaceTime (χ y, ⟨_, hσ⟩)) (fun k => ys (κ k)) o).time)
            (fun o => (extend (P := fun o => P ((o.map κ).map (St.sub ∘ ns)))
              (K.lim.toSpaceTime (χ y, ⟨_, hσ⟩)) (fun k => ys (κ k)) o).point) J) ∧
        -- Claim 9.24.1(a), locally: `v′ = v^∞ ∘ K.lim ∘ χ` (canonical densities)
        (∀ v' : ℝ × St.domain → ℝ,
          TendstoLocallyUniformlyOn (fun k z => pullFun (St.chart (ns k)) (St.toCarrier (ns k))
              (nonterminalDensity (hI (some (St.sub (ns k)))) (P (some (St.sub (ns k)))).conjugate)
              (((xs (St.sub (ns k))).time : ℝ) + z.1, z.2)) v' atTop (Ioo a b ×ˢ univ) →
          ∀ y ∈ W, ∀ σ ∈ Ioo (σ₀ - δ) (σ₀ + δ), ∀ hσ : τInf + σ ∈ K.lim.times,
            v' (σ, y) = nonterminalDensity (hI none) (P none).conjugate
              (K.lim.toSpaceTime (χ y, ⟨_, hσ⟩))) := by
  have hσ₀I : σ₀ ∈ Icc a b := Ioo_subset_Icc_self hσ₀
  have ht₀ : (t₀ : ℝ) = τInf + σ₀ := by
    rw [← hw, ← hpw]
    rfl
  have hint' : τInf + σ₀ ∈ interior K.lim.times := ht₀ ▸ hint
  have hpw' : K.lim.toSpaceTime (p₀, ⟨τInf + σ₀, interior_subset hint'⟩) = w :=
    (congrArg (fun u => K.lim.toSpaceTime (p₀, u)) (Subtype.ext ht₀.symm)).trans hpw
  have hbase' := hbase (fun k => (St.chart (ns k)).toSpaceTime
    (St.toCarrier (ns k) y₀, ⟨_, St.times_mem (ns k) σ₀ hσ₀I⟩)) fun _ _ => rfl
  rw [← hpw'] at hbase'
  obtain ⟨κ, hκ, W, hWo, hy₀W, δ, hδ, hδab, hδint, χ, hχ0, hχs, hχi, hiso, hb, ha⟩ :=
    K.local_identification (St.setting_comp hS hns) St.limit
      (fun k => ((xs (St.sub (ns k))).time : ℝ)) τInf
      (St.tendsto_time_of_pointConvergesWithin hσ₀I hw hbase) (fun k => St.chart (ns k))
      (fun k => St.toCarrier (ns k)) (fun k => St.times_mem (ns k)) (fun k => St.injective (ns k))
      (fun k => St.isLocalDiffeomorph (ns k)) (St.metric_tendsto_comp hns) y₀ p₀ σ₀ hσ₀ hint'
      ⟨_, fun _ _ => rfl, hbase'⟩
  exact ⟨κ, hκ, W, hWo, hy₀W, δ, hδ, hδab, hδint, χ, hχ0, hχs, hχi, hiso, hb, ha⟩

/-! ### R4 on the stage: the chart representation -/

/-- **The chart representation of a within-limit** (R4, B2 pinning). If the chart line of
`(σ, y)` converges within `𝔉` along `ns` to `w ∈ R*`, and along a further `κ` (in the nested form
of B3's clause (b)) to `K.lim(p, t)` for a member `K` along `St.sub ∘ ns` and `t` interior to its
chart times, then `w = K.lim(p, t)`. With R2 this is `K.lim ∘ χ = X` on `W`. -/
theorem ParabolicStage.eq_of_pointConvergesWithin {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {ns : ℕ → ℕ} (hns : StrictMono ns)
    (K : ConvergenceChart (fun o => P (o.map (St.sub ∘ ns)))
      (C.reindex (Option.map (St.sub ∘ ns))) J)
    {κ : ℕ → ℕ} (hκ : StrictMono κ) {σ : ℝ} (hσ : σ ∈ Icc a b) {y : St.domain}
    {p : K.lim.Carrier} {t : K.lim.times} (ht : (t : ℝ) ∈ interior K.lim.times)
    {w : (P none).flow.SpaceTime} (hw : w ∈ smoothSet C J hI hIn hcompat)
    (hconv : ∀ ys : ∀ k, (P (some (St.sub (ns k)))).flow.SpaceTime,
      (∀ k (h : ((xs (St.sub (ns k))).time : ℝ) + σ ∈ (St.chart (ns k)).times),
        ys k = (St.chart (ns k)).toSpaceTime (St.toCarrier (ns k) y, ⟨_, h⟩)) →
      (C.reindex (Option.map (St.sub ∘ ns))).PointConvergesWithin
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns))) w ys o).time)
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns))) w ys o).point) J)
    (hK : ∀ ys : ∀ k, (P (some (St.sub (ns k)))).flow.SpaceTime,
      (∀ k (h : ((xs (St.sub (ns k))).time : ℝ) + σ ∈ (St.chart (ns k)).times),
        ys k = (St.chart (ns k)).toSpaceTime (St.toCarrier (ns k) y, ⟨_, h⟩)) →
      ((C.reindex (Option.map (St.sub ∘ ns))).reindex (Option.map κ)).PointConvergesWithin
        (fun o => (extend (P := fun o => P ((o.map κ).map (St.sub ∘ ns)))
          (K.lim.toSpaceTime (p, t)) (fun k => ys (κ k)) o).time)
        (fun o => (extend (P := fun o => P ((o.map κ).map (St.sub ∘ ns)))
          (K.lim.toSpaceTime (p, t)) (fun k => ys (κ k)) o).point) J) :
    w = K.lim.toSpaceTime (p, t) := by
  have hc := St.pointConvergesWithin_comp hκ hσ hconv
  have hK' := St.pointConvergesWithin_comp_of_reindex hσ hK
  exact eq_of_pointConvergesWithin_of_mem_smoothSet hS hI hIn hcompat
    ((St.strictMono_sub.comp hns).comp hκ) (K.comp hκ).ofMapMap ht hw
    (hc (fun k => (St.chart (ns (κ k))).toSpaceTime
      (St.toCarrier (ns (κ k)) y, ⟨_, St.times_mem (ns (κ k)) σ hσ⟩)) fun _ _ => rfl)
    (hK' (fun k => (St.chart (ns (κ k))).toSpaceTime
      (St.toCarrier (ns (κ k)) y, ⟨_, St.times_mem (ns (κ k)) σ hσ⟩)) fun _ _ => rfl)

/-! ### R5 on the stage: along a worldline segment -/

/-- A predicate that is locally constant on a preconnected set of reals takes one value there. -/
private theorem iff_of_isPreconnected {U : Set ℝ} (hU : IsPreconnected U) (G : ℝ → Prop)
    (hloc : ∀ σ ∈ U, ∃ N ∈ 𝓝 σ, ∀ σ' ∈ N ∩ U, (G σ ↔ G σ')) {σ₀ σ₁ : ℝ} (h₀ : σ₀ ∈ U)
    (h₁ : σ₁ ∈ U) : G σ₀ ↔ G σ₁ :=
  hU.induction₂' (fun x y => G x ↔ G y) (fun σ hσ => by
      obtain ⟨N, hN, h⟩ := hloc σ hσ
      filter_upwards [mem_nhdsWithin_of_mem_nhds hN, self_mem_nhdsWithin] with σ' h1 h2
      exact ⟨h σ' ⟨h1, h2⟩, (h σ' ⟨h1, h2⟩).symm⟩)
    (fun _ _ _ _ _ _ h h' => h.trans h') h₀ h₁

/-- R5's chain along `ns` itself, when every point of the worldline segment is a member point
along `St.sub ∘ ns` at an interior chart time: near each time the worldline is the chart line of
one member (uniqueness of survival), along which
`ConvergenceChart.pointConvergesWithin_chartLine` moves the limit; connectedness of `[σ₀, σ₁]`. -/
private theorem ParabolicStage.pointConvergesWithin_of_isWorldlineOn {H : ℝ≥0}
    (hS : Setting P C J H) (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {ns : ℕ → ℕ}
    (hns : StrictMono ns) (y : St.domain) {σ₀ σ₁ τInf : ℝ} (hσ₀ : σ₀ ∈ Ioo a b)
    (hσ₁ : σ₁ ∈ Ioo a b)
    (hτ : Tendsto (fun k => ((xs (St.sub (ns k))).time : ℝ)) atTop (𝓝 τInf))
    {γ : ℝ → (P none).flow.regularPart}
    (hγ : (regularSpacetime hI hIn hcompat none).IsWorldlineOn γ (uIcc (τInf + σ₀) (τInf + σ₁)))
    (hat : ∀ s ∈ uIcc (τInf + σ₀) (τInf + σ₁),
      ∃ K : ConvergenceChart (fun o => P (o.map (St.sub ∘ ns)))
          (C.reindex (Option.map (St.sub ∘ ns))) J,
        ∃ p : K.lim.Carrier, ∃ t : K.lim.times,
          K.lim.toSpaceTime (p, t) = (γ s : (P none).flow.SpaceTime) ∧
            (t : ℝ) ∈ interior K.lim.times) :
    (∀ ys : ∀ k, (P (some (St.sub (ns k)))).flow.SpaceTime,
      (∀ k (h : ((xs (St.sub (ns k))).time : ℝ) + σ₀ ∈ (St.chart (ns k)).times),
        ys k = (St.chart (ns k)).toSpaceTime (St.toCarrier (ns k) y, ⟨_, h⟩)) →
      (C.reindex (Option.map (St.sub ∘ ns))).PointConvergesWithin
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns)))
          (γ (τInf + σ₀) : (P none).flow.SpaceTime) ys o).time)
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns)))
          (γ (τInf + σ₀) : (P none).flow.SpaceTime) ys o).point) J) →
    ∀ ys : ∀ k, (P (some (St.sub (ns k)))).flow.SpaceTime,
      (∀ k (h : ((xs (St.sub (ns k))).time : ℝ) + σ₁ ∈ (St.chart (ns k)).times),
        ys k = (St.chart (ns k)).toSpaceTime (St.toCarrier (ns k) y, ⟨_, h⟩)) →
      (C.reindex (Option.map (St.sub ∘ ns))).PointConvergesWithin
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns)))
          (γ (τInf + σ₁) : (P none).flow.SpaceTime) ys o).time)
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns)))
          (γ (τInf + σ₁) : (P none).flow.SpaceTime) ys o).point) J := by
  have hUab : uIcc σ₀ σ₁ ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset hσ₀ hσ₁
  have hUT : ∀ σ ∈ uIcc σ₀ σ₁, τInf + σ ∈ uIcc (τInf + σ₀) (τInf + σ₁) := by
    intro σ hσ
    rw [mem_uIcc] at hσ ⊢
    rcases hσ with h | h
    · exact Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩
    · exact Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩
  refine (iff_of_isPreconnected isPreconnected_uIcc (fun σ =>
    ∀ ys : ∀ k, (P (some (St.sub (ns k)))).flow.SpaceTime,
      (∀ k (h : ((xs (St.sub (ns k))).time : ℝ) + σ ∈ (St.chart (ns k)).times),
        ys k = (St.chart (ns k)).toSpaceTime (St.toCarrier (ns k) y, ⟨_, h⟩)) →
      (C.reindex (Option.map (St.sub ∘ ns))).PointConvergesWithin
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns)))
          (γ (τInf + σ) : (P none).flow.SpaceTime) ys o).time)
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns)))
          (γ (τInf + σ) : (P none).flow.SpaceTime) ys o).point) J)
    (fun σ hσ => ?_) left_mem_uIcc right_mem_uIcc).1
  obtain ⟨K, p, t, hpt, ht⟩ := hat _ (hUT σ hσ)
  have hts : (t : ℝ) = τInf + σ :=
    (congrArg (fun z : (P none).flow.SpaceTime => (z.time : ℝ)) hpt).trans
      (hγ.time_eq (hUT σ hσ))
  have hσint : τInf + σ ∈ interior K.lim.times := hts ▸ ht
  have hOT : ∀ {s'}, s' ∈ interior K.lim.times → s' ∈ K.lim.openTimes := fun h =>
    ⟨interior_subset h, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp h)⟩
  have hγs : γ (τInf + σ) = K.lim.toRegularPartChart (p, ⟨_, hOT hσint⟩) := by
    apply Subtype.ext
    rw [← hpt]
    change K.lim.toSpaceTime (p, t) = K.lim.toSpaceTime (p, ⟨τInf + σ, interior_subset hσint⟩)
    exact congrArg (fun u => K.lim.toSpaceTime (p, u)) (Subtype.ext hts)
  -- near `τ∞ + σ` the worldline is the chart line of `p` in `K.lim`
  have heq : ∀ σ'' (h : τInf + σ'' ∈ interior K.lim.times), σ'' ∈ uIcc σ₀ σ₁ →
      (γ (τInf + σ'') : (P none).flow.SpaceTime) =
        K.lim.toSpaceTime (p, ⟨_, interior_subset h⟩) := by
    intro σ'' h hσ''
    have h1 := RicciFlowSpacetime.survivesTo_chart_of_mem_times
      (𝓢 := regularSpacetime hI hIn hcompat none) ⟨K.lim, rfl⟩ p (hOT hσint) (hOT h)
    have e := hγ.time_eq (hUT σ hσ)
    have h2 : (regularSpacetime hI hIn hcompat none).SurvivesTo (γ (τInf + σ)) (τInf + σ'')
        (γ (τInf + σ'')) := by
      refine ⟨γ, ?_, by rw [e], rfl⟩
      rw [e]
      exact hγ.mono (ordConnected_uIcc.uIcc_subset (hUT σ hσ) (hUT σ'' hσ''))
    rw [hγs] at h2
    exact congrArg Subtype.val (h2.unique h1)
  refine ⟨{σ' | τInf + σ' ∈ interior K.lim.times},
    (isOpen_interior.preimage (continuous_const.add continuous_id)).mem_nhds hσint,
    fun σ' hσ' => ?_⟩
  obtain ⟨hσ'N, hσ'U⟩ := hσ'
  rw [heq σ hσint hσ, heq σ' hσ'N hσ'U]
  have hS' := St.setting_comp hS hns
  exact ⟨K.pointConvergesWithin_chartLine hS' _ hτ (fun k => St.chart (ns k))
      (fun k => St.toCarrier (ns k)) (fun k => St.times_mem (ns k)) y p (hUab hσ) (hUab hσ'U)
      hσint hσ'N,
    K.pointConvergesWithin_chartLine hS' _ hτ (fun k => St.chart (ns k))
      (fun k => St.toCarrier (ns k)) (fun k => St.times_mem (ns k)) y p (hUab hσ'U) (hUab hσ)
      hσ'N hσint⟩

/-- **Within-limits move along a worldline segment in `R*`, with no further subsequence** (R5).
Let the chart line of `(σ₀, y)` converge within `𝔉` along `ns` to `w ∈ R^∞` of time `τ∞ + σ₀`,
and let `w` survive in `R^∞` until `τ∞ + σ₁`, with `w(τ∞ + σ₁) = w′`, every point of the
worldline segment lying in `R*`, and both times below a time of `I^∞`. Then the chart line of
`(σ₁, y)` converges within `𝔉` along `ns` to `w′`. Route: by the subsequence principle, along a
further subsequence of every subsequence (R1 there); on the segment the worldline is locally the
chart line of a member at interior times (uniqueness of survival), and
`ConvergenceChart.pointConvergesWithin_chartLine` moves the limit along it; a connectedness
argument on `[σ₀, σ₁]` chains the members. -/
theorem ParabolicStage.pointConvergesWithin_of_survivesTo {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {ns : ℕ → ℕ} (hns : StrictMono ns)
    (y : St.domain) {σ₀ σ₁ τInf : ℝ} (hσ₀ : σ₀ ∈ Ioo a b) (hσ₁ : σ₁ ∈ Ioo a b)
    {w w' : (P none).flow.regularPart}
    (hw : (((w : (P none).flow.SpaceTime)).time : ℝ) = τInf + σ₀)
    (hsurv : (regularSpacetime hI hIn hcompat none).SurvivesTo w (τInf + σ₁) w')
    (hR : ∀ s ∈ uIcc (τInf + σ₀) (τInf + σ₁), ∀ v,
      (regularSpacetime hI hIn hcompat none).SurvivesTo w s v →
        (v : (P none).flow.SpaceTime) ∈ smoothSet C J hI hIn hcompat)
    (htop : ∃ s ∈ I none, τInf + σ₀ < s ∧ τInf + σ₁ < s)
    (hconv : ∀ ys : ∀ k, (P (some (St.sub (ns k)))).flow.SpaceTime,
      (∀ k (h : ((xs (St.sub (ns k))).time : ℝ) + σ₀ ∈ (St.chart (ns k)).times),
        ys k = (St.chart (ns k)).toSpaceTime (St.toCarrier (ns k) y, ⟨_, h⟩)) →
      (C.reindex (Option.map (St.sub ∘ ns))).PointConvergesWithin
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns)))
          (w : (P none).flow.SpaceTime) ys o).time)
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns)))
          (w : (P none).flow.SpaceTime) ys o).point) J) :
    ∀ ys : ∀ k, (P (some (St.sub (ns k)))).flow.SpaceTime,
      (∀ k (h : ((xs (St.sub (ns k))).time : ℝ) + σ₁ ∈ (St.chart (ns k)).times),
        ys k = (St.chart (ns k)).toSpaceTime (St.toCarrier (ns k) y, ⟨_, h⟩)) →
      (C.reindex (Option.map (St.sub ∘ ns))).PointConvergesWithin
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns)))
          (w' : (P none).flow.SpaceTime) ys o).time)
        (fun o => (extend (P := fun o => P (o.map (St.sub ∘ ns)))
          (w' : (P none).flow.SpaceTime) ys o).point) J := by
  have hσ₀I : σ₀ ∈ Icc a b := Ioo_subset_Icc_self hσ₀
  have hσ₁I : σ₁ ∈ Icc a b := Ioo_subset_Icc_self hσ₁
  have hτ := St.tendsto_time_of_pointConvergesWithin hσ₀I hw hconv
  obtain ⟨γ, hγ, hγw, hγw'⟩ := hsurv
  have hT : (regularSpacetime hI hIn hcompat none).time w = τInf + σ₀ := hw
  obtain ⟨sTop, hsTop, hs₀, hs₁⟩ := htop
  -- the worldline segment lies in `R*` below `sTop`
  have hγR : ∀ s ∈ uIcc (τInf + σ₀) (τInf + σ₁),
      (γ s : (P none).flow.SpaceTime) ∈ smoothSet C J hI hIn hcompat ∧
        ∃ s' ∈ I none, (((γ s : (P none).flow.SpaceTime)).time : ℝ) < s' := by
    intro s hs
    have hs' : s ∈ uIcc ((regularSpacetime hI hIn hcompat none).time w) (τInf + σ₁) := by
      rw [hT]
      exact hs
    refine ⟨hR s hs _ (RicciFlowSpacetime.survivesTo_of_isWorldlineOn hγ hγw hs'), sTop, hsTop,
      ?_⟩
    have e : (((γ s : (P none).flow.SpaceTime)).time : ℝ) = s := hγ.time_eq hs'
    rw [e]
    rcases mem_uIcc.1 hs with h | h <;> linarith [h.1, h.2]
  rw [hT] at hγ hγw
  intro ys hys
  obtain rfl : ys = fun k => (St.chart (ns k)).toSpaceTime
      (St.toCarrier (ns k) y, ⟨_, St.times_mem (ns k) σ₁ hσ₁I⟩) := funext fun k => hys k _
  -- the subsequence principle, with R1 along `ns ∘ μ`
  refine pointConvergesWithin_of_forall_subseq fun μ hμ => ?_
  obtain ⟨ns₂, hns₂, hat⟩ := St.exists_atlas_point hS (hns.comp hμ)
  refine ⟨ns₂, hns₂, (pointConvergesWithin_congr (extend_comp (μ ∘ ns₂) _ _) J).mpr
    ((pointConvergesWithin_reindex_map_map_iff (σ := St.sub ∘ ns) (κ := μ ∘ ns₂) _ _).mpr ?_)⟩
  have hchain := St.pointConvergesWithin_of_isWorldlineOn hS ((hns.comp hμ).comp hns₂) y hσ₀ hσ₁
    (hτ.comp (hμ.comp hns₂).tendsto_atTop) hγ fun s hs => hat _ (hγR s hs).1 (hγR s hs).2
  rw [hγw, hγw'] at hchain
  exact hchain (St.pointConvergesWithin_comp (hμ.comp hns₂) hσ₀I hconv) _ fun _ _ => rfl

end Stage

end Bamler.MetricFlow.SmoothConvergence
