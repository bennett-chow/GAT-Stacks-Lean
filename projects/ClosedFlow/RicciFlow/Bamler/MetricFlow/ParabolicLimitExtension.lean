/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitExtensionStage
import RicciFlow.Bamler.MetricFlow.ParabolicLimitExtensionVolume
import RicciFlow.Bamler.MetricFlow.Lemma923ChartExport
import RicciFlow.Bamler.MetricFlow.FlowBoxMap
import DifferentialGeometry.Geometry.Metric.Distance.Neighborhood

/-!
# Theorem 9.24, lane B6: `T*`, the unscathed `P°(x_∞; D, -T⁻, T*)` and a stage beyond `T*`

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, §9.4, the proof
of Theorem 9.24 (`Thm_conv_parab_nbhd`), TeX `synthflow31-arxiv-2.tex` l.6197–6290, the step
l.6264–6273. Lane B6 (with B6a), checkpoint B6-4, second file (PLAN §1.4, §2.4; the related development review notes).
`T* := unscathedTime R^∞ x_∞ D T⁻ T⁺` (B6-1) is intrinsic to `R^∞`, hence the same term for every
subsequence (B6a, `rfl`). It agrees with the paper's `T*` up to the stage top: a vanishing time
`T_s ≤ b` is `min(b, T*)` (`vanishingTime_eq_min_unscathedTime`), and B6.S gives, under its
hypotheses (Theorem 9.24's setting), a stage with `b > T*` when `T* < T⁺` and `t(x_∞) + T*` is
below a time of `I^∞` (review R-AIR30 A2).

## Main results

- `exists_unscathedTime` (the B6 headline; S-924D's contract text, its probe l.246).
- `exists_stage_gt_unscathedTime` (B6.S; the frozen text, S-924D's probe l.300).

## Route (proof repairs are routes, not grounds)

- **(U), route A** (the related development review notes). Per `z ∈ P°`, before `σ`: parameters with
  `z ∈ P°(x_∞; D₂, -T₂⁻, T₂⁺)`, a stage window, B6-2's W1 scale `ρ`, `s` with
  `B_{R^∞}(z, 2s) ⊆ P°(x_∞; D₂, -T₂⁻, T₂⁺)` (GAP-B), `α ≤ min(ρ, ρ⁻¹, |B_{R^∞}(z, s)|, v^∞(z)/2)`.
  Per `σ`: a stage of the `σ`-setting, B6.C at `min(b, T*)`, `claim9241_ab` on its own stage, W1
  at `X⁻¹(z)`, the volume floor `ParabolicStage.le_liminf_regularBallVolume`, Claim (a).
- **GAP-B**: flow-box maps of `B(x_∞, D)` have open range (`SliceManifold.isOpen_range_flowBoxMap`).
- `|Rm|`, (a), the sup clause: stages around the parameters of a point, B6.Rm, GAP-A. The cap is
  the `IsGreatest` form (B6-1's upper-bounds cap internally); B6.S exports only the frozen form.

## Labels

`exists_unscathedTime` is **C**: it inherits the frozen `thm924`'s V-9 corrections (`htop` and the
guard `∃ s ∈ I^∞, t(x_∞) + T* < s`); these are given, not grounds. Every other declaration is
**P**. No D, no K.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence

open RicciFlow.Geometry

attribute [local instance] borelOf

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
  {D Tm Tp a b r : ℝ}

/-! ## Helpers -/

/-- `I^∞` is left-open (`Setting`), read in the time set of `X^∞`. -/
private theorem leftOpen_times {H : ℝ≥0} (hS : Setting P C J H) :
    ∀ t ∈ (P none).times, ∃ s ∈ (P none).times, s < t := fun t ht =>
  let ⟨s, hs, hst⟩ := hS.leftOpen none t ((P none).subset ht)
  ⟨s, hS.fullyDefined none hs, hst⟩

/-- A real strictly between two lower and two upper bounds. -/
private theorem exists_mid {x₁ x₂ y₁ y₂ : ℝ} (h11 : x₁ < y₁) (h12 : x₁ < y₂) (h21 : x₂ < y₁)
    (h22 : x₂ < y₂) : ∃ t, x₁ < t ∧ x₂ < t ∧ t < y₁ ∧ t < y₂ :=
  let ⟨t, h1, h2⟩ := exists_between (max_lt (lt_min h11 h12) (lt_min h21 h22))
  ⟨t, (le_max_left _ _).trans_lt h1, (le_max_right _ _).trans_lt h1,
    h2.trans_le (min_le_left _ _), h2.trans_le (min_le_right _ _)⟩

/-- A point of `P°(x; D, -T⁻, T)` lies in a smaller `P°(x; D₁, -T₁⁻, T₁⁺)` with room below. -/
private theorem exists_mem_openParabolicNbhd_lt {I' : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]
    {𝓢 : RicciFlowSpacetime I' 𝓜} {x z : 𝓜} {D Tm T : ℝ}
    (hleft : ∀ t ∈ I', ∃ s ∈ I', s < t) (hTm : 0 < Tm) (hT : 0 < T)
    (hz : z ∈ 𝓢.openParabolicNbhd x D Tm T) :
    ∃ D₁ ∈ Ioo 0 D, ∃ T₁m ∈ Ioo 0 Tm, ∃ T₁p ∈ Ioo 0 T, (∃ s ∈ I', s < 𝓢.time x - T₁m) ∧
      z ∈ 𝓢.openParabolicNbhd x D₁ T₁m T₁p := by
  obtain ⟨hzP, hz1, hz2⟩ := hz
  obtain ⟨y, hy, t', -, hyz⟩ := 𝓢.mem_parabolicNbhd.1 hzP
  obtain ⟨D₁, hD₁, hD₁0, hy₁⟩ := RicciFlowSpacetime.exists_lt_of_mem_sliceBall hy
  have hzt := hyz.time_eq
  obtain ⟨s₀, hs₀, hs₀lt⟩ := hleft (min (𝓢.time z) (𝓢.time x)) (by
    rcases min_choice (𝓢.time z) (𝓢.time x) with e | e <;> rw [e] <;> exact 𝓢.time_mem _)
  have h1 := min_le_left (𝓢.time z) (𝓢.time x)
  have h2 := min_le_right (𝓢.time z) (𝓢.time x)
  obtain ⟨T₁m, hm1, hm2, hm3, hm4⟩ := exists_mid (x₁ := 0) (x₂ := 𝓢.time x - 𝓢.time z)
    (y₁ := Tm) (y₂ := 𝓢.time x - s₀) hTm (by linarith) (by linarith) (by linarith)
  obtain ⟨T₁p, hp1, hp2, hp3, -⟩ := exists_mid (x₁ := 0) (x₂ := 𝓢.time z - 𝓢.time x)
    (y₁ := T) (y₂ := T) hT hT (by linarith) (by linarith)
  exact ⟨D₁, ⟨hD₁0, hD₁⟩, T₁m, ⟨hm1, hm3⟩, T₁p, ⟨hp1, hp3⟩, ⟨s₀, hs₀, by linarith⟩,
    𝓢.mem_parabolicNbhd.2 ⟨y, hy₁, t', ⟨by linarith, by linarith⟩, hyz⟩, by linarith,
    by linarith⟩

/-- **GAP-B: a slice ball inside an unscathed `P°`** (journal Definitions 9.2, 9.3, 9.6): the
flow-box map of `B(x, D)` to the time of `z` has open range in the slice manifold, and slice balls
are balls of the slice metric (`SliceManifold.sliceEDist_eq_riemannianEDistOf`). -/
private theorem exists_sliceBall_subset_openParabolicNbhd {x z : (P none).flow.regularPart}
    {D Tm T : ℝ} (hU : (regularSpacetime hI hIn hcompat none).IsOpenUnscathed x D Tm T)
    (hz : z ∈ (regularSpacetime hI hIn hcompat none).openParabolicNbhd x D Tm T) :
    ∃ s : ℝ, 0 < s ∧ (regularSpacetime hI hIn hcompat none).sliceBall z s ⊆
      (regularSpacetime hI hIn hcompat none).openParabolicNbhd x D Tm T := by
  obtain ⟨hzP, hzt⟩ := hz
  obtain ⟨y, hy, t', ht', hyz⟩ := (regularSpacetime hI hIn hcompat none).mem_parabolicNbhd.1 hzP
  have htz : ((z : (P none).flow.SpaceTime).time : ℝ) = t' := hyz.time_eq
  obtain ⟨m, x₀, hx₀⟩ := SliceManifold.exists_val_eq x
  have hr : ∀ y' ∈ SliceManifold.sliceBallOpens (hI none) (hIn none) (hcompat none) m x D,
      t' ∈ (regularSpacetime hI hIn hcompat none).survivalTimes
        (y' : (P none).flow.regularPart) := fun y' hy' =>
    hU.2 _ hy' ⟨htz ▸ hzt, hyz.mem_interval⟩
  obtain ⟨y₀, hy₀⟩ := SliceManifold.exists_val_eq_of_sliceEDist_lt_top (hI none) (hIn none)
    (hcompat none) x₀ (y := y) (by rw [hx₀]; exact hy.2.trans ENNReal.ofReal_lt_top)
  have hy₀S : y₀ ∈ SliceManifold.sliceBallOpens (hI none) (hIn none) (hcompat none) m x D := by
    rw [← SetLike.mem_coe, SliceManifold.coe_sliceBallOpens, mem_preimage, hy₀]; exact hy
  set Φ := SliceManifold.flowBoxMap (hI none) (hIn none) (hcompat none) _ t' hr
  have hΦz : ((Φ ⟨y₀, hy₀S⟩ : SliceManifold (P none).flow t' m) : (P none).flow.regularPart) =
      z := by
    rw [SliceManifold.coe_flowBoxMap]; simp only [hy₀]; exact hyz.survivalPoint_eq
  obtain ⟨ε, hε, hball⟩ := exists_riemannianBallOf_subset_of_mem_nhds
    (SliceManifold.metric (P none).flow t' m) (Φ ⟨y₀, hy₀S⟩)
    ((SliceManifold.isOpen_range_flowBoxMap _ _ _ _ t' hr).mem_nhds ⟨_, rfl⟩)
  refine ⟨ε, hε, fun w hw => ?_⟩
  have hwt : ((w : (P none).flow.SpaceTime).time : ℝ) = t' := hw.1.trans htz
  obtain ⟨w', hw'⟩ := SliceManifold.exists_val_eq_of_sliceEDist_lt_top (hI none) (hIn none)
    (hcompat none) (Φ ⟨y₀, hy₀S⟩) (y := w)
    (by rw [hΦz, ← htz]; exact hw.2.trans ENNReal.ofReal_lt_top)
  have hd : riemannianEDistOf (SliceManifold.metric (P none).flow t' m) (Φ ⟨y₀, hy₀S⟩) w' <
      ENNReal.ofReal ε := by
    rw [← SliceManifold.sliceEDist_eq_riemannianEDistOf (hI none) (hIn none) (hcompat none),
      hΦz, hw', ← htz]
    exact hw.2
  obtain ⟨⟨y₁, hy₁S⟩, hy₁⟩ := hball hd
  have hsv : (regularSpacetime hI hIn hcompat none).SurvivesTo (y₁ : (P none).flow.regularPart)
      t' w := by
    rw [← hw', ← hy₁, SliceManifold.coe_flowBoxMap]
    exact RicciFlowSpacetime.survivesTo_survivalPoint (hr _ hy₁S)
  exact ⟨(regularSpacetime hI hIn hcompat none).mem_parabolicNbhd.2 ⟨_, hy₁S, t', ht', hsv⟩,
    show ((w : (P none).flow.SpaceTime).time : ℝ) ∈ Ioo
      (((x : (P none).flow.SpaceTime).time : ℝ) - Tm) ((x : (P none).flow.SpaceTime).time + T) by
      rw [hwt, ← htz]; exact hzt⟩

/-- Pointwise lower bound from locally uniform convergence (generic stage: no instance search). -/
private theorem ParabolicStage.eventually_lt_of_tendstoLocallyUniformlyOn
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {μ : ℕ → ℕ} {v : ℝ × St.domain → ℝ}
    (hlim : TendstoLocallyUniformlyOn (fun k z => pullFun (St.chart (μ k)) (St.toCarrier (μ k))
        (nonterminalDensity (hI (some (St.sub (μ k)))) (P (some (St.sub (μ k)))).conjugate)
        (((xs (St.sub (μ k))).time : ℝ) + z.1, z.2)) v atTop (Ioo a b ×ˢ univ))
    {p : ℝ × St.domain} (hp : p.1 ∈ Ioo a b) {c : ℝ} (hc : c < v p) :
    ∀ᶠ k in atTop, c < pullFun (St.chart (μ k)) (St.toCarrier (μ k))
        (nonterminalDensity (hI (some (St.sub (μ k)))) (P (some (St.sub (μ k)))).conjugate)
        (((xs (St.sub (μ k))).time : ℝ) + p.1, p.2) :=
  (hlim.tendsto_at ⟨hp, mem_univ _⟩).eventually (lt_mem_nhds hc)

/-! ## The headline and B6.S -/

/-- **B6 (+B6a), headline** (TeX l.6197–6273; S-924D's contract text). With
`T* = unscathedTime R^∞ x_∞ D T⁻ T⁺` (the paper's `T*`, TeX l.6265): `x_∞ ∈ R^∞ ∩ R*`,
`0 < T* ≤ T⁺` below every maximum of `I^∞`, `P°(x_∞; D, -T⁻, T*)` unscathed with `|Rm| ≤ C`, the
uniform clause (U) (route A, B7's input: per point, `α > 0` before `σ`, and a witness of
Definition 9.20 along `σ ∘ ψ` with the `α`-bounds), and, if `T* < T⁺` below a time of `I^∞`,
(a) and `sup_{B(x_∞, D′)(t)} v^∞ → 0` (B8's `hB6`). -/
theorem exists_unscathedTime {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P)
    (xInf : (P none).flow.SpaceTime) (xs : ∀ n, (P (some n)).flow.SpaceTime)
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    (htop : ∃ s ∈ I none, (xInf.time : ℝ) < s)
    (D Tm Tp Cc c : ℝ) (hD : 0 < D) (hTm : 0 < Tm) (hTp : 0 < Tp) (hc : 0 < c)
    (hP : ∀ᶠ n in atTop, ∃ h : xs n ∈ (P (some n)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some n)).IsOpenUnscathed ⟨xs n, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat (some n)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some n)).openParabolicNbhd ⟨xs n, h⟩ D Tm Tp) Cc ∧
      ENNReal.ofReal c ≤ regularBallVolume hI hIn hcompat (some n) (xs n) D) :
    ∃ h : xInf ∈ (P none).flow.regularPart,
      xInf ∈ smoothSet C J hI hIn hcompat ∧
      0 < (regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, h⟩ D Tm Tp ≤ Tp ∧
      (∀ tm, IsGreatest (P none).times tm →
        (xInf.time : ℝ) + (regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, h⟩ D Tm Tp ≤
          tm) ∧
      (regularSpacetime hI hIn hcompat none).IsOpenUnscathed ⟨xInf, h⟩ D Tm
        ((regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, h⟩ D Tm Tp) ∧
      (regularSpacetime hI hIn hcompat none).RmBoundedOn
        ((regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, h⟩ D Tm
          ((regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, h⟩ D Tm Tp)) Cc ∧
      -- (U), B7's input (S-924D, route A)
      (∀ z ∈ Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, h⟩ D
          Tm ((regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, h⟩ D Tm Tp),
        ∃ α : ℝ, 0 < α ∧ ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
          ∃ wit : Witness (P := fun o => P (o.map (σ ∘ ψ))) (C.reindex (Option.map (σ ∘ ψ))) J
            (fun o => hI (o.map (σ ∘ ψ))) (fun o => hIn (o.map (σ ∘ ψ)))
            (fun o => hcompat (o.map (σ ∘ ψ))) z,
            α ≤ wit.scale ∧ wit.scale ≤ α⁻¹ ∧
            ENNReal.ofReal α ≤ liminf (fun n => regularBallVolume (P := fun o => P (o.map (σ ∘ ψ)))
              (fun o => hI (o.map (σ ∘ ψ))) (fun o => hIn (o.map (σ ∘ ψ)))
              (fun o => hcompat (o.map (σ ∘ ψ))) (some n) (wit.point n) wit.scale) atTop ∧
            ∀ᶠ n in atTop, α ≤ nonterminalDensity (hI ((some n).map (σ ∘ ψ)))
              (P ((some n).map (σ ∘ ψ))).conjugate (wit.point n)) ∧
      ((regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, h⟩ D Tm Tp < Tp →
        (∃ s ∈ I none, (xInf.time : ℝ) +
          (regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, h⟩ D Tm Tp < s) →
        -- (a)
        (∀ z ∈ (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, h⟩ D Tm
            ((regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, h⟩ D Tm Tp),
          (xInf.time : ℝ) + (regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, h⟩ D Tm Tp
            ∉ (regularSpacetime hI hIn hcompat none).survivalTimes z) ∧
        -- `sup v^∞ → 0` for the canonical density (B8.1's and B8.v's `hB6`)
        ∀ D' < D, (regularSpacetime hI hIn hcompat none).SupTendstoZero
          ((regularSpacetime hI hIn hcompat none).sliceBall ⟨xInf, h⟩ D')
          ((xInf.time : ℝ) + (regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, h⟩ D Tm Tp)
          (fun z => nonterminalDensity (hI none) (P none).conjugate z.1)) := by
  have hRC := mem_smoothSet_of_parabolicBounds hS hconv htop hD hTm hTp hc hP
  have hx : xInf ∈ (P none).flow.regularPart :=
    (lemma923_chart_uniform_bounded hS hI hIn hcompat xInf hRC htop).1
  obtain ⟨s₀, hs₀, hs₀t⟩ := hS.leftOpen none _ ((P none).subset xInf.time.2)
  obtain ⟨s₁, hs₁, hs₁t⟩ := htop
  obtain ⟨a, ha1, ha2, ha0, -⟩ := exists_mid (x₁ := -Tm) (x₂ := s₀ - xInf.time) (y₁ := 0)
    (y₂ := 0) (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨b, hb0, -, hb1, hb2⟩ := exists_mid (x₁ := 0) (x₂ := 0) (y₁ := Tp)
    (y₂ := s₁ - xInf.time) hTp (by linarith) hTp (by linarith)
  have ha : ∃ s ∈ I none, s < (xInf.time : ℝ) + a := ⟨s₀, hs₀, by linarith⟩
  -- a reference stage: `T* > 0`
  obtain ⟨St, hSt⟩ := ParabolicStage.exists_isOfLocalFlowLimit (r := D / 2) hS hI hIn hcompat
    xInf xs hconv hD hc hP (by linarith) ha0 hb0 (by linarith) ha ⟨s₁, hs₁, by linarith⟩
    (by linarith) (by linarith)
  have hTpos := (St.exists_density_limit_unscathedTime hS hSt hconv hx hD hTm hc hP ha0 hb0 ha
    ⟨s₁, hs₁, by linarith⟩ (r' := D / 4) (by linarith) (by linarith)).1
  have hUT := RicciFlowSpacetime.isOpenUnscathed_unscathedTime hTpos
  have hTTp := (regularSpacetime hI hIn hcompat none).unscathedTime_le ⟨xInf, hx⟩ (D := D)
    (Tm := Tm) hTp.le
  have hlater : ∀ T₁ < (regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, hx⟩ D Tm Tp,
      ∃ s ∈ I none, (xInf.time : ℝ) + T₁ < s := fun T₁ hT₁ => by
    by_contra hne
    simp only [not_exists, not_and, not_lt] at hne
    have h : (xInf.time : ℝ) + (regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, hx⟩
        D Tm Tp ≤ xInf.time + T₁ :=
      (regularSpacetime hI hIn hcompat none).time_add_unscathedTime_le ⟨xInf, hx⟩ D Tm Tp
        fun s hs => hne s ((P none).subset hs)
    linarith
  refine ⟨hx, hRC, hTpos, hTTp, fun tm htm =>
    (regularSpacetime hI hIn hcompat none).time_add_unscathedTime_le ⟨xInf, hx⟩ D Tm Tp htm.2,
    hUT, ?_, ?_, ?_⟩
  · -- `|Rm| ≤ C`, pointwise through stages around the parameters of a point
    intro θ hθ q hq
    obtain ⟨D₁, hD₁, T₁m, hT₁m, T₁p, hT₁p, ⟨s₂, hs₂, hs₂lt⟩, hz₁⟩ :=
      exists_mem_openParabolicNbhd_lt (leftOpen_times hS) hTm hTpos hq
    change s₂ < (xInf.time : ℝ) - T₁m at hs₂lt
    obtain ⟨s₃, hs₃, hs₃lt⟩ := hlater T₁p hT₁p.2
    obtain ⟨a', ha'0, ha'1, ha'2, -⟩ := exists_mid (x₁ := -Tm) (x₂ := s₂ - xInf.time)
      (y₁ := -T₁m) (y₂ := -T₁m) (by linarith [hT₁m.2]) (by linarith [hT₁m.2]) (by linarith)
      (by linarith)
    obtain ⟨b', hb'1, -, hb'2, hb'3⟩ := exists_mid (x₁ := T₁p) (x₂ := T₁p) (y₁ := Tp)
      (y₂ := s₃ - xInf.time) (by linarith [hT₁p.2]) (by linarith) (by linarith [hT₁p.2])
      (by linarith)
    have ha' : ∃ s ∈ I none, s < (xInf.time : ℝ) + a' := ⟨s₂, (P none).subset hs₂, by linarith⟩
    have hb' : ∃ s ∈ I none, (xInf.time : ℝ) + b' < s := ⟨s₃, hs₃, by linarith⟩
    obtain ⟨St', hSt'⟩ := ParabolicStage.exists_isOfLocalFlowLimit (r := (D₁ + D) / 2) hS hI hIn
      hcompat xInf xs hconv hD hc hP (by linarith) (by linarith [hT₁m.1])
      (by linarith [hT₁p.1]) (by linarith) ha' hb' (by linarith [hD₁.1]) (by linarith [hD₁.2])
    obtain ⟨_, φ, hφ, _, _, _, _, hCl, _⟩ := St'.exists_density_limit_unscathedTime hS hSt' hconv
      hx hD hTm hc hP (by linarith [hT₁m.1]) (by linarith [hT₁p.1]) ha' hb'
      (r' := (3 * D₁ + D) / 4) (by linarith [hD₁.1]) (by linarith [hD₁.2])
    obtain ⟨ψ, hψ, hU₁, hR₁⟩ := hCl D₁ T₁m hD₁.1 (by linarith [hD₁.2]) hT₁m.1 ha'2
    have hle : T₁p ≤ min b'
        ((regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, hx⟩ D Tm Tp) :=
      le_min hb'1.le hT₁p.2.le
    exact St'.rmBoundedOn_of_unscathed hS hconv hx (eventually_isOpenUnscathed_rmBoundedOn hP)
      (hφ.comp hψ) hD₁.1 hT₁m.1 hT₁p.1 (by linarith [hD₁.2]) ha'2.le hb'1.le
      ⟨s₂, (P none).subset hs₂, by linarith⟩
      ⟨s₃, hs₃, hs₃lt.le⟩ (hU₁.mono_right hle)
      ((image_mono ((regularSpacetime hI hIn hcompat none).openParabolicNbhd_mono_right _
        hle)).trans hR₁) θ hθ q hz₁
  · -- (U), route A (the related development review notes): `α` fixed before `σ`, then a witness along `σ ∘ ψ`
    rintro _ ⟨z, hz, rfl⟩
    -- the parameters of `z`, fixed before σ
    obtain ⟨D₂, hD₂, T₂m, hT₂m, T₂p, hT₂p, ⟨s₀, hs₀, hs₀lt⟩, hz₂⟩ :=
      exists_mem_openParabolicNbhd_lt (leftOpen_times hS) hTm hTpos hz
    change s₀ < (xInf.time : ℝ) - T₂m at hs₀lt
    have hzt : ((z : (P none).flow.SpaceTime).time : ℝ) < xInf.time + T₂p := hz₂.2.2
    obtain ⟨sl, hsl, hslT⟩ := hlater T₂p hT₂p.2
    -- the stage window, radius and W1-scale, fixed before σ
    obtain ⟨a, ha0, ha1, ha2, -⟩ := exists_mid (x₁ := -Tm) (x₂ := s₀ - xInf.time) (y₁ := -T₂m)
      (y₂ := -T₂m) (by linarith [hT₂m.2]) (by linarith [hT₂m.2]) (by linarith) (by linarith)
    obtain ⟨b, hb1, -, hb3, hb2⟩ := exists_mid (x₁ := T₂p) (x₂ := T₂p) (y₁ := Tp)
      (y₂ := sl - xInf.time) (by linarith [hT₂p.2]) (by linarith) (by linarith [hT₂p.2])
      (by linarith)
    obtain ⟨m, hm0, -, hm1, hm2⟩ := exists_mid (x₁ := 0) (x₂ := 0) (y₁ := -T₂m - a)
      (y₂ := b - T₂p) (by linarith) (by linarith) (by linarith) (by linarith)
    obtain ⟨ρ, hρ, hρm, hρC, hρr⟩ :=
      exists_regularClauses_scale H Cc a b hm0 (show D₂ < (D₂ + D) / 2 by linarith [hD₂.2])
    have ha : ∃ s ∈ I none, s < (xInf.time : ℝ) + a := ⟨s₀, (P none).subset hs₀, by linarith⟩
    have hb : ∃ s ∈ I none, (xInf.time : ℝ) + b < s := ⟨sl, hsl, by linarith⟩
    -- the volume radius (GAP-B) and the constant α
    obtain ⟨s₁, hs₁, hball₁⟩ := exists_sliceBall_subset_openParabolicNbhd
      ((hUT.mono hD₂.2.le hT₂m.2.le).mono_right hT₂p.2.le) hz₂
    obtain ⟨s, hs, -, hs1, hs2⟩ := exists_mid (x₁ := 0) (x₂ := 0) (y₁ := s₁ / 2) (y₂ := ρ / 2)
      (half_pos hs₁) (half_pos hρ) (half_pos hs₁) (half_pos hρ)
    have hball : (regularSpacetime hI hIn hcompat none).sliceBall z (2 * s) ⊆
        (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, hx⟩ D₂ T₂m T₂p :=
      ((regularSpacetime hI hIn hcompat none).sliceBall_mono z (by linarith)).trans hball₁
    have hvz : 0 < nonterminalDensity (hI none) (P none).conjugate (z : (P none).flow.SpaceTime) :=
      nonterminalDensity_pos_of_mem_regularPart (P none) (hI none) z.2
        (leftOpen_times hS _ (z : (P none).flow.SpaceTime).time.2)
        ⟨sl, hS.fullyDefined none hsl, by linarith⟩
    obtain ⟨q, hq0, hqlt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1
      (regularBallVolume_pos (hI := hI) (hIn := hIn) (hcompat := hcompat) z.2 hs)
    have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
    set α := min ρ (min ρ⁻¹ (min (q : ℝ) (nonterminalDensity (hI none) (P none).conjugate
      (z : (P none).flow.SpaceTime) / 2))) with hα_def
    have hα : 0 < α := lt_min hρ (lt_min (inv_pos.2 hρ) (lt_min hq0' (by linarith)))
    have hαρ : α ≤ ρ := min_le_left _ _
    have hαρ' : α ≤ ρ⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
    have hαq : α ≤ q := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hαv : α ≤ nonterminalDensity (hI none) (P none).conjugate
        (z : (P none).flow.SpaceTime) / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hαfloor : ENNReal.ofReal α ≤ regularBallVolume hI hIn hcompat none z s :=
      (ENNReal.ofReal_le_ofReal hαq).trans (ENNReal.ofReal_coe_nnreal.trans_le hqlt.le)
    refine ⟨α, hα, fun σ hσ => ?_⟩
    -- the σ-reindexed setting and a stage of it
    have hSσ := hS.comp_strictMono hσ
    have hconvσ := (pointConvergesWithin_congr (extend_comp σ xInf xs) J).mp
      (hconv.comp_strictMono hσ)
    have hPσ := hσ.tendsto_atTop.eventually hP
    have hPσ2 := hσ.tendsto_atTop.eventually (eventually_isOpenUnscathed_rmBoundedOn hP)
    obtain ⟨St, hSt⟩ := ParabolicStage.exists_isOfLocalFlowLimit (r := (D₂ + D) / 2) hSσ
      (fun o => hI (o.map σ)) (fun o => hIn (o.map σ)) (fun o => hcompat (o.map σ)) xInf
      (fun n => xs (σ n)) hconvσ hD hc hPσ (by linarith) (by linarith [hT₂m.1])
      (by linarith [hT₂p.1]) (by linarith) ha hb (by linarith [hD₂.1]) (by linarith [hD₂.2])
    obtain ⟨_, φ, hφ, v, _, hlim, _, hCl, _⟩ := St.exists_density_limit_unscathedTime hSσ hSt hconvσ
      hx hD hTm hc hPσ (by linarith [hT₂m.1]) (by linarith [hT₂p.1]) ha hb
      (r' := (3 * D₂ + D) / 4) (by linarith [hD₂.1]) (by linarith [hD₂.2])
    obtain ⟨ψ, hψ, hU₂, hR₂⟩ := hCl D₂ T₂m hD₂.1 (by linarith [hD₂.2]) hT₂m.1 ha2
    have hle : T₂p ≤
        min b ((regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, hx⟩ D Tm Tp) :=
      le_min hb1.le hT₂p.2.le
    have hθ : StrictMono (φ ∘ ψ) := hφ.comp hψ
    have hS'' := hSσ.comp_strictMono (St.strictMono_sub.comp hθ)
    -- B4ab on the own stage of `St.reindex (φ ∘ ψ)` (R-AIR24 A3)
    obtain ⟨κ, hκ, X, -, hinj, himage, hiso, hbcl, hacl⟩ := ParabolicStage.claim9241_ab hS''
      ((St.reindex (φ ∘ ψ) hθ).ownStage_pointConvergesWithin hconvσ)
      (St.reindex (φ ∘ ψ) hθ).ownStage strictMono_id hx hD₂.1 hT₂m.1 hT₂p.1
      (by linarith [hD₂.2]) ha2.le hb1.le ⟨s₀, (P none).subset hs₀, by linarith⟩
      ⟨sl, hsl, hslT.le⟩ (hU₂.mono_right hle)
      ((image_mono ((regularSpacetime hI hIn hcompat none).openParabolicNbhd_mono_right _
        hle)).trans hR₂)
    -- the preimage of `z`
    obtain ⟨p, hp, hXp⟩ := himage.symm.subset ⟨z, hz₂, rfl⟩
    have hpI : p.1 ∈ Icc a b := ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    have hpm : p.1 ∈ Icc (a + m) (b - m) := ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    have hp1 : p.1 ∈ Ioo a b := ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    -- B6-2's W1 at `p`, scale `ρ` (fixed before σ)
    have hev := St.eventually_regularClauses (m := m) (r' := D₂) hSσ hPσ2
      (by linarith [hT₂m.1]) (by linarith [hT₂p.1]) hρ hρm hρC hρr
    have hev' := (hφ.comp (hψ.comp hκ)).tendsto_atTop.eventually hev
    -- the dimension at `X p` (B6-1, R-B8P) and the volume floor
    have hXp' : X p ∈ (P none).flow.regularPart := hXp ▸ z.2
    have hconvp := hbcl p hp
    rw [hXp] at hconvp
    have hw := smoothSet_subset_comp_strictMono
      ((St.reindex (φ ∘ ψ) hθ).ownStage.strictMono_sub.comp hκ)
      (hR₂ ⟨z, (regularSpacetime hI hIn hcompat none).openParabolicNbhd_mono_right _ hle hz₂, rfl⟩)
    have hdim : ∀ (φc : (P none).flow.RegularChart) (q : φc.Carrier) (τ : φc.times),
        φc.toSpaceTime (q, τ) = X p → φc.dim = St.dim := fun φc q τ h =>
      (St.reindex (φ ∘ ψ) hθ).ownStage.dim_eq_of_pointConvergesWithin hS'' hκ hp1 hw
        ⟨sl, hsl, by linarith⟩ hconvp φc q τ (h.trans hXp)
    let ys : ∀ k, (P (some (σ (St.sub (φ (ψ (κ k))))))).flow.SpaceTime := fun k =>
      (St.chart (φ (ψ (κ k)))).toSpaceTime
        (St.toCarrier (φ (ψ (κ k))) p.2, ⟨_, St.times_mem (φ (ψ (κ k))) p.1 hpI⟩)
    have hvol := (St.reindex (φ ∘ ψ) hθ).ownStage.le_liminf_regularBallVolume hx hinj himage hiso
      hp ha2.le hb1.le (by linarith [hD₂.2]) hXp' hdim (ρ := ρ) hs (by linarith)
      (by rw [show (⟨X p, hXp'⟩ : (P none).flow.regularPart) = z from Subtype.ext hXp]; exact hball)
      hκ ys (fun _ _ => rfl) (α := α) (by rw [hXp]; exact hαfloor)
    -- Claim (a): `v′(p) = v^∞(z)`
    have hvp : v p = nonterminalDensity (hI none) (P none).conjugate
        (z : (P none).flow.SpaceTime) := by
      have h1 := hacl v (hlim ψ hψ).1 p hp
      rw [hXp] at h1
      exact h1
    have hdens := St.eventually_lt_of_tendstoLocallyUniformlyOn (μ := φ ∘ (ψ ∘ κ))
      (hlim (ψ ∘ κ) (hψ.comp hκ)).1 hp1 (half_lt_self (hvp ▸ hvz))
    -- Claim (b) at `p`, made flat
    have hc3 := (pointConvergesWithin_reindex_map_map_iff _ _).1
      ((pointConvergesWithin_reindex_map_map_iff _ _).1 (hconvp ys fun _ _ => rfl))
    -- the witness along `σ ∘ ((St.reindex (φ ∘ ψ)).sub ∘ κ)`, in the flat family
    refine ⟨(St.reindex (φ ∘ ψ) hθ).sub ∘ κ, (St.strictMono_sub.comp hθ).comp hκ, ⟨{
        scale := ρ
        scale_pos := hρ
        point := ys
        converges := hc3
        regular := hev'.mono fun k hk => by
          obtain ⟨_, ⟨h, -⟩, -⟩ := hk p.1 hpm p.2 hp.2
          exact h
        unscathed := hev'.mono fun k hk => by
          obtain ⟨_, h, -⟩ := hk p.1 hpm p.2 hp.2
          exact h
        curvature := hev'.mono fun k hk => by
          obtain ⟨_, -, h⟩ := hk p.1 hpm p.2 hp.2
          exact h
        volume := lt_of_lt_of_le (ENNReal.ofReal_pos.2 hα) hvol
        terminal := fun ht => absurd (ht.2 hsl) (not_le.2 (by linarith)) }, hαρ,
      (le_inv_comm₀ hα hρ).1 hαρ', hvol, ?_⟩⟩
    filter_upwards [hdens] with k hk
    exact hαv.trans (hvp ▸ (hk.trans_eq (dite_eq_left (St.times_mem _ p.1 hpI))).le)
  · -- under `T* < T⁺` and the guard: (a) and the sup clause
    intro hlt hguard
    obtain ⟨sg, hsg, hsgT⟩ := hguard
    obtain ⟨b', hb'1, -, hb'2, hb'3⟩ := exists_mid (y₂ := sg - xInf.time) hlt (by linarith) hlt
      (by linarith)
    have hsup : ∀ D' < D, (regularSpacetime hI hIn hcompat none).SupTendstoZero
        ((regularSpacetime hI hIn hcompat none).sliceBall ⟨xInf, hx⟩ D')
        ((xInf.time : ℝ) + (regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, hx⟩ D Tm Tp)
        (fun z => nonterminalDensity (hI none) (P none).conjugate z.1) := fun D' hD' => by
      have := le_max_left D' 0
      have := le_max_right D' 0
      obtain ⟨St', hSt'⟩ := ParabolicStage.exists_isOfLocalFlowLimit (r := (max D' 0 + D) / 2)
        (b := b') hS hI hIn hcompat xInf xs hconv hD hc hP (by linarith) ha0 (by linarith)
        (by linarith) ha
        ⟨sg, hsg, by linarith⟩ (by linarith) (by linarith [max_lt hD' hD])
      obtain ⟨_, _, _, _, _, _, _, _, hV⟩ := St'.exists_density_limit_unscathedTime hS hSt' hconv hx
        hD hTm hc hP ha0 (by linarith) ha ⟨sg, hsg, by linarith⟩
        (r' := (3 * max D' 0 + D) / 4) (by linarith) (by linarith [max_lt hD' hD])
      exact hV hb'1 D' (by linarith [max_lt hD' hD])
    refine ⟨fun z hz => ?_, hsup⟩
    obtain ⟨hzP, -, hzt2⟩ := hz
    obtain ⟨y, hy, t', -, hyz⟩ := (regularSpacetime hI hIn hcompat none).mem_parabolicNbhd.1 hzP
    obtain ⟨D₁, hD₁D, -, hy₁⟩ := RicciFlowSpacetime.exists_lt_of_mem_sliceBall hy
    exact not_mem_survivalTimes_of_supTendstoZero hS (hsup D₁ hD₁D) ⟨sg, hsg, hsgT⟩ hy₁
      (hyz.time_eq ▸ hzt2) hyz

/-- **B6.S: a stage beyond `T*`** (TeX l.6264–6273; S-924C item 4; S-924D's probe l.300). If
`T* < T⁺` below a time of `I^∞`: a stage with `a < a′`, `T* < b`, `r > D′`, built from a local flow
limit, whose density limit vanishes from `T*` on `B(x′, r′)`, `r′ ∈ (D′, r)`, and for
`D₁ ∈ (D′, r′)`, `P°(x_∞; D₁, a′, T*)` unscathed and in `R*` along a further subsequence.
`hTp` is redundant (`0 ≤ T* < T⁺` by `unscathedTime_nonneg` and `hlt`); it is kept because the
binders are frozen with `thm924` (review R-AIR29 A2). -/
theorem exists_stage_gt_unscathedTime {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P)
    (xInf : (P none).flow.SpaceTime) (xs : ∀ n, (P (some n)).flow.SpaceTime)
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    (D Tm Tp Cc c : ℝ) (hD : 0 < D) (hTm : 0 < Tm) (hTp : 0 < Tp) (hc : 0 < c)
    (hP : ∀ᶠ n in atTop, ∃ h : xs n ∈ (P (some n)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some n)).IsOpenUnscathed ⟨xs n, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat (some n)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some n)).openParabolicNbhd ⟨xs n, h⟩ D Tm Tp) Cc ∧
      ENNReal.ofReal c ≤ regularBallVolume hI hIn hcompat (some n) (xs n) D)
    (hx : xInf ∈ (P none).flow.regularPart)
    (hlt : (regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, hx⟩ D Tm Tp < Tp)
    (hguard : ∃ s ∈ I none, (xInf.time : ℝ) +
      (regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, hx⟩ D Tm Tp < s)
    {D' a' : ℝ} (hD' : D' < D) (ha'm : -Tm < a') (ha'0 : a' < 0)
    (ha' : ∃ s ∈ I none, s < (xInf.time : ℝ) + a') :
    ∃ a b r : ℝ, a < a' ∧
      (regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, hx⟩ D Tm Tp < b ∧
      D' < r ∧ ∃ St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r, St.IsOfLocalFlowLimit ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : ℝ × St.domain → ℝ,
        ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 St.dim)) 𝓘(ℝ, ℝ) ∞ v (Ioo a b ×ˢ univ) ∧
        (∀ κ : ℕ → ℕ, StrictMono κ → CInfLocConvergesOn (n := St.dim) (Ioo a b ×ˢ univ)
          (fun k z => pullFun (St.chart (φ (κ k))) (St.toCarrier (φ (κ k)))
            (nonterminalDensity (hI (some (St.sub (φ (κ k)))))
              (P (some (St.sub (φ (κ k))))).conjugate)
            (((xs (St.sub (φ (κ k)))).time : ℝ) + z.1, z.2)) v) ∧
        ∃ r' : ℝ, D' < r' ∧ r' < r ∧
        (∀ σ ∈ Ioo a b,
          (regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, hx⟩ D Tm Tp ≤ σ →
          ∀ y ∈ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ r', v (σ, y) = 0) ∧
        ∀ D₁ ∈ Ioo D' r', ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
          (regularSpacetime hI hIn hcompat none).IsOpenUnscathed ⟨xInf, hx⟩ D₁ (-a')
            ((regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, hx⟩ D Tm Tp) ∧
          Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, hx⟩ D₁
              (-a') ((regularSpacetime hI hIn hcompat none).unscathedTime ⟨xInf, hx⟩ D Tm Tp) ⊆
            smoothSet (P := fun o => P (o.map (St.sub ∘ φ ∘ ψ)))
              (C.reindex (Option.map (St.sub ∘ φ ∘ ψ))) J (fun o => hI (o.map (St.sub ∘ φ ∘ ψ)))
              (fun o => hIn (o.map (St.sub ∘ φ ∘ ψ)))
              (fun o => hcompat (o.map (St.sub ∘ φ ∘ ψ))) := by
  -- `hTp` is part of the frozen text (the binders of `thm924`); the proof does not need it
  have _ : 0 < Tp := hTp
  obtain ⟨sg, hsg, hsgT⟩ := hguard
  obtain ⟨s₂, hs₂, hs₂a⟩ := ha'
  have hT0 := (regularSpacetime hI hIn hcompat none).unscathedTime_nonneg ⟨xInf, hx⟩ D Tm Tp
  obtain ⟨a, ha0, ha1, ha2, -⟩ := exists_mid (x₁ := -Tm) (x₂ := s₂ - xInf.time) (y₁ := a')
    (y₂ := a') ha'm ha'm (by linarith) (by linarith)
  obtain ⟨b, hb1, -, hb2, hb3⟩ := exists_mid (y₂ := sg - xInf.time) hlt (by linarith) hlt
    (by linarith)
  have := le_max_left D' 0
  have := le_max_right D' 0
  have hDm := max_lt hD' hD
  have ha : ∃ s ∈ I none, s < (xInf.time : ℝ) + a := ⟨s₂, hs₂, by linarith⟩
  have hb : ∃ s ∈ I none, (xInf.time : ℝ) + b < s := ⟨sg, hsg, by linarith⟩
  obtain ⟨St, hSt⟩ := ParabolicStage.exists_isOfLocalFlowLimit (r := (max D' 0 + D) / 2) hS hI hIn
    hcompat xInf xs hconv hD hc hP (by linarith) (by linarith) (by linarith) (by linarith) ha hb
    (by linarith) (by linarith)
  obtain ⟨_, φ, hφ, v, hv, hlim, hzero, hCl, _⟩ := St.exists_density_limit_unscathedTime hS hSt
    hconv hx hD hTm hc hP (by linarith) (by linarith) ha hb (r' := (3 * max D' 0 + D) / 4)
    (by linarith) (by linarith)
  refine ⟨a, b, _, by linarith, hb1, by linarith, St, hSt, φ, hφ, v, hv, hlim, _, by linarith,
    by linarith, hzero, fun D₁ hD₁ => ?_⟩
  have hD₂ : 0 < max D₁ ((3 * max D' 0 + D) / 8) := lt_max_of_lt_right (by linarith)
  obtain ⟨ψ, hψ, hU, hR⟩ := hCl _ (-a') hD₂ (max_lt hD₁.2 (by linarith)) (by linarith)
    (by linarith)
  rw [min_eq_right hb1.le] at hU hR
  exact ⟨ψ, hψ, hU.mono (le_max_left _ _) le_rfl,
    (image_mono (RicciFlowSpacetime.openParabolicNbhd_mono (le_max_left _ _) le_rfl)).trans hR⟩

end Bamler.MetricFlow.SmoothConvergence
