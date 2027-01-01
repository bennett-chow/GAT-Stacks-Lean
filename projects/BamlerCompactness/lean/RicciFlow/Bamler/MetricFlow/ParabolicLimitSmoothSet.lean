/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSmoothAt
import RicciFlow.Bamler.MetricFlow.Lemma923RStarMember
import RicciFlow.Bamler.Spacetime.OpenParabolic

/-!
# Theorem 9.24, lane B7: `P°(x_∞; D, -T⁻, T*) ⊆ R*` of the original sequence

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, §9.4, the proof
of Theorem 9.24 (`Thm_conv_parab_nbhd`), TeX `synthflow31-arxiv-2.tex` l.6229–6273. Lane B7,
planned by scout S-924A and S-924D (§1; probe `S924DProbe.lean` l.403–488).

The proof works along a subsequence and writes `R*` for the smooth set of the current
subsequence (l.6234–6238). Its last step (l.6270–6271) returns to the original sequence: the
inclusion `P°(x_∞; D, -T⁻, T*) ⊆ R^∞` and the time `T*` do not depend on the subsequence, so the
uniformity clause of Lemma 9.23 (l.6266) puts `P°` into `R*` of the original sequence. Here the
uniform input is the clause (U) of B6's headline (S-924D, route A): for each point `z` of `P°` one
`α > 0`, chosen before the subsequence `σ`, and along a further subsequence `σ ∘ ψ` a witness of
Definition 9.20 at `z` with the `α`-bounds of `exists_rStarMember`. The constants `ρ` and `r*` of
Lemma 9.23 are then fixed before `σ`, which `isSmoothAt_of_forall_subseq_member` needs (the
volume clause of Definition 9.20 is not monotone in the scale).

## Main results

- `exists_gt_of_not_isGreatest`: a member of a set that is not its greatest element lies below
  another member (a one-line consequence of Mathlib's `exists_gt_of_not_maximal` and
  `maximal_iff_isGreatest`).
- `exists_small_param`: shrink `α` below `(H + 1)⁻¹` and two time margins.
- `RStarMember.exists_member_flat`: an `RStarMember` of the `τ`-reindexed setting along `id`, at
  the centre, is an atlas member over `τ ∘ ns` in the shape of `isSmoothAt_of_forall_subseq_member`.
- `openParabolicNbhd_subset_smoothSet` (**B7**): under the cap and (U), `P°(x; D, -T⁻, T)` lies
  in `R*` of the original sequence.

## Corrections and labels

V-9 (the project notes, Claim 2): the proof's first line (l.6229)
replaces `T⁺` by `sup I^∞ - t(x_∞)`, which presupposes `t(x_∞) < sup I^∞`. B7 takes instead the
cap `t(x) + T ≤ t_max` for a greatest time `t_max` of `I^∞` (B6's headline), so every point of
`P°` lies strictly below a time of `I^∞` and no terminal clause of Definition 9.20 enters. Every
declaration is **P**; the cap and (U) are given (hypotheses supplied by B6), not grounds. No C,
no K.
-/

open Set Filter Topology
open DifferentialGeometry
open scoped ENNReal NNReal

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence

open RicciFlow.Geometry

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **A member that is not the greatest has a larger member** (Theorem 9.24, the upper time margin
of B7, TeX l.6229–6230: a point of `P°` below the cap is below a time of `I^∞`; S-924D §1, probe
l.404). Generic order fact; a one-line consequence of Mathlib's `exists_gt_of_not_maximal` and
`maximal_iff_isGreatest`, stated in this form for B7. V-9: no correction bears on this step.
Label P. -/
theorem exists_gt_of_not_isGreatest {S : Set ℝ} {t : ℝ} (htS : t ∈ S) (h : ¬ IsGreatest S t) :
    ∃ s ∈ S, t < s := by
  by_contra hne
  exact h ⟨htS, fun s hs => not_lt.1 fun hlt => hne ⟨s, hs, hlt⟩⟩

/-- **Shrinking `α` for `H` and two margins** (Theorem 9.24, B7, the constants of Lemma 9.23's
uniformity clause at l.6266; S-924D §1, probe l.410): given `α > 0`, `H ≥ 0` and `s₁ < t < s₂`,
some `0 < α' ≤ α` has `α⁻¹ ≤ α'⁻¹`, `H ≤ α'⁻¹`, `s₁ ≤ t - α'` and `t + α' ≤ s₂`. Arithmetic.
V-9: no correction bears on this step. Label P. -/
theorem exists_small_param {α : ℝ} (hα : 0 < α) (H : ℝ≥0) {s₁ t s₂ : ℝ} (h₁ : s₁ < t)
    (h₂ : t < s₂) :
    ∃ α' : ℝ, 0 < α' ∧ α' ≤ α ∧ α⁻¹ ≤ α'⁻¹ ∧ (H : ℝ) ≤ α'⁻¹ ∧ s₁ ≤ t - α' ∧ t + α' ≤ s₂ := by
  have hH0 : (0 : ℝ) ≤ H := H.2
  set α' : ℝ := min (min α ((H : ℝ) + 1)⁻¹) (min (t - s₁) (s₂ - t)) with hα'
  have hpos : 0 < α' :=
    lt_min (lt_min hα (inv_pos.2 (by linarith))) (lt_min (by linarith) (by linarith))
  have h1 : α' ≤ α := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : α' ≤ ((H : ℝ) + 1)⁻¹ := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : α' ≤ t - s₁ := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : α' ≤ s₂ - t := (min_le_right _ _).trans (min_le_right _ _)
  have h5 := inv_anti₀ hpos h2
  rw [inv_inv] at h5
  exact ⟨α', hpos, h1, inv_anti₀ hpos h1, by linarith, by linarith, by linarith⟩

/-- **An `RStarMember` along `id` of a reindexed setting is a member along `τ ∘ ns`** (Theorem
9.24, B7, the uniformity clause of Lemma 9.23 used at l.6266 and l.6271; S-924D §1, probe l.428).
From `RStarMember` of the family `P ∘ Option.map τ` along `id`, at the centre `c` (distance `0`)
and the time `t(z)`: a strictly increasing `ns`, an atlas member over `τ ∘ ns`
(`ConvergenceChart.ofMapMap` flattens the double reindex), coordinates `(c, t(z))` of `z`, and
the bounds of Definition 9.20 at scale `ρ` eventually near them, as
`isSmoothAt_of_forall_subseq_member` asks. V-9: no correction bears on this step. Label P. -/
theorem RStarMember.exists_member_flat {τ : ℕ → ℕ} {z : (P none).flow.SpaceTime}
    {rStar ρ : ℝ} (hr : 0 < rStar)
    (h : RStarMember (fun o => P (o.map τ)) (C.reindex (Option.map τ)) J z rStar ρ id) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∃ K : ConvergenceChart (fun o => P (o.map (τ ∘ ns))) (C.reindex (Option.map (τ ∘ ns))) J,
      ∃ (p : K.lim.Carrier) (t : K.lim.times), K.lim.toSpaceTime (p, t) = z ∧
        ∃ α : ℝ, 0 < α ∧ ∀ᶠ y in 𝓝 (p, (t : ℝ)) ×ˢ (atTop : Filter ℕ),
          ((K.chart y.2).toChartFlow (K.toCarrier y.2 y.1.1) y.1.2).Bounds ρ α ∧
            Icc (y.1.2 - ρ ^ 2) (y.1.2 + ρ ^ 2) ⊆ (K.chart y.2).openTimes := by
  obtain ⟨ns, hns, K, c, hT, hc, -, -, hB⟩ := h
  have ht : (z.time : ℝ) ∈ Ioo ((z.time : ℝ) - rStar ^ 2) (z.time + rStar ^ 2) := by
    have := pow_pos hr 2
    exact ⟨by linarith, by linarith⟩
  exact ⟨ns, hns, ConvergenceChart.ofMapMap (σ := τ) (ns := id ∘ ns) K, c, ⟨_, hT.1⟩, hc,
    hB c (by rw [riemannianEDistOf_self]; exact ENNReal.ofReal_pos.2 (by linarith)) _ ht⟩

/-- **B7: `P°(x; D, -T⁻, T) ⊆ R*` of the original sequence** (Theorem 9.24, the inclusion
`P_∞ ⊂ R*` of its conclusion, TeX l.6204–6206, proved at l.6266 and l.6270–6271, where the proof
returns from the subsequence to the original sequence; scout S-924D §1, probe l.449). Given the
cap (no greatest time of `I^∞` lies below `t(x) + T`; B6's headline, the replacement of `T⁺` at
l.6229 under V-9 Claim 2) and the uniform clause (U) of B6's headline (S-924D, route A), every
point of `P°(x; D, -T⁻, T)` is in `R*` of the original sequence. Route: the margins below
(`Setting.leftOpen`) and above (the cap, `exists_gt_of_not_isGreatest`); `exists_small_param`
shrinks (U)'s `α`; `exists_rStarMember` fixes `ρ` and `r*` before the subsequence `σ`; for each
`σ`, (U) gives `ψ` and a witness over `σ ∘ ψ`, hence an `RStarMember` of the setting
`hS.comp_strictMono (hσ.comp hψ)` along `id`, which `RStarMember.exists_member_flat` turns into a
member over `(σ ∘ ψ) ∘ ns`; `isSmoothAt_of_forall_subseq_member` at scale `ρ`. Label P (the cap
and (U) are given). -/
theorem openParabolicNbhd_subset_smoothSet {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P) (d : ∀ n : ℕ, (P (some n)).flow.SpaceTime)
    (x : (P none).flow.regularPart) {D Tm T : ℝ}
    (hcap : ∀ tm, IsGreatest (P none).times tm →
      ((x : (P none).flow.SpaceTime).time : ℝ) + T ≤ tm)
    (hU : ∀ z ∈ Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd x D Tm T,
      ∃ α : ℝ, 0 < α ∧ ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∃ wit : Witness (P := fun o => P (o.map (σ ∘ ψ))) (C.reindex (Option.map (σ ∘ ψ))) J
          (fun o => hI (o.map (σ ∘ ψ))) (fun o => hIn (o.map (σ ∘ ψ)))
          (fun o => hcompat (o.map (σ ∘ ψ))) z,
          α ≤ wit.scale ∧ wit.scale ≤ α⁻¹ ∧
          ENNReal.ofReal α ≤ liminf (fun n => regularBallVolume (P := fun o => P (o.map (σ ∘ ψ)))
            (fun o => hI (o.map (σ ∘ ψ))) (fun o => hIn (o.map (σ ∘ ψ)))
            (fun o => hcompat (o.map (σ ∘ ψ))) (some n) (wit.point n) wit.scale) atTop ∧
          ∀ᶠ n in atTop, α ≤ nonterminalDensity (hI ((some n).map (σ ∘ ψ)))
            (P ((some n).map (σ ∘ ψ))).conjugate (wit.point n)) :
    Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd x D Tm T ⊆
      smoothSet C J hI hIn hcompat := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨α, hα, hU'⟩ := hU _ ⟨z, hz, rfl⟩
  have hbelowP : ¬ IsGreatest (P none).times ((z : (P none).flow.SpaceTime).time : ℝ) :=
    fun hg => (not_le.2 hz.2.2) (hcap _ hg)
  have hbelow : ¬ IsGreatest (I none) ((z : (P none).flow.SpaceTime).time : ℝ) :=
    fun hg => hbelowP ⟨hS.fullyDefined none hg.1, fun s hs => hg.2 ((P none).subset hs)⟩
  have hzI : ((z : (P none).flow.SpaceTime).time : ℝ) ∈ I none :=
    (P none).subset (z : (P none).flow.SpaceTime).time.2
  obtain ⟨s₁, hs₁, hs₁z⟩ := hS.leftOpen none _ hzI
  obtain ⟨s₂, hs₂, hzs₂⟩ := exists_gt_of_not_isGreatest hzI hbelow
  obtain ⟨α', hα', hα'α, hinv, hH, hlo, hhi⟩ := exists_small_param hα H hs₁z hzs₂
  obtain ⟨rStar, ρ, hr, hρ, hmem⟩ := exists_rStarMember.{u, v} H hα'
  refine isSmoothAt_of_forall_subseq_member hS hI hIn hcompat _ hbelow d hρ fun σ hσ => ?_
  obtain ⟨ψ, hψ, wit, h1, h2, h3, h4⟩ := hU' σ hσ
  have hR := hmem (fun o => P (o.map (σ ∘ ψ))) (C.reindex (Option.map (σ ∘ ψ))) J
    (hS.comp_strictMono (hσ.comp hψ)) (fun o => hI (o.map (σ ∘ ψ)))
    (fun o => hIn (o.map (σ ∘ ψ))) (fun o => hcompat (o.map (σ ∘ ψ))) _ wit
    (hα'α.trans h1) (h2.trans hinv) hH ((ENNReal.ofReal_le_ofReal hα'α).trans h3)
    (h4.mono fun _ hn => hα'α.trans hn) ⟨s₁, hs₁, hlo⟩ ⟨s₂, hs₂, hhi⟩ id strictMono_id
  obtain ⟨ns, hns, K, p, t, hpt, hB⟩ := RStarMember.exists_member_flat hr hR
  exact ⟨ψ ∘ ns, hψ.comp hns, K, p, t, hpt, hB⟩

end Bamler.MetricFlow.SmoothConvergence

end
