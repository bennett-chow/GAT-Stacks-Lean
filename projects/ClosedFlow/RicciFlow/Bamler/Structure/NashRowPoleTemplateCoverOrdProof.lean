/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashRowPoleStratumCoverProof

/-! # Child (b″): the per-row template cover on an order-connected row

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Prop_prelim_quanti_strat_XX` (b)
(l.4919–4923), row half: Prop 15.21 with Prop 15.22, Prop 15.12 and Bamler I's basic covering
on each row.

The frozen `NashRowPoleTemplateCoverStatement'` (child (b) of
`NashRowPoleStratumCoverProof.lean`) quantifies over an arbitrary time set `I`; a cell
`P*(p; ρ'σ/8)` needs `t(p) - (ρ'σ/8)²` to be a row time, which fails when the row times are not
an interval (static flat torus, `I = {top - 1/16, top}`, `ε = 1/2`, `σ = 0.4`). This file states
the add-only sibling with `P.times.OrdConnected` and closes the consumers over it.

* `NashRowPoleTemplateCoverStatement''` (child (b″)): child (b) for order-connected rows.
* `nashRowPoleStratumCover'_of_template''`: child (ii) `NashRowPoleStratumCoverStatement'` over
  (b″); order-connectedness of each row comes from `Setting.ordConnected_times`. Corollaries U1a
  (`nashRowStratumRowCover'_of_template''`) and U1 (`nashRowStratumCover'_of_template''`).
* `MetricFlow.mem_parabolicNeighborhood_double_of_mem`: two points of `P*(q; r, r², r²)` are in
  each other's `P*(·; 2r, 4r², 4r²)` (recentring).
* `NashSupportRow'.exists_templateCover_of_eq` and `nashRowPoleTemplateCover''` (**(b″) proved**):
  the template `exists_finset_refined_strong_cover_of_ricciFlowOn` in the row flow (anchor
  `min(top - τ₀, s - ε²/4)`, `A = B`, ratio `ρ'/2`), membership in its `Q` through
  `wassersteinOnePrimal_conjugate_kernel_eq_of_eq`, one admissible centre per cell, and the
  transfer back by `mem_parabolicNeighborhood_ofConjugateHeatFlowSupport_iff`.
* `nashRowPoleStratumCover'`, `nashRowStratumRowCover'`, `nashRowStratumCover'`: (ii), U1a and U1
  with no hypotheses.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlow.Correspondence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology Manifold ContDiff ENNReal NNReal

universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

variable (E) in
/-- **Child (b″): the per-row template cover on an order-connected row** (Bamler III Prop 15.21
with Prop 15.22, Prop 15.12 and Bamler I's basic covering, in one row). This is
`NashRowPoleTemplateCoverStatement'` with the extra hypothesis that the row times
`P.times` form an interval. For a support row `ρ` of a pair `P`, a row time `s` with
`s - ε²/4` a row time, `Tm = top - s`, `B ≥ 0`, `ρ' ∈ (0, 1]` and `σ ∈ (0, ε)`, the row points
`z` in the row stratum with `s ≤ t(z)` and `d_{W₁}^s(μ_s, ν_{z; s}) < B` are covered by cells
`P*(p; ρ'σ/8)` of the row pair with at most `C(Y₀, τ₀, B, Tm, ε, ρ'/2) σ^{-m-ε}` centres, `C`
the template constant.

*Why true.* As for (b): the template in the row flow with anchor `min(top - τ₀, s - ε²/4)` and
`A = B`, recentred at one admissible `z_q` per cell, `2r = ρ'σ/8`; the base
`t(z_q) - 4r² ∈ [s - ε²/4, t(z_q)]` is a row time by order-connectedness
(`4r² ≤ σ²/64 < ε²/4`). -/
def NashRowPoleTemplateCoverStatement'' : Prop :=
  ∀ {I : Set ℝ} (P : MetricFlowPair.{u} I), P.times.OrdConnected →
    ∀ (τ₀ Y₀ : ℝ) (hτ₀ : 0 < τ₀)
    (ρ : NashSupportRow'.{u} E τ₀ Y₀ P) (m : ℕ) (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (s : ℝ), s - ε ^ 2 / 4 ∈ P.times → s ∈ P.times →
    ∀ (B ρ' Tm : ℝ≥0) (hρ' : (ρ' : ℝ) ∈ Ioc (0 : ℝ) 1), (Tm : ℝ) = ρ.top - s →
    ∀ σ : ℝ≥0, (σ : ℝ) ∈ Ioo (0 : ℝ) ε →
      ∃ c : Finset P.flow.SpaceTime,
        (c.card : ℝ) ≤ continuousRefinedBufferedStrongCoverConstant (Module.finrank ℝ E)
          (((Y₀, ⟨τ₀, hτ₀⟩), (B, Tm, 0), ⟨ε, hε.1⟩), ⟨(ρ' : ℝ) / 2, half_pos hρ'.1⟩) *
          (σ : ℝ) ^ (-(m : ℝ) - ε) ∧
        ∀ z : P.flow.SpaceTime,
          (ρ.point z, (z.time : ℝ)) ∈ scaleNormalizedStrongQuantitativeStratum
            ρ.toNashSupportRow.solution ρ.kernel ε m σ (ENNReal.ofReal ε) →
          ∀ (hs : s ∈ P.times) (hsz : (⟨s, hs⟩ : P.times) ≤ z.time),
            wassersteinOnePrimal (P.conjugate.probability ⟨s, hs⟩)
              (P.flow.kernelProbability ⟨s, hs⟩ z.time hsz z.point) < (B : ℝ≥0∞) →
            ∃ p ∈ c, ∃ hp : (p.time : ℝ) - (((ρ' * σ) / 8) ^ 2 : ℝ≥0) ∈ P.times,
              z ∈ P.flow.parabolicNeighborhood p ((ρ' * σ) / 8)
                (((ρ' * σ) / 8) ^ 2) (((ρ' * σ) / 8) ^ 2) hp

/-- **Recentring in a P-star cell.** If `y` and `z` both lie in `P*(q; r, r², r²)`, then `y` lies
in `P*(z; R, R², R²)` for `R = 2r`: the base `t(z) - 4r²` is below `t(q) - r²`, and
`W₁`-monotonicity with the triangle inequality bound the distance by `r + r`. -/
theorem _root_.Bamler.MetricFlow.mem_parabolicNeighborhood_double_of_mem {J : Set ℝ}
    (F : MetricFlow.{u} J) (q y z : F.SpaceTime) (r R : ℝ≥0) (hR : r + r = R)
    (hq : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ J) (hz : (z.time : ℝ) - (R ^ 2 : ℝ≥0) ∈ J)
    (hy : y ∈ F.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hq)
    (hzq : z ∈ F.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hq) :
    y ∈ F.parabolicNeighborhood z R (R ^ 2) (R ^ 2) hz := by
  subst hR
  obtain ⟨hyl, hyu, hyc⟩ := hy
  obtain ⟨hzl, hzu, hzc⟩ := hzq
  let b : J := ⟨(q.time : ℝ) - (r ^ 2 : ℝ≥0), hq⟩
  let b' : J := ⟨(z.time : ℝ) - ((r + r) ^ 2 : ℝ≥0), hz⟩
  have hr2 : (((r + r) ^ 2 : ℝ≥0) : ℝ) = 4 * ((r ^ 2 : ℝ≥0) : ℝ) := by push_cast; ring
  have hr0 : (0 : ℝ) ≤ ((r ^ 2 : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hzl' : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ≤ z.time := hzl
  have hb'b : b' ≤ b := by
    change (z.time : ℝ) - ((r + r) ^ 2 : ℝ≥0) ≤ (q.time : ℝ) - (r ^ 2 : ℝ≥0)
    rw [hr2]
    linarith
  have hbq : b ≤ q.time := sub_le_self _ (NNReal.coe_nonneg _)
  refine ⟨hb'b.trans hyl, ?_, ?_⟩
  · have hyl' : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ≤ y.time := hyl
    rw [hr2]
    linarith
  · have hmono := F.wassersteinOnePrimal_kernel_mono_of_terminal_times b' b z.time y.time hb'b
      hzl hyl z.point y.point
    have hzc' := hzc
    rw [wassersteinOnePrimal_comm] at hzc'
    refine hmono.trans_lt ?_
    calc _ ≤ _ := wassersteinOnePrimal_triangle _ (F.kernelProbability b q.time hbq q.point) _
      _ < (r : ℝ≥0∞) + r := ENNReal.add_lt_add hzc' hyc
      _ = ((r + r : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_add r r).symm

namespace NashSupportRow'

variable {τ₀ Y₀ : ℝ} {I : Set ℝ} {P : MetricFlowPair.{u} I}

/-- **The per-row template cover for a pair equal to the restricted support pair**, with any
point map `pt` agreeing with the inclusion. This is `NashRowPoleTemplateCoverStatement''` for
`P' = ρ.supportPair`; see its docstring for the argument. -/
theorem exists_templateCover_of_eq (ρ : NashSupportRow'.{u} E τ₀ Y₀ P)
    {P' : MetricFlowPair.{u} I} (hP' : P' = ρ.supportPair) (pt : P'.flow.SpaceTime → ρ.M)
    (hpt : ∀ (z : P'.flow.SpaceTime) (z' : ρ.supportPair.flow.SpaceTime), HEq z z' →
      pt z = z'.point.val)
    (hord : P'.times.OrdConnected) (hτ₀ : 0 < τ₀) (m : ℕ) (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (s : ℝ) (hs₀ : s - ε ^ 2 / 4 ∈ P'.times) (hs : s ∈ P'.times)
    (B ρ' Tm : ℝ≥0) (hρ' : (ρ' : ℝ) ∈ Ioc (0 : ℝ) 1) (hTm : (Tm : ℝ) = ρ.top - s)
    (σ : ℝ≥0) (hσ : (σ : ℝ) ∈ Ioo (0 : ℝ) ε) :
    ∃ c : Finset P'.flow.SpaceTime,
      (c.card : ℝ) ≤ continuousRefinedBufferedStrongCoverConstant (Module.finrank ℝ E)
        (((Y₀, ⟨τ₀, hτ₀⟩), (B, Tm, 0), ⟨ε, hε.1⟩), ⟨(ρ' : ℝ) / 2, half_pos hρ'.1⟩) *
        (σ : ℝ) ^ (-(m : ℝ) - ε) ∧
      ∀ z : P'.flow.SpaceTime,
        (pt z, (z.time : ℝ)) ∈ scaleNormalizedStrongQuantitativeStratum
          ρ.toNashSupportRow.solution ρ.kernel ε m σ (ENNReal.ofReal ε) →
        ∀ (hs : s ∈ P'.times) (hsz : (⟨s, hs⟩ : P'.times) ≤ z.time),
          wassersteinOnePrimal (P'.conjugate.probability ⟨s, hs⟩)
            (P'.flow.kernelProbability ⟨s, hs⟩ z.time hsz z.point) < (B : ℝ≥0∞) →
          ∃ p ∈ c, ∃ hp : (p.time : ℝ) - (((ρ' * σ) / 8) ^ 2 : ℝ≥0) ∈ P'.times,
            z ∈ P'.flow.parabolicNeighborhood p ((ρ' * σ) / 8)
              (((ρ' * σ) / 8) ^ 2) (((ρ' * σ) / 8) ^ 2) hp := by
  classical
  subst hP'
  have hptv : ∀ z, pt z = z.point.val := fun z => hpt z z HEq.rfl
  obtain rfl : s = ρ.top - Tm := by linarith
  let O := metricFlowOfRicciFlowOn ρ.ordConnected ρ.isRicciFlowOn ρ.isKernel
  have hε2 : 0 < ε ^ 2 / 4 := by have := hε.1; positivity
  -- the anchor of the template
  have ha : min (ρ.top - τ₀) (ρ.top - Tm - ε ^ 2 / 4) ∈ ρ.D := by
    rcases min_choice (ρ.top - τ₀) (ρ.top - Tm - ε ^ 2 / 4) with h | h <;> rw [h]
    exacts [ρ.noncollapsed_mem, hs₀.2]
  have hρ2 : ((ρ' / 2 : ℝ≥0) : ℝ) ∈ Ioc (0 : ℝ) 1 := by
    rw [NNReal.coe_div, NNReal.coe_two]
    exact ⟨half_pos hρ'.1, by linarith [hρ'.2]⟩
  obtain ⟨c₀, -, hcard, hcov⟩ := exists_finset_refined_strong_cover_of_ricciFlowOn
    ρ.toNashSupportRow.solution ρ.ordConnected (fun _ h => h) ρ.isRicciFlowOn ρ.isKernel
    ρ.isGreatest ha ρ.pole m B Tm σ (ρ' / 2) hε hσ hρ2 hτ₀ ρ.noncollapsed
    (min_le_left _ _) (min_le_right _ _)
  have e : (⟨((ρ' / 2 : ℝ≥0) : ℝ), hρ2.1⟩ : Ioi (0 : ℝ)) = ⟨(ρ' : ℝ) / 2, half_pos hρ'.1⟩ :=
    Subtype.ext (by simp)
  rw [e] at hcard
  -- the row flow and the support pair have the same `W₁` distances
  have hW := fun (z : ρ.supportPair.flow.SpaceTime) (hs' : ρ.top - (Tm : ℝ) ∈ ρ.supportPair.times)
      (hsz : (⟨ρ.top - Tm, hs'⟩ : ρ.supportPair.times) ≤ z.time) =>
    ρ.wassersteinOnePrimal_conjugate_kernel_eq_of_eq rfl z (pt z) (hpt z) ⟨_, hs'⟩ hsz
  let ι : ρ.supportPair.flow.SpaceTime → O.SpaceTime := fun z =>
    ⟨⟨z.time, z.time.2.2⟩, z.point.val⟩
  let Adm : ρ.supportPair.flow.SpaceTime → Prop := fun z =>
    (pt z, (z.time : ℝ)) ∈ scaleNormalizedStrongQuantitativeStratum
        ρ.toNashSupportRow.solution ρ.kernel ε m σ (ENNReal.ofReal ε) ∧
      ∃ (hs' : ρ.top - (Tm : ℝ) ∈ ρ.supportPair.times)
        (hsz : (⟨ρ.top - Tm, hs'⟩ : ρ.supportPair.times) ≤ z.time),
        wassersteinOnePrimal (ρ.supportPair.conjugate.probability ⟨_, hs'⟩)
          (ρ.supportPair.flow.kernelProbability ⟨_, hs'⟩ z.time hsz z.point) < (B : ℝ≥0∞)
  let r : ℝ≥0 := ρ' / 2 * (σ / 8)
  -- admissible points lie in the template's `Q`
  have hcell : ∀ z, Adm z → ∃ q ∈ c₀, ∃ hq : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ ρ.D,
      ι z ∈ O.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hq := by
    rintro z ⟨hz, hs', hsz, hlt⟩
    refine hcov (ι z) ⟨?_, ?_⟩
    · have h : (z.point.val, (z.time : ℝ)) ∈ scaleNormalizedStrongQuantitativeStratum
          ρ.toNashSupportRow.solution ρ.kernel ε m σ (ENNReal.ofReal ε) := by
        rw [← hptv]
        exact hz
      exact h
    · have h := (hW z hs' hsz).symm.trans_lt hlt
      rw [hptv] at h
      refine ⟨hsz, ?_, h⟩
      change (z.time : ℝ) ≤ ρ.top + ((0 : ℝ≥0) : ℝ)
      rw [NNReal.coe_zero, add_zero]
      exact ρ.isGreatest.2 z.time.2.2
  -- one admissible point per template cell
  let Good : O.SpaceTime → Prop := fun q => ∃ z, Adm z ∧
    ∃ hq : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ ρ.D, ι z ∈ O.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hq
  let c₁ := c₀.filter Good
  let pick : {q // q ∈ c₁} → ρ.supportPair.flow.SpaceTime := fun q =>
    (Finset.mem_filter.1 q.2).2.choose
  have hpick : ∀ q : {q // q ∈ c₁}, Adm (pick q) ∧
      ∃ hq : ((q : O.SpaceTime).time : ℝ) - (r ^ 2 : ℝ≥0) ∈ ρ.D,
        ι (pick q) ∈ O.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hq :=
    fun q => (Finset.mem_filter.1 q.2).2.choose_spec
  have hrR : r + r = ρ' * σ / 8 := NNReal.eq (by push_cast [r]; ring)
  have hRε : ((((ρ' * σ / 8) ^ 2 : ℝ≥0)) : ℝ) ≤ ε ^ 2 / 4 := by
    push_cast
    have h1 : (ρ' : ℝ) * σ ≤ σ := mul_le_of_le_one_left σ.coe_nonneg hρ'.2
    have h2 : 0 ≤ (ρ' : ℝ) * σ := by positivity
    nlinarith [hσ.1, hσ.2, hε.1]
  refine ⟨c₁.attach.image pick, ?_, ?_⟩
  · have h1 : (c₁.attach.image pick).card ≤ c₀.card :=
      Finset.card_image_le.trans ((Finset.card_attach).trans_le (Finset.card_filter_le _ _))
    exact (Nat.cast_le.2 h1).trans hcard
  · intro z hz hs' hsz hlt
    have hadm : Adm z := ⟨hz, hs', hsz, hlt⟩
    obtain ⟨q, hq₀, hq, hzq⟩ := hcell z hadm
    have hqc : q ∈ c₁ := Finset.mem_filter.2 ⟨hq₀, z, hadm, hq, hzq⟩
    obtain ⟨⟨-, hps, hpsz, -⟩, hq', hpq⟩ := hpick ⟨q, hqc⟩
    have hpt0 : ρ.top - (Tm : ℝ) ≤ ((pick ⟨q, hqc⟩).time : ℝ) := hpsz
    have hp : (((pick ⟨q, hqc⟩).time : ℝ)) - (((ρ' * σ) / 8) ^ 2 : ℝ≥0) ∈ ρ.supportPair.times :=
      hord.out hs₀ (pick ⟨q, hqc⟩).time.2
        ⟨by linarith, sub_le_self _ (NNReal.coe_nonneg _)⟩
    refine ⟨pick ⟨q, hqc⟩, Finset.mem_image.2 ⟨⟨q, hqc⟩, Finset.mem_attach _ _, rfl⟩, hp, ?_⟩
    exact (mem_parabolicNeighborhood_ofConjugateHeatFlowSupport_iff
      (O.conjugateHeatKernelOfGreatest ρ.isGreatest ρ.pole)
      ⟨⟨(pick ⟨q, hqc⟩).time, (pick ⟨q, hqc⟩).time.2.2⟩, (pick ⟨q, hqc⟩).point⟩
      ⟨⟨z.time, z.time.2.2⟩, z.point⟩ _ _ _ hp.2).2
      (Bamler.MetricFlow.mem_parabolicNeighborhood_double_of_mem O q (ι z) (ι (pick ⟨q, hqc⟩))
        r _ hrR hq' hp.2 hzq hpq)

end NashSupportRow'

/-- **Child (b″), proved**: the per-row template cover on an order-connected row
(`NashRowPoleTemplateCoverStatement''`), from `NashSupportRow'.exists_templateCover_of_eq` with
`realize`. -/
theorem nashRowPoleTemplateCover'' : NashRowPoleTemplateCoverStatement''.{u} E := by
  intro I P hord τ₀ Y₀ hτ₀ ρ m ε hε s hs₀ hs B ρ' Tm hρ' hTm σ hσ
  exact ρ.exists_templateCover_of_eq ρ.realize.1 ρ.point ρ.realize.2 hord hτ₀ m ε hε s hs₀ hs
    B ρ' Tm hρ' hTm σ hσ

/-- **Child (ii) over the order-connected per-row template cover.** As
`nashRowPoleStratumCover'_of_template`; each row's times are an interval by
`Setting.ordConnected_times`. -/
theorem nashRowPoleStratumCover'_of_template''
    (htemp : NashRowPoleTemplateCoverStatement''.{u} E) :
    NashRowPoleStratumCoverStatement'.{u} E := by
  intro I P A C W hS τ₀ Y₀ hτ₀ ρ hTop m hm ε hε s hs₀ hs B ρ' hρ'
  obtain ⟨T, hT⟩ := hTop
  obtain ⟨C₀, hC₀, hbd⟩ := exists_bound_continuousRefinedBufferedStrongCoverConstant
    (Module.finrank ℝ E) Y₀ ⟨τ₀, hτ₀⟩ ⟨ε, hε.1⟩ ⟨(ρ' : ℝ) / 2, half_pos hρ'.1⟩ B
    (Real.toNNReal (T - s))
  refine ⟨C₀, hC₀, fun σ hσ => ?_⟩
  have hε2 : 0 ≤ ε ^ 2 / 4 := by positivity
  have hwin : Icc (s - ε ^ 2 / 4) s ⊆ (P none).times :=
    (hS.ordConnected_times none).out hs₀ hs
  have hrows : ∀ᶠ k in atTop, Icc (s - ε ^ 2 / 4) s ⊆ I (some k) :=
    (hS.converges _ _ (hwin.trans (P none).subset)).2.1.mono fun _ hk => hk.1
  filter_upwards [hrows] with k hk
  have hsk : s ∈ (P (some k)).times :=
    hS.fullyDefined (some k) (hk ⟨by linarith, le_rfl⟩)
  have hs₀k : s - ε ^ 2 / 4 ∈ (P (some k)).times :=
    hS.fullyDefined (some k) (hk ⟨le_rfl, by linarith⟩)
  have hstop : s ≤ (ρ k).top :=
    (ρ k).isGreatest.2 ((ρ k).ambient_subset ((P (some k)).subset hsk))
  obtain ⟨c, hcard, hc⟩ := htemp (P (some k)) (hS.ordConnected_times (some k)) τ₀ Y₀ hτ₀
    (ρ k) m ε hε s hs₀k hsk B ρ'
    (⟨(ρ k).top - s, sub_nonneg.2 hstop⟩ : ℝ≥0) hρ' rfl σ hσ
  refine ⟨c, hcard.trans ?_, hc⟩
  have hσpos : 0 < (σ : ℝ) ^ (-(m : ℝ) - ε) := Real.rpow_pos_of_pos hσ.1 _
  have hTs : 0 ≤ T - s := by linarith [hT k]
  refine mul_le_mul_of_nonneg_right (hbd _ (NNReal.coe_le_coe.1 ?_)) hσpos.le
  rw [Real.coe_toNNReal _ hTs]
  exact show (ρ k).top - s ≤ T - s by linarith [hT k]

/-- **U1a over child (b″)** (`NashRowStratumRowCoverStatement'`). -/
theorem nashRowStratumRowCover'_of_template''
    (htemp : NashRowPoleTemplateCoverStatement''.{u} E) :
    NashRowStratumRowCoverStatement'.{u} E :=
  nashRowStratumRowCover'_of_children (nashRowPoleStratumCover'_of_template'' htemp)

/-- **U1 over child (b″)** (`NashRowStratumCoverStatement'`). -/
theorem nashRowStratumCover'_of_template''
    (htemp : NashRowPoleTemplateCoverStatement''.{u} E) :
    NashRowStratumCoverStatement'.{u} E :=
  nashRowStratumCover'_of_rowCover (nashRowStratumRowCover'_of_template'' htemp)

/-- **Child (ii), proved** (`NashRowPoleStratumCoverStatement'`). -/
theorem nashRowPoleStratumCover' : NashRowPoleStratumCoverStatement'.{u} E :=
  nashRowPoleStratumCover'_of_template'' nashRowPoleTemplateCover''

/-- **U1a, proved** (`NashRowStratumRowCoverStatement'`). -/
theorem nashRowStratumRowCover' : NashRowStratumRowCoverStatement'.{u} E :=
  nashRowStratumRowCover'_of_template'' nashRowPoleTemplateCover''

/-- **U1, proved** (`NashRowStratumCoverStatement'`). -/
theorem nashRowStratumCover' : NashRowStratumCoverStatement'.{u} E :=
  nashRowStratumCover'_of_template'' nashRowPoleTemplateCover''

end RicciFlow.Bamler.Structure
