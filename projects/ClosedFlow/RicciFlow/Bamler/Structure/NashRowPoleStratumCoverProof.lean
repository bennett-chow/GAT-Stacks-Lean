/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashRowStratumRowCoverSplit
import RicciFlow.Bamler.Structure.RefinedOriginalStrongStratumCover

/-! # Child (ii) `NashRowPoleStratumCoverStatement'` over one per-row template cover

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Prop_prelim_quanti_strat_XX` (b)
(l.4919–4923), row half: Prop 15.21 with Prop 15.22, Prop 15.12 and Bamler I's basic covering
on each row, with one constant for all rows.

* `exists_bound_continuousRefinedBufferedStrongCoverConstant` (**proved**, child (a)): the
  template constant is bounded uniformly for `Tm ∈ [0, L]` (continuity on a compact set).
* `NashRowPoleTemplateCoverStatement'` (**child (b)**): one row at a time, the template
  `exists_finset_refined_strong_cover_of_ricciFlowOn` in the row flow with ratio `ρ'/2` and
  `Tm = top - s`, recentred at admissible row points, gives cells `P*(p; ρ'σ/8)` of the row
  pair with the template constant.
* `nashRowPoleStratumCover'_of_template`: child (ii) over (b), with corollaries U1a
  (`nashRowStratumRowCover'_of_template`) and U1 (`nashRowStratumCover'_of_template`).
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

/-- **Child (a), proved: the template constant is bounded in `Tm ∈ [0, L]`.** The constant is
continuous, so its image of the compact interval `[0, L]` of `ℝ≥0` is bounded above. -/
theorem exists_bound_continuousRefinedBufferedStrongCoverConstant (n : ℕ) (Y : ℝ)
    (τ₀ ε ρ : Ioi (0 : ℝ)) (B L : ℝ≥0) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ Tm : ℝ≥0, Tm ≤ L →
      continuousRefinedBufferedStrongCoverConstant n (((Y, τ₀), (B, Tm, 0), ε), ρ) ≤ C₀ := by
  let f : ℝ≥0 → ℝ := fun Tm =>
    continuousRefinedBufferedStrongCoverConstant n (((Y, τ₀), (B, Tm, 0), ε), ρ)
  have hf : Continuous f :=
    (continuousRefinedBufferedStrongCoverConstant n).continuous.comp (by fun_prop)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := L)).bddAbove_image hf.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun Tm hTm =>
    le_max_of_le_left (hC ⟨Tm, ⟨zero_le, hTm⟩, rfl⟩)⟩

variable (E) in
/-- **Child (b): the per-row template cover, recentred at row points** (Bamler III Prop 15.21
with Prop 15.22, Prop 15.12 and Bamler I's basic covering, in one row). For a support row `ρ` of
a pair `P`, a row time `s` with `s - ε²/4` a row time, `Tm = top - s`, `B ≥ 0`,
`ρ' ∈ (0, 1]` and `σ ∈ (0, ε)`, the row points `z` in the row stratum with `s ≤ t(z)` and
`d_{W₁}^s(μ_s, ν_{z; s}) < B` are covered by cells `P*(p; ρ'σ/8)` of the row pair with at most
`C(Y₀, τ₀, B, Tm, ε, ρ'/2) σ^{-m-ε}` centres, `C` the template constant.

*Why true.* `a = min(top - τ₀, s - ε²/4)` lies in the row domain (`noncollapsed_mem`,
`ambient_subset`). Apply `exists_finset_refined_strong_cover_of_ricciFlowOn` in the row flow
(pole at `top`, `-Y₀ ≤ 𝒩_{pole}(τ₀)` from `noncollapsed`) with `A = B`, `Tm`, the anchor `a` and
ratio `ρ'/2`: cells `P*(q; r)`, `r = ρ'σ/16`. By `realize` and
`wassersteinOnePrimal_conjugate_kernel_eq`, `ρ.point z` (at time `t(z)`) lies in the template's
`Q`. Recentre: for each template cell meeting the image of an admissible `z`, choose one such
`z_q`; for two points `y, z_q` of `P*(q; r)`, `|t(y) - t(z_q)| ≤ 2r²` and `W₁`-monotonicity from
`t(q) - r²` down to `t(z_q) - 4r²` gives `y ∈ P*(z_q; 2r, 4r², 4r²)` with `2r = ρ'σ/8`; and
`t(z_q) - 4r² ≥ s - σ²/64 > s - ε²/4` is a row time (order-connectedness). The support pair and
the row flow have the same `W₁` distances (`wassersteinOnePrimal_map_eq_of_complete_source`). -/
def NashRowPoleTemplateCoverStatement' : Prop :=
  ∀ {I : Set ℝ} (P : MetricFlowPair.{u} I) (τ₀ Y₀ : ℝ) (hτ₀ : 0 < τ₀)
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

/-- **Child (ii) over the per-row template cover.** Eventually `[s - ε²/4, s]` consists of row
times; `Tm_k = top_k - s ∈ [0, T - s]`, and the template constant is bounded on that interval
by child (a). -/
theorem nashRowPoleStratumCover'_of_template
    (htemp : NashRowPoleTemplateCoverStatement'.{u} E) :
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
  obtain ⟨c, hcard, hc⟩ := htemp (P (some k)) τ₀ Y₀ hτ₀ (ρ k) m ε hε s hs₀k hsk B ρ'
    (⟨(ρ k).top - s, sub_nonneg.2 hstop⟩ : ℝ≥0) hρ' rfl σ hσ
  refine ⟨c, hcard.trans ?_, hc⟩
  have hσpos : 0 < (σ : ℝ) ^ (-(m : ℝ) - ε) := Real.rpow_pos_of_pos hσ.1 _
  have hTs : 0 ≤ T - s := by linarith [hT k]
  refine mul_le_mul_of_nonneg_right (hbd _ (NNReal.coe_le_coe.1 ?_)) hσpos.le
  rw [Real.coe_toNNReal _ hTs]
  exact show (ρ k).top - s ≤ T - s by linarith [hT k]

/-- **U1a over child (b)** (`NashRowStratumRowCoverStatement'`). -/
theorem nashRowStratumRowCover'_of_template
    (htemp : NashRowPoleTemplateCoverStatement'.{u} E) :
    NashRowStratumRowCoverStatement'.{u} E :=
  nashRowStratumRowCover'_of_children (nashRowPoleStratumCover'_of_template htemp)

/-- **U1 over child (b)** (`NashRowStratumCoverStatement'`). -/
theorem nashRowStratumCover'_of_template
    (htemp : NashRowPoleTemplateCoverStatement'.{u} E) :
    NashRowStratumCoverStatement'.{u} E :=
  nashRowStratumCover'_of_rowCover (nashRowStratumRowCover'_of_template htemp)

end RicciFlow.Bamler.Structure
