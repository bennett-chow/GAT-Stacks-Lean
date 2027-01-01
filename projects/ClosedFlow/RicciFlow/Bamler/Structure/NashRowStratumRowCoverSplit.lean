/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashRowStratumCoverProof
import RicciFlow.Bamler.Structure.NashFloorRow

/-! # Child U1a (`NashRowStratumRowCoverStatement'`) over the pole transfer and the pole cover

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Prop_prelim_quanti_strat_XX` (b)
(l.4919–4923), the row half: Prop 15.21 with Prop 15.22, Prop 15.12 and Bamler I's basic
covering on the rows, with `Lem_conv_P_star` (l.4476) to move from `X_k` to the row pole.

* `NashRowPStarPoleTransferStatement'` (**proved**, `nashRowPStarPoleTransfer'`): for a limit
  time `s < t(X_∞) - Tm` there is `A'` with, eventually, `s` a row time and every point `z` of
  `P*(X_k; A, Tm, 0)` satisfying `d_{W₁}^s(μ^k_s, ν_{z; s}) < A + A'`, where `μ^k` is the
  distinguished conjugate heat flow of the row pair (in a restriction-branch row it is the
  conjugate heat kernel of the pole, so this is `z ∈ P*(p_k; A + A', top_k - s, 0)`).
* `NashRowPoleStratumCoverStatement'` (**child**): the template
  `exists_finset_refined_strong_cover_of_ricciFlowOn` on the support-pair restriction, with the
  pole piece `{z | d_{W₁}^s(μ^k_s, ν_{z; s}) < B}` and one constant for all rows.
* `nashRowStratumRowCover'_of_children`: U1a over the child. The limit time
  `s = v + ε²/4` with `v ∈ (s₁, t(X_∞) - Tm - ε²/4)` (left-openness) has `s - ε²/4` and `s` in
  the limit times and `s < t(X_∞) - Tm`.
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
/-- **The uniform pole transfer of `P*(X_k; A, Tm, 0)`** (Bamler III `Lem_conv_P_star`,
l.4476; Bamler I, Prop 9.4). For row points `X_k → X_∞` within the correspondence and a limit
time `s < t(X_∞) - Tm`, there is `A'` such that eventually `s` is a row time and every point `z`
of `P*(X_k; A, Tm, 0)` lies after `s` with `d_{W₁}^s(μ^k_s, ν_{z; s}) < A + A'`, `μ^k` the
distinguished conjugate heat flow of the row pair. In a restriction-branch row `μ^k` is the
conjugate heat kernel of the pole (`NashSupportRow'.wassersteinOnePrimal_conjugate_kernel_eq`),
so this is `P*(X_k; A, Tm, 0) ⊆ P*(p_k; A + A', top_k - s, 0)`.

*Why true.* The rows' distinguished measures converge within the correspondence, so
`d_{W₁}^s(μ^k_s, ν_{X_k; s}) < A'` eventually
(`exists_eventually_wassersteinOnePrimal_conjugate_kernel_lt`, as in
`nashSupportRowUniformNashFloor`); `W₁`-monotonicity from `t(X_k) - Tm` down to `s` and the
triangle inequality give the bound. -/
def NashRowPStarPoleTransferStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ),
    Setting P C W (bamlerHn (Module.finrank ℝ E)) →
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → (∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k))) →
    ∀ X : ∀ o, (P o).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W →
    ∀ (Ar Tm : ℝ≥0) (s : ℝ), s ∈ (P none).times → s < ((X none).time : ℝ) - Tm →
    ∃ A' : ℝ≥0, ∀ᶠ k in atTop, ∃ hs : s ∈ (P (some k)).times,
      ∀ z : (P (some k)).flow.SpaceTime,
        ∀ hb : ((X (some k)).time : ℝ) - Tm ∈ (P (some k)).times,
          z ∈ (P (some k)).flow.parabolicNeighborhood (X (some k)) Ar Tm 0 hb →
          ∃ hsz : (⟨s, hs⟩ : (P (some k)).times) ≤ z.time,
            wassersteinOnePrimal ((P (some k)).conjugate.probability ⟨s, hs⟩)
              ((P (some k)).flow.kernelProbability ⟨s, hs⟩ z.time hsz z.point) <
                ((Ar + A' : ℝ≥0) : ℝ≥0∞)

variable (E) in
/-- **Child: uniform row covers of the row strata in the pole piece** (the template
`exists_finset_refined_strong_cover_of_ricciFlowOn` on the support-pair restriction; Bamler III
Prop 15.21 with Prop 15.22, Prop 15.12 and Bamler I's basic covering). For restriction-branch
rows with bounded pole times, a limit time `s` with `s - ε²/4` and `s` limit times, `B ≥ 0`,
`m < n`, `ε ∈ (0, 1)` and `ρ' ∈ (0, 1]`, there is `C₀` such that for every `σ ∈ (0, ε)`, for
large `k`, the points `z` of row `k` in the row stratum with `s ≤ t(z)` and
`d_{W₁}^s(μ^k_s, ν_{z; s}) < B` are covered by the cells `P*(p; ρ'σ/8)` of at most
`C₀ σ^{-m-ε}` centres.

*Why true.* Eventually `[s - ε²/4, s]` consists of row times, so `a = min(top_k - τ₀, s - ε²/4)`
lies in the row domain `D_k`. Apply the template in the row flow `O_k` (pole `p_k` at `top_k`,
`-Y₀ ≤ 𝒩_{p_k}(τ₀)` from `noncollapsed`) with `A = B`, `Tm_k = top_k - s ∈ [0, T - s]`, the
anchor `a` and `ρ'/2`. By `realize` and `wassersteinOnePrimal_conjugate_kernel_eq` the row
point of each such `z` is in the template's `Q`; the template constant is continuous in `Tm`,
so its supremum over `[0, T - s]` serves every `k`. Recentre: for each template cell meeting the
image of an admissible `z`, choose one such `z_q`; any two points of a cell `P*(q; r)` satisfy
`y ∈ P*(z_q; 2r)` (`W₁`-monotonicity to the base `t(z_q) - 4r² ≤ t(q) - r²`), and
`t(z_q) - (2r)² ≥ s - ε²/4` is a row time; the support flow and `O_k` have the same `W₁`
distances (`wassersteinOnePrimal_map_eq_of_complete_source`). -/
def NashRowPoleStratumCoverStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ),
    Setting P C W (bamlerHn (Module.finrank ℝ E)) →
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ m : ℕ, m < Module.finrank ℝ E →
    ∀ ε : ℝ, ε ∈ Ioo (0 : ℝ) 1 →
    ∀ s : ℝ, s - ε ^ 2 / 4 ∈ (P none).times → s ∈ (P none).times →
    ∀ (B ρ' : ℝ≥0), (ρ' : ℝ) ∈ Ioc (0 : ℝ) 1 →
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ σ : ℝ≥0, (σ : ℝ) ∈ Ioo (0 : ℝ) ε →
      ∀ᶠ k in atTop, ∃ c : Finset (P (some k)).flow.SpaceTime,
        (c.card : ℝ) ≤ C₀ * (σ : ℝ) ^ (-(m : ℝ) - ε) ∧
        ∀ z : (P (some k)).flow.SpaceTime,
          ((ρ k).point z, (z.time : ℝ)) ∈ scaleNormalizedStrongQuantitativeStratum
            (ρ k).toNashSupportRow.solution (ρ k).kernel ε m σ (ENNReal.ofReal ε) →
          ∀ (hs : s ∈ (P (some k)).times) (hsz : (⟨s, hs⟩ : (P (some k)).times) ≤ z.time),
            wassersteinOnePrimal ((P (some k)).conjugate.probability ⟨s, hs⟩)
              ((P (some k)).flow.kernelProbability ⟨s, hs⟩ z.time hsz z.point) < (B : ℝ≥0∞) →
            ∃ p ∈ c, ∃ hp : (p.time : ℝ) - (((ρ' * σ) / 8) ^ 2 : ℝ≥0) ∈ (P (some k)).times,
              z ∈ (P (some k)).flow.parabolicNeighborhood p ((ρ' * σ) / 8)
                (((ρ' * σ) / 8) ^ 2) (((ρ' * σ) / 8) ^ 2) hp

/-- **The uniform pole transfer** (`NashRowPStarPoleTransferStatement'`). With
`b = (s + t(X_∞) - Tm)/2`, eventually `d_{W₁}^s(μ^k_s, ν_{X_k; s}) < A'`
(`exists_eventually_wassersteinOnePrimal_conjugate_kernel_lt`) and `s < t(X_k) - Tm`; for
`z ∈ P*(X_k; A, Tm, 0)`, `W₁`-monotonicity from `t(X_k) - Tm` to `s` and the triangle
inequality give `d_{W₁}^s(μ^k_s, ν_{z; s}) < A' + A`. -/
theorem nashRowPStarPoleTransfer' : NashRowPStarPoleTransferStatement'.{u} E := by
  intro I P A C W hS τ₀ Y₀ hτ₀ ρ X hX Ar Tm s hs hslt
  have htI : ((X none).time : ℝ) ∈ (P none).times := (X none).time.2
  set t : ℝ := ((X none).time : ℝ) with ht
  set b : ℝ := (s + (t - Tm)) / 2 with hb
  have hTm0 : (0 : ℝ) ≤ Tm := Tm.coe_nonneg
  have hsb : s < b := by linarith
  have hbt : b < t := by linarith
  have hwin : Icc s b ⊆ (P none).times := fun r hr =>
    (hS.ordConnected_times none).out hs htI ⟨hr.1, hr.2.trans hbt.le⟩
  have hC : ∀ a' b' : ℝ, Icc a' b' ⊆ (P none).times → volume (Icc a' b' \ A) = 0 :=
    fun a' b' h => (hS.converges a' b' (h.trans (P none).subset)).1
  have hfin : ∀ᶠ k in atTop, ∀ (r : (P (some k)).times) (hr : r ≤ (X (some k)).time),
      wassersteinOnePrimal ((P (some k)).conjugate.probability r)
        ((P (some k)).flow.kernelProbability r (X (some k)).time hr (X (some k)).point) ≠
          (∞ : ℝ≥0∞) :=
    Eventually.of_forall fun k r hr => by
      rw [(ρ k).wassersteinOnePrimal_conjugate_kernel_eq (X (some k)) r hr]
      exact kernelProbability_wassersteinOnePrimal_ne_top _
        (isHConcentrated_metricFlowOfRicciFlowOn (ρ k).ordConnected (ρ k).isRicciFlowOn
          (ρ k).isKernel) _ _ _ _ _ _ _
  obtain ⟨A₀, hA⟩ := exists_eventually_wassersteinOnePrimal_conjugate_kernel_lt (C := C) hC
    (fun o => (P o).conjugate) hS.converges.conjugateFlowConvergesWithinOnCompacts X hX
    hsb hwin hbt hfin
  have hrows : ∀ᶠ k in atTop, Icc s b ⊆ I (some k) :=
    (hS.converges s b (hwin.trans (P none).subset)).2.1.mono fun _ hk => hk.1
  have htime : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 t) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hX).1
  refine ⟨A₀, ?_⟩
  filter_upwards [hA, hrows, htime.eventually (eventually_gt_nhds (by linarith : s + Tm < t))]
    with k hkA hkI hkt
  have hsk : s ∈ (P (some k)).times := hS.fullyDefined (some k) (hkI ⟨le_rfl, hsb.le⟩)
  refine ⟨hsk, fun z hb' hz => ?_⟩
  obtain ⟨hy, -, hcost⟩ := hz
  let s' : (P (some k)).times := ⟨s, hsk⟩
  let s₁ : (P (some k)).times := ⟨_, hb'⟩
  have h21 : s' ≤ s₁ := show s ≤ ((X (some k)).time : ℝ) - Tm by linarith
  have h1X : s₁ ≤ (X (some k)).time := show ((X (some k)).time : ℝ) - Tm ≤ (X (some k)).time from
    sub_le_self _ Tm.coe_nonneg
  have hmono := (P (some k)).flow.wassersteinOnePrimal_kernel_mono_of_terminal_times s' s₁
    (X (some k)).time z.time h21 h1X hy (X (some k)).point z.point
  have h1 := hkA s' le_rfl (h21.trans h1X)
  refine ⟨h21.trans hy, ?_⟩
  calc _ ≤ _ := wassersteinOnePrimal_triangle _
        ((P (some k)).flow.kernelProbability s' (X (some k)).time (h21.trans h1X)
          (X (some k)).point) _
    _ < (A₀ : ℝ≥0∞) + Ar := ENNReal.add_lt_add h1 (hmono.trans_lt hcost)
    _ = ((Ar + A₀ : ℝ≥0) : ℝ≥0∞) := by rw [ENNReal.coe_add, add_comm]

/-- **Child U1a over the pole cover** (`Prop_prelim_quanti_strat_XX` (b), row half). Choose
`s₁ < t(X_∞) - Tm - ε²/4` in the limit times, `v` the midpoint and `s = v + ε²/4`. The pole
transfer at `s` gives `A'`; the pole cover at `s` with `B = A + A'` gives `C₀` and, eventually,
the cells. -/
theorem nashRowStratumRowCover'_of_children
    (hpole : NashRowPoleStratumCoverStatement'.{u} E) :
    NashRowStratumRowCoverStatement'.{u} E := by
  intro I P A C W hS _ τ₀ Y₀ hτ₀ ρ hTop m hm X hX _ Ar Tm hbase ε hε hmargin ρ' hρ'
  have hord := hS.ordConnected_times none
  obtain ⟨s₁, hs₁, hs₁u⟩ := hS.leftOpen none _ ((P none).subset hmargin)
  have hs₁' : s₁ ∈ (P none).times := hS.fullyDefined none hs₁
  have hε2 : 0 < ε ^ 2 := by have := hε.1; positivity
  set v : ℝ := (s₁ + (((X none).time : ℝ) - Tm - ε ^ 2 / 4)) / 2 with hv
  have hvT : v ∈ (P none).times := hord.out hs₁' hmargin ⟨by linarith, by linarith⟩
  have hsT : v + ε ^ 2 / 4 ∈ (P none).times := hord.out hvT hbase ⟨by linarith, by linarith⟩
  have hslt : v + ε ^ 2 / 4 < ((X none).time : ℝ) - Tm := by linarith
  obtain ⟨A', hA'⟩ := nashRowPStarPoleTransfer' P C W hS τ₀ Y₀ hτ₀ ρ X hX Ar Tm
    (v + ε ^ 2 / 4) hsT hslt
  obtain ⟨C₀, hC₀, hcov⟩ := hpole P C W hS τ₀ Y₀ hτ₀ ρ hTop m hm ε hε (v + ε ^ 2 / 4)
    (by rwa [add_sub_cancel_right]) hsT (Ar + A') ρ' hρ'
  refine ⟨C₀, hC₀, fun σ hσ => ?_⟩
  filter_upwards [hcov σ hσ, hA'] with k hk hk'
  obtain ⟨c, hcN, hc⟩ := hk
  obtain ⟨hs, hsub⟩ := hk'
  refine ⟨c, hcN, fun z hz hb' hzP => ?_⟩
  obtain ⟨hsz, hW⟩ := hsub z hb' hzP
  exact hc z hz hs hsz hW

end RicciFlow.Bamler.Structure
