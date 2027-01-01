/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashRowOriginalRadiusSublevelCoverProof
import RicciFlow.Bamler.Structure.Thm1545b
import RicciFlow.Bamler.Structure.ScaleNormalizedStrongStratum
import RicciFlow.Bamler.MetricFlow.PointLimitSet
import RicciFlow.Bamler.MetricFlow.SublevelCoverCore

/-! # Child B2 (`NashRowRadiusSublevelCoverOfUpperStatement'`) over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Prop_cover_sublevel_tdrrm` (l.4931–4945)
from `Prop_prelim_quanti_strat_XX` (l.4909–4925) and Assumption 15.6 (`Aspt_working_ass`).

## Template and what replaces its two extra assumptions

The repository's proof of the same step is the common-top, `W = ∅` lemma
`CanonicalSplittingRegularity.exists_continuous_eventual_originalRadius_sublevel_cover`, assembled
from `exists_continuous_selectedRadius_stratum_scale` (off the strong limit stratum the radius is
`≥ δ σ`) and `exists_finset_refined_strongQuantitativeLimitStratum_subset_cover` (refined covers of
subsets of the stratum). There
* the **common top `T`** supplies the pole `x_max` of the pieces `P*(x_max; A, -T)`; here the
  pole is any limit point `x₀` strictly before a later limit time, and the slice exhaustion is
  `Bamler.MetricFlow.sublevelSliceCover_of_poleCover` (pieces `{t < t(x₀)} ∩ P*(x₀; A, Tm, 0)`);
* **`W = ∅`** is the time-wise set of the strata; here the strata `nashRowStrongLimitStratum`
  are `eventualPointLimit`s within the Setting's `W`, so that an off-stratum point has a row
  sequence converging within `W`, which is what the predicate `NashRowRadiusSmallScaleUpper`
  consumes;
* the **Tendsto hypothesis** on `r̃` is replaced by `NashRowRadiusSmallScaleUpper` at the
  admissible window `θ = min(η, √(b - t(x₀)))/2`, valid for every point of the piece.

## Children (by proof step of l.4937–4945)

* `NashRowStratumCoverStatement'` (**U1**, `Prop_prelim_quanti_strat_XX` (b), refined to subsets).
* `NashRowOffStratumRadiusStatement'` (**U2**, l.4939–4943: Assumption 15.6, Prop 15.12).
* `nashRowRadiusSublevelCoverOfUpper'_of_children` (**U3**, proved): `σ := r / (c/2)`, the
  contradiction `r < min(c σ, θ) ≤ R z ≤ r` off the stratum, the HK covering of U1 at scale
  `(c/2) σ = r`, and the slice exhaustion.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology Manifold ContDiff ENNReal NNReal

universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **The strong quantitative limit stratum `𝒮̃^{ε, m}_{σ, ε}` of the rows**
(`Prop_prelim_quanti_strat_XX` (a), l.4911–4917): limit points `z` such that along EVERY row
sequence converging to `z` within `C` (time-wise on `W`), eventually no scale `r ∈ (σ, ε)` makes
the row point `(ε, r)`-selfsimilar and strongly `(m+1, ε, r)`-split, or `(ε, r)`-selfsimilar,
`(ε, r)`-static and strongly `(m-1, ε, r)`-split. The row condition is
`scaleNormalizedStrongQuantitativeStratum` of the row's flow (as in the template
`Bamler.SmoothFlow.strongQuantitativeLimitStratum`, which is the case of whole rows, `W = ∅`). -/
def nashRowStrongLimitStratum {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
    {A : Set ℝ} (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    {τ₀ Y₀ : ℝ} (ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k))) (ε σ : ℝ) (m : ℕ) :
    Set (P none).flow.SpaceTime :=
  C.eventualPointLimit (fun k => {z | ((ρ k).point z, (z.time : ℝ)) ∈
    scaleNormalizedStrongQuantitativeStratum (ρ k).toNashSupportRow.solution (ρ k).kernel
      ε m σ (ENNReal.ofReal ε)}) W

variable (E) in
/-- **Child U1: refined covers of the row strata** (`Prop_prelim_quanti_strat_XX` (b),
l.4919–4923, with Bamler I's basic covering to put the centres in a prescribed subset): for a
limit point `x₀` before a later limit time, `A, Tm` with `t(x₀) - Tm ∈ I`, `ε ∈ (0, 1)` with the
margin `t(x₀) - Tm - ε² ∈ I`, `m < n` and a ratio `ρ' ∈ (0, 1]`, there is `C₀` such that for
every `σ ∈ (0, ε)` every subset `Q` of `𝒮̃^{ε, m}_{σ, ε} ∩ {t < t(x₀)} ∩ P*(x₀; A, Tm, 0)` is
covered by the cells `P*(q; ρ'σ)` of at most `C₀ σ^{-m-ε}` centres `q ∈ Q`.

*Why true.* Prop 15.24(b) (l.4919–4923: Prop 15.21 for the rows, Prop 15.22 weak-to-strong,
Prop 15.12, `Lem_pass_covering_limit`) covers `𝒮̃ ∩ P*(x₀; A, Tm)` by `C σ^{-m-ε}` cells
`P*(x'_j; σ)`; the Nash floor it needs at the row points is uniform on the piece
(`nashSupportRowUniformNashFloor`, bounded pole times `T`, finite `W₁`-distance from `x₀` to the
pole measure in the `H`-concentrated limit). Each cell meeting `Q` is covered by
`C(ρ') = C ρ'^{-n-2}` cells `P*(q; ρ'σ)` with `q ∈ Q` (HK basic covering). Template:
`exists_finset_refined_strongQuantitativeLimitStratum_subset_cover` (common top, `W = ∅`). -/
def NashRowStratumCoverStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ),
    Setting P C W (bamlerHn (Module.finrank ℝ E)) → (∀ o, (P o).times.Nontrivial) →
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ m : ℕ, m < Module.finrank ℝ E →
    ∀ x₀ : (P none).flow.SpaceTime, (∃ b ∈ (P none).times, (x₀.time : ℝ) < b) →
    ∀ (Ar Tm : ℝ≥0) (hbase : (x₀.time : ℝ) - Tm ∈ (P none).times) (ε : ℝ), ε ∈ Ioo (0 : ℝ) 1 →
    (x₀.time : ℝ) - Tm - ε ^ 2 ∈ (P none).times →
    ∀ ρ' : ℝ≥0, (ρ' : ℝ) ∈ Ioc (0 : ℝ) 1 →
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ σ : ℝ≥0, (σ : ℝ) ∈ Ioo (0 : ℝ) ε →
      ∀ Q : Set (P none).flow.SpaceTime,
        Q ⊆ nashRowStrongLimitStratum C W ρ ε σ m ∩ {z | (z.time : ℝ) < x₀.time} ∩
          (P none).flow.parabolicNeighborhood x₀ Ar Tm 0 hbase →
        ∃ c : Finset (P none).flow.SpaceTime, (c : Set _) ⊆ Q ∧
          (c.card : ℝ) ≤ C₀ * (σ : ℝ) ^ (-(m : ℝ) - ε) ∧
          ∀ z ∈ Q, ∃ q ∈ c, ∃ hq : (q.time : ℝ) - ((ρ' * σ) ^ 2 : ℝ≥0) ∈ (P none).times,
            z ∈ (P none).flow.parabolicNeighborhood q (ρ' * σ) ((ρ' * σ) ^ 2)
              ((ρ' * σ) ^ 2) hq

variable (E) in
/-- **Child U2: off the stratum the row radii are frequently `≥ c σ`** (l.4939–4943, under
Assumption 15.6 at `3 ≤ Δ ≤ n + 2`, `m = n + 2 - Δ`): for `x₀` before a later limit time,
`A, Tm` and a margin `η` with `t(x₀) - Tm - η² ∈ I`, there are `c ∈ (0, 1]` and `ε̄ > 0` such that
for `ε ∈ (0, ε̄]`, `σ ∈ (0, ε)` and every `z ∈ P*(x₀; A, Tm, 0)` before `t(x₀)` off
`𝒮̃^{ε, m}_{σ, ε}`, some row sequence converging to `z` within `C` (time-wise on `W`) has
`limsup r_Rm ≥ c σ`.

*Why true.* By the definition of the stratum (`Correspondence.not_mem_eventualPointLimit_iff`)
there are `X → z` and `r'_k ∈ (σ, ε)` with, for infinitely many `k`, `X_k` selfsimilar and
strongly `(n+3-Δ)`-split, or static and strongly `(n+1-Δ)`-split, at tolerance `ε` and scale
`r'_k`. The Nash floor `-Y ≤ 𝒩_{X_k}(r'^2_k)` holds with `Y` uniform on the piece (Prop 15.12;
`nashSupportRowUniformNashFloor`; monotonicity of `𝒩` in the scale), the splitting window
`[t_k - ε_Y⁻¹ r'^2_k, t_k]` lies in the row domain for `ε̄ ≤ ε_Y η² / 2` (margin, compact time
intervals of `I^∞` eventually lie in the row times), and for `ε ≤ ε̄ ≤ ε_Y` the tolerance-`ε`
properties give those of `CanonicalSplittingRegularity` at `ε_Y = ε(Y)` (the static conversion as
in `exists_continuous_original_neighborhood_curvature_scale`). So `r_Rm(X_k) ≥ ε_Y r'_k ≥ ε_Y σ`
for infinitely many `k`; `c = ε_Y`. The model change `E ≃ ℝⁿ` is a linear isometry. Template:
`CanonicalSplittingRegularity.exists_continuous_selectedRadius_stratum_scale`. -/
def NashRowOffStratumRadiusStatement' : Prop :=
  ∀ Δ : ℕ, CanonicalSplittingRegularity.{u} (Module.finrank ℝ E) Δ → 3 ≤ Δ →
    Δ ≤ Module.finrank ℝ E + 2 →
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ),
    Setting P C W (bamlerHn (Module.finrank ℝ E)) → (∀ o, (P o).times.Nontrivial) →
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ x₀ : (P none).flow.SpaceTime, (∃ b ∈ (P none).times, (x₀.time : ℝ) < b) →
    ∀ (Ar Tm : ℝ≥0) (hbase : (x₀.time : ℝ) - Tm ∈ (P none).times) (η : ℝ), 0 < η →
    (x₀.time : ℝ) - Tm - η ^ 2 ∈ (P none).times →
    ∃ c : ℝ≥0, 0 < c ∧ c ≤ 1 ∧ ∃ εb : ℝ, 0 < εb ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ εb → ∀ σ : ℝ≥0, (σ : ℝ) ∈ Ioo (0 : ℝ) ε →
      ∀ z ∈ (P none).flow.parabolicNeighborhood x₀ Ar Tm 0 hbase, (z.time : ℝ) < x₀.time →
        z ∉ nashRowStrongLimitStratum C W ρ ε σ (Module.finrank ℝ E + 2 - Δ) →
        ∃ X : ∀ k, (P (some k)).flow.SpaceTime,
          C.PointConvergesWithin (fun o => (extend z X o).time)
            (fun o => (extend z X o).point) W ∧
          ENNReal.ofReal ((c : ℝ) * σ) ≤ limsup (fun k => (ρ k).radius (X k)) atTop

/-- **Child B2 over U1 and U2** (`Prop_cover_sublevel_tdrrm`, l.4937–4945). -/
theorem nashRowRadiusSublevelCoverOfUpper'_of_children
    (hU1 : NashRowStratumCoverStatement'.{u} E) (hU2 : NashRowOffStratumRadiusStatement'.{u} E) :
    NashRowRadiusSublevelCoverOfUpperStatement'.{u} E := by
  intro Δ hcsr h3 hΔ I P A C W hS hIn τ₀ Y₀ hτ₀ ρ hTop R hR t ht
  obtain ⟨t', ht'I, htt'⟩ := ht
  have hord : (P none).times.OrdConnected := hS.ordConnected_times none
  set s : ℝ := ((t : ℝ) + t') / 2 with hs_def
  have hsI : s ∈ (P none).times := hord.out t.2 ht'I ⟨by linarith, by linarith⟩
  obtain ⟨p⟩ : Nonempty ((P none).flow.Slice ⟨s, hsI⟩) :=
    ((P none).conjugate.probability ⟨s, hsI⟩).nonempty
  let x₀ : (P none).flow.SpaceTime := ⟨⟨s, hsI⟩, p⟩
  have hx₀t : (x₀.time : ℝ) = s := rfl
  have hleft : ∃ a ∈ (P none).times, a < t := by
    obtain ⟨a, ha, hat⟩ := hS.leftOpen none t ((P none).subset t.2)
    exact ⟨a, hS.fullyDefined none ha, hat⟩
  have hb : ∃ b ∈ (P none).times, (x₀.time : ℝ) < b := ⟨t', ht'I, by rw [hx₀t]; linarith⟩
  refine sublevelSliceCover_of_poleCover (P none).flow hord (hS.hConcentrated none) R
    (Module.finrank ℝ E) Δ t x₀ (by rw [hx₀t]; linarith) hleft ?_
  intro Ar Tm hbase ε hε hmargin
  obtain ⟨c, hc0, hc1, εb, hεb, hoff⟩ :=
    hU2 Δ hcsr h3 hΔ P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop x₀ hb Ar Tm hbase ε hε hmargin
  set ε' : ℝ := min (min ε εb) (1 / 2) with hε'_def
  have hε'0 : 0 < ε' := lt_min (lt_min hε hεb) (by norm_num)
  have hε'ε : ε' ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hε'b : ε' ≤ εb := (min_le_left _ _).trans (min_le_right _ _)
  have hε'1 : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hTm0 : (0 : ℝ) ≤ Tm := Tm.coe_nonneg
  have hmargin' : (x₀.time : ℝ) - Tm - ε' ^ 2 ∈ (P none).times :=
    hord.out hmargin hbase ⟨by nlinarith, by nlinarith⟩
  have hc0' : (0 : ℝ) < c := hc0
  have hc1' : (c : ℝ) ≤ 1 := hc1
  set ρ' : ℝ≥0 := c / 2 with hρ'_def
  have hρ'c : (ρ' : ℝ) = c / 2 := NNReal.coe_div c 2
  have hρ'0 : (0 : ℝ) < ρ' := by rw [hρ'c]; positivity
  have hρ'1 : (ρ' : ℝ) ≤ 1 := by rw [hρ'c]; linarith
  have hm : Module.finrank ℝ E + 2 - Δ < Module.finrank ℝ E := by omega
  obtain ⟨C₀, hC₀, hcov⟩ := hU1 P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop _ hm x₀ hb Ar Tm hbase ε'
    ⟨hε'0, hε'1⟩ hmargin' ρ' ⟨hρ'0, hρ'1⟩
  have hts : 0 < t' - s := by rw [hs_def]; linarith
  set θ : ℝ := min ε (Real.sqrt (t' - s)) / 2 with hθ_def
  have hθ0 : 0 < θ := by
    rw [hθ_def]; exact half_pos (lt_min hε (Real.sqrt_pos.2 hts))
  have hθε : θ ≤ ε / 2 := by
    rw [hθ_def]; exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hθs : θ ^ 2 < t' - s := by
    have h1 : θ ≤ Real.sqrt (t' - s) / 2 := by
      rw [hθ_def]; exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    have h2 : Real.sqrt (t' - s) ^ 2 = t' - s := Real.sq_sqrt hts.le
    nlinarith [Real.sqrt_nonneg (t' - s)]
  refine ⟨min (min (θ / 2) ((c : ℝ) * ε' / 4)) 1, C₀,
    lt_min (lt_min (half_pos hθ0) (by positivity)) one_pos, hC₀, fun r hr => ?_⟩
  have hr0 : (0 : ℝ) < r := hr.1
  have hrθ : (r : ℝ) < θ :=
    (hr.2.trans ((min_le_left _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hθ0)
  have hrc : (r : ℝ) ≤ c * ε' / 4 := hr.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr1 : (r : ℝ) ≤ 1 := hr.2.trans (min_le_right _ _)
  set σ : ℝ≥0 := r / ρ' with hσ_def
  have hσ : (σ : ℝ) = r / ρ' := NNReal.coe_div r ρ'
  have hρσ : ρ' * σ = r := NNReal.eq (by push_cast [hσ]; field_simp)
  have hcσ : (c : ℝ) * σ = 2 * r := by rw [hσ, hρ'c]; field_simp
  have hrσ : (r : ℝ) ≤ σ := by
    rw [hσ, le_div_iff₀ hρ'0]; nlinarith
  have hσε : (σ : ℝ) ∈ Ioo (0 : ℝ) ε' := by
    refine ⟨hr0.trans_le hrσ, ?_⟩
    rw [hσ, div_lt_iff₀ hρ'0, hρ'c]; nlinarith
  let Q : Set (P none).flow.SpaceTime :=
    {z | (z.time : ℝ) < x₀.time ∧ R z ≤ (r : ℝ≥0∞)} ∩
      (P none).flow.parabolicNeighborhood x₀ Ar Tm 0 hbase
  have hQ : Q ⊆ nashRowStrongLimitStratum C W ρ ε' σ (Module.finrank ℝ E + 2 - Δ) ∩
      {z | (z.time : ℝ) < x₀.time} ∩ (P none).flow.parabolicNeighborhood x₀ Ar Tm 0 hbase := by
    rintro z ⟨⟨hzt, hzR⟩, hzP⟩
    refine ⟨⟨?_, hzt⟩, hzP⟩
    by_contra hz
    obtain ⟨X, hX, hlim⟩ := hoff ε' hε'0 hε'b σ hσε z hzP hzt hz
    have hzlow : (x₀.time : ℝ) - Tm ≤ z.time := hzP.1
    have hwin := hR z θ hθ0 ⟨(x₀.time : ℝ) - Tm - ε ^ 2, hmargin, by nlinarith⟩
      ⟨t', ht'I, by rw [hx₀t] at hzt; linarith⟩ X hX
    have hA : (r : ℝ≥0∞) < ENNReal.ofReal ((c : ℝ) * σ) := by
      rw [hcσ, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      linarith
    have hB : (r : ℝ≥0∞) < ENNReal.ofReal θ := by
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hθ0]
      exact hrθ
    exact lt_irrefl _ ((lt_min (hA.trans_le hlim) hB).trans_le (hwin.trans hzR))
  obtain ⟨cs, hcs, hcard, hcover⟩ := hcov σ hσε Q hQ
  rw [hρσ] at hcover
  refine ⟨cs, hcs, ?_, hcover⟩
  have hexp : -(((Module.finrank ℝ E + 2 - Δ : ℕ)) : ℝ) - ε' =
      -(Module.finrank ℝ E : ℝ) - 2 + (Δ : ℝ) - ε' := by
    rw [Nat.cast_sub hΔ]; push_cast; ring
  rw [hexp] at hcard
  have he' : -(Module.finrank ℝ E : ℝ) - 2 + (Δ : ℝ) - ε' ≤ 0 := by
    have : (Δ : ℝ) ≤ Module.finrank ℝ E + 2 := by exact_mod_cast hΔ
    linarith
  calc (cs.card : ℝ) ≤ C₀ * (σ : ℝ) ^ (-(Module.finrank ℝ E : ℝ) - 2 + (Δ : ℝ) - ε') := hcard
    _ ≤ C₀ * (r : ℝ) ^ (-(Module.finrank ℝ E : ℝ) - 2 + (Δ : ℝ) - ε') :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr0 hrσ he') hC₀
    _ ≤ C₀ * (r : ℝ) ^ (-(Module.finrank ℝ E : ℝ) - 2 + (Δ : ℝ) - ε) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)) hC₀

end RicciFlow.Bamler.Structure
