/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashRowRadiusNullAeProof
import RicciFlow.Bamler.Structure.NashRowPoleMassBandProof
import RicciFlow.Bamler.Structure.NashRowRadiusSublevelCoverUpperSplit
import RicciFlow.Bamler.Structure.NashRowOffStratumFrequentRadiusChildrenProof
import RicciFlow.Bamler.Structure.NashRowPoleTemplateCoverOrdProof
import RicciFlow.Bamler.Structure.NashRowStratumCoverProof

/-! # Child K (`NashRowRadiusPoleCoverOneStatement'`), proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Prop_cover_sublevel_tdrrm` (l.4931–4945)
at `Δ = 1`, from `Prop_prelim_quanti_strat_XX` (b) (l.4919–4923) at `m = n + 1` and
Assumption 15.6 at `Δ = 1` (`canonicalSplittingRegularity_one`).

The argument is B2's counting step U3 (`nashRowRadiusSublevelCoverOfUpper'_of_children`) at
`Δ = 1`, `m = n + 2 - Δ = n + 1`, with two simplifications:
* the curvature scale `R` is an `IsNashRowRadius`, so along EVERY row sequence converging to a
  limit point `z` below a later limit time the row radii converge to `R z`; the off-stratum
  sequence of K2 then gives `R z = limsup r_Rm ≥ c σ` directly (no window `θ`);
* no `(∀ o, (P o).times.Nontrivial)`: the only use of it in U1 is a point in every row, which
  `IsNashRowRadius` at the pole `x₀` supplies (a row sequence converging to `x₀`).

## Children

* `NashRowStratumCoverTopStatement'` (**K1**): U1 (`NashRowStratumCoverStatement'`) at
  `m = n + 1`, with "every row has a point" in place of `hIn`.
* `NashRowOffStratumRadiusOneStatement'` (**K2**): U2 (`NashRowOffStratumRadiusStatement'`) at
  `Δ = 1` (Assumption 15.6 at `Δ = 1` discharged), without `hIn`.
* `nashRowRadiusPoleCoverOne'_of_children` (**proved**): the counting step.

Both children are proved here by copying the proved U1/U2 chains without their unused guards:
K2 is `nashRowOffStratumRadiusOne'`; K1 is `nashRowStratumCoverTop'` (over the guard-free copies
`nashRowPoleStratumCoverAnyM'` and `nashRowStratumRowCoverAnyM'`). Hence K is
`nashRowRadiusPoleCoverOne'`, and with child M (`nashRowPoleMassBand'`) child 2 of the
subsequence null child is `nashRowRadiusNullAe'`.

No `NashRowStarCoverStatement'`, `NashTransferCoreStatement'`, B/B1/B1-ii, Lem_tdrrm (g) or any
file of the hstar sweep is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlow.Correspondence
open MeasureTheory.ProbabilityMeasure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Regularity
open scoped Topology Manifold ContDiff ENNReal NNReal

universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

variable (E) in
/-- **Child K1: refined covers of the top row stratum** (`Prop_prelim_quanti_strat_XX` (b),
l.4919–4923, at `m = n + 1`, with Bamler I's basic covering to put the centres in a prescribed
subset). U1 (`NashRowStratumCoverStatement'`) with `m = n + 1` in place of `m < n`, and with a
point in every row in place of `∀ o, (P o).times.Nontrivial`: for a limit point `x₀` before a
later limit time, `A, Tm` with `t(x₀) - Tm ∈ I`, `ε ∈ (0, 1)` with the margin
`t(x₀) - Tm - ε² ∈ I` and a ratio `ρ' ∈ (0, 1]`, there is `C₀` such that for every `σ ∈ (0, ε)`
every subset `Q` of `𝒮̃^{ε, n+1}_{σ, ε} ∩ {t < t(x₀)} ∩ P*(x₀; A, Tm, 0)` is covered by the cells
`P*(q; ρ'σ)` of at most `C₀ σ^{-(n+1)-ε}` centres `q ∈ Q`.

*Why true.* The proved U1 chain does not use its guards: `nashRowStratumCover'_of_rowCover`
(`NashRowStratumCoverProof.lean:208`) uses `hIn` only to choose a point `d k` in every row
(here a hypothesis) and passes `m < n` on; `nashRowStratumRowCover'_of_children`
(`NashRowStratumRowCoverSplit.lean:174`) ignores `hIn` and passes `m < n` on;
`nashRowPoleStratumCover'_of_template''` (`NashRowPoleTemplateCoverOrdProof.lean:247`) never uses
`m < n`, and the per-row template `nashRowPoleTemplateCover''` (Prop 15.21 + 15.22 + 15.12 in
one row) is proved for EVERY `m`. Mathematically, Prop 15.24(b) holds for every `m` (for
`m ≥ n + 2` it is the trivial count). Size: 120-200 lines (copy of the three proofs with the
guards removed). -/
def NashRowStratumCoverTopStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ),
    Setting P C W (bamlerHn (Module.finrank ℝ E)) →
    (∀ k : ℕ, Nonempty (P (some k)).flow.SpaceTime) →
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ x₀ : (P none).flow.SpaceTime, (∃ b ∈ (P none).times, (x₀.time : ℝ) < b) →
    ∀ (Ar Tm : ℝ≥0) (hbase : (x₀.time : ℝ) - Tm ∈ (P none).times) (ε : ℝ), ε ∈ Ioo (0 : ℝ) 1 →
    (x₀.time : ℝ) - Tm - ε ^ 2 ∈ (P none).times →
    ∀ ρ' : ℝ≥0, (ρ' : ℝ) ∈ Ioc (0 : ℝ) 1 →
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ σ : ℝ≥0, (σ : ℝ) ∈ Ioo (0 : ℝ) ε →
      ∀ Q : Set (P none).flow.SpaceTime,
        Q ⊆ nashRowStrongLimitStratum C W ρ ε σ (Module.finrank ℝ E + 1) ∩
          {z | (z.time : ℝ) < x₀.time} ∩ (P none).flow.parabolicNeighborhood x₀ Ar Tm 0 hbase →
        ∃ c : Finset (P none).flow.SpaceTime, (c : Set _) ⊆ Q ∧
          (c.card : ℝ) ≤ C₀ * (σ : ℝ) ^ (-((Module.finrank ℝ E + 1 : ℕ) : ℝ) - ε) ∧
          ∀ z ∈ Q, ∃ q ∈ c, ∃ hq : (q.time : ℝ) - ((ρ' * σ) ^ 2 : ℝ≥0) ∈ (P none).times,
            z ∈ (P none).flow.parabolicNeighborhood q (ρ' * σ) ((ρ' * σ) ^ 2)
              ((ρ' * σ) ^ 2) hq

variable (E) in
/-- **Child K2: off the top stratum the row radii are frequently `≥ c σ`** (l.4939–4943 at
`Δ = 1`, Assumption 15.6 at `Δ = 1`): U2 (`NashRowOffStratumRadiusStatement'`) at `Δ = 1`
(stratum index `m = n + 1`) without `hIn`. For `x₀` before a later limit time, `A, Tm` and a
margin `η` with `t(x₀) - Tm - η² ∈ I`, there are `c ∈ (0, 1]` and `ε̄ > 0` such that for
`ε ∈ (0, ε̄]`, `σ ∈ (0, ε)` and every `z ∈ P*(x₀; A, Tm, 0)` before `t(x₀)` off
`𝒮̃^{ε, n+1}_{σ, ε}`, some row sequence converging to `z` within `C` (time-wise on `W`) has
`limsup r_Rm ≥ c σ`.

*Why true.* Off the stratum some `X → z` has, for infinitely many `k`, `X_k` `(ε, r'_k)`-
selfsimilar and strongly `(n+2)`-split, or selfsimilar, static and strongly `n`-split, at some
`r'_k ∈ (σ, ε)`; with the uniform Nash floor on the piece, Assumption 15.6 at `Δ = 1`
(`canonicalSplittingRegularity_one`, model change by `splittingRegularityModelTransport`) gives
`r_Rm(X_k) ≥ ε_Y r'_k ≥ ε_Y σ`. The proved U2 chain does not use its guards:
`nashRowOffStratumRadius'_of_children` (`NashRowOffStratumRadiusProof.lean:127`) passes `3 ≤ Δ`
and `hIn` to U2-(ii), whose proof `nashRowOffStratumFrequentRadius'_of_children`
(`NashRowOffStratumFrequentRadiusProof.lean:125`) discards both (`_h3`, `_hIn`); its children
`nashRowUniformPStarContainment` and `nativeNeighborhoodCurvatureScale` hold for every `Δ`.
Size: 150-220 lines (copy of the two proofs at `Δ = 1`). -/
def NashRowOffStratumRadiusOneStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ),
    Setting P C W (bamlerHn (Module.finrank ℝ E)) →
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ x₀ : (P none).flow.SpaceTime, (∃ b ∈ (P none).times, (x₀.time : ℝ) < b) →
    ∀ (Ar Tm : ℝ≥0) (hbase : (x₀.time : ℝ) - Tm ∈ (P none).times) (η : ℝ), 0 < η →
    (x₀.time : ℝ) - Tm - η ^ 2 ∈ (P none).times →
    ∃ c : ℝ≥0, 0 < c ∧ c ≤ 1 ∧ ∃ εb : ℝ, 0 < εb ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ εb → ∀ σ : ℝ≥0, (σ : ℝ) ∈ Ioo (0 : ℝ) ε →
      ∀ z ∈ (P none).flow.parabolicNeighborhood x₀ Ar Tm 0 hbase, (z.time : ℝ) < x₀.time →
        z ∉ nashRowStrongLimitStratum C W ρ ε σ (Module.finrank ℝ E + 1) →
        ∃ X : ∀ k, (P (some k)).flow.SpaceTime,
          C.PointConvergesWithin (fun o => (extend z X o).time)
            (fun o => (extend z X o).point) W ∧
          ENNReal.ofReal ((c : ℝ) * σ) ≤ limsup (fun k => (ρ k).radius (X k)) atTop

/-- **Child K over K1 and K2** (`Prop_cover_sublevel_tdrrm`, l.4937–4945, at `Δ = 1`). -/
theorem nashRowRadiusPoleCoverOne'_of_children
    (hK1 : NashRowStratumCoverTopStatement'.{u} E)
    (hK2 : NashRowOffStratumRadiusOneStatement'.{u} E) :
    NashRowRadiusPoleCoverOneStatement'.{u} E := by
  intro I P A C W hS τ₀ Y₀ hτ₀ ρ hTop R hR x₀ hb Ar Tm hbase ε hε hmargin
  have hord : (P none).times.OrdConnected := hS.ordConnected_times none
  obtain ⟨b, hbI, hxb⟩ := hb
  have hd : ∀ k : ℕ, Nonempty (P (some k)).flow.SpaceTime := by
    obtain ⟨X, -⟩ := (hR x₀ ⟨b, hbI, hxb⟩).1
    exact fun k => ⟨X k⟩
  obtain ⟨c, hc0, hc1, εb, hεb, hoff⟩ :=
    hK2 P C W hS τ₀ Y₀ hτ₀ ρ hTop x₀ ⟨b, hbI, hxb⟩ Ar Tm hbase ε hε hmargin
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
  obtain ⟨C₀, hC₀, hcov⟩ := hK1 P C W hS hd τ₀ Y₀ hτ₀ ρ hTop x₀ ⟨b, hbI, hxb⟩ Ar Tm hbase ε'
    ⟨hε'0, hε'1⟩ hmargin' ρ' ⟨hρ'0, hρ'1⟩
  refine ⟨min ((c : ℝ) * ε' / 4) 1, C₀, lt_min (by positivity) one_pos, hC₀, fun r hr => ?_⟩
  have hr0 : (0 : ℝ) < r := hr.1
  have hrc : (r : ℝ) ≤ c * ε' / 4 := hr.2.trans (min_le_left _ _)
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
  have hQ : Q ⊆ nashRowStrongLimitStratum C W ρ ε' σ (Module.finrank ℝ E + 1) ∩
      {z | (z.time : ℝ) < x₀.time} ∩ (P none).flow.parabolicNeighborhood x₀ Ar Tm 0 hbase := by
    rintro z ⟨⟨hzt, hzR⟩, hzP⟩
    refine ⟨⟨?_, hzt⟩, hzP⟩
    by_contra hz
    obtain ⟨X, hX, hlim⟩ := hoff ε' hε'0 hε'b σ hσε z hzP hzt hz
    have hT := (hR z ⟨b, hbI, hzt.trans hxb⟩).2 X hX
    rw [hT.limsup_eq] at hlim
    have hA : (r : ℝ≥0∞) < ENNReal.ofReal ((c : ℝ) * σ) := by
      rw [hcσ, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      linarith
    exact lt_irrefl _ ((hA.trans_le hlim).trans_le hzR)
  obtain ⟨cs, hcs, hcard, hcover⟩ := hcov σ hσε Q hQ
  rw [hρσ] at hcover
  refine ⟨cs, hcs, ?_, hcover⟩
  have hexp : -((Module.finrank ℝ E + 1 : ℕ) : ℝ) - ε' =
      -(Module.finrank ℝ E : ℝ) - 2 + ((1 : ℕ) : ℝ) - ε' := by
    push_cast; ring
  rw [hexp] at hcard
  have he' : -(Module.finrank ℝ E : ℝ) - 2 + ((1 : ℕ) : ℝ) - ε' ≤ 0 := by
    push_cast; linarith [(Nat.cast_nonneg (Module.finrank ℝ E) : (0 : ℝ) ≤ _)]
  calc (cs.card : ℝ) ≤ C₀ * (σ : ℝ) ^ (-(Module.finrank ℝ E : ℝ) - 2 + ((1 : ℕ) : ℝ) - ε') :=
        hcard
    _ ≤ C₀ * (r : ℝ) ^ (-(Module.finrank ℝ E : ℝ) - 2 + ((1 : ℕ) : ℝ) - ε') :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr0 hrσ he') hC₀
    _ ≤ C₀ * (r : ℝ) ^ (-(Module.finrank ℝ E : ℝ) - 2 + ((1 : ℕ) : ℝ) - ε) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)) hC₀

/-- **Child K2, proved** (`NashRowOffStratumRadiusOneStatement'`): the proofs of U2
(`nashRowOffStratumRadius'_of_children`) and U2-(ii)
(`nashRowOffStratumFrequentRadius'_of_children`) at `Δ = 1`, over the proved
`nashRowUniformPStarContainment`, `nativeNeighborhoodCurvatureScale`,
`splittingRegularityModelTransport` and `canonicalSplittingRegularity_one`. -/
theorem nashRowOffStratumRadiusOne' : NashRowOffStratumRadiusOneStatement'.{u} E := by
  intro I P A C W hS τ₀ Y₀ hτ₀ ρ hTop x₀ _hb Ar Tm hbase η hη hmargin
  have hnat : NativeSplittingRegularity.{u} E 1 :=
    splittingRegularityModelTransport 1 (canonicalSplittingRegularity_one _)
  obtain ⟨A', s, θ, hθ, hP⟩ :=
    nashRowUniformPStarContainment P C W hS τ₀ Y₀ hτ₀ ρ hTop x₀ Ar Tm hbase η hη hmargin
  obtain ⟨T, hT⟩ := hTop
  obtain ⟨δ, hδ, hreg⟩ :=
    nativeNeighborhoodCurvatureScale 1 hnat Y₀ τ₀ hτ₀ A' (T - s).toNNReal θ hθ
  refine ⟨⟨δ, hδ.1.le⟩, hδ.1, hδ.2.le, min δ (θ / 2), lt_min hδ.1 (half_pos hθ), ?_⟩
  intro ε hε hεb σ hσ z hz _hzt hnsz
  obtain ⟨X, hX0, hXc, hXf⟩ := (C.not_mem_eventualPointLimit_iff _ z).mp hnsz
  subst hX0
  have he : extend (X none) (fun k => X (some k)) = X := by
    funext o
    cases o <;> rfl
  refine ⟨fun k => X (some k), by rw [he]; exact hXc, ?_⟩
  refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
  apply (hXf.and_eventually (hP X hz hXc)).mono
  rintro k ⟨hns, hsθ, hstop, hmem⟩
  have htkD : ((X (some k)).time : ℝ) ∈ (ρ k).D :=
    (ρ k).ambient_subset ((P (some k)).subset (X (some k)).time.2)
  have hTm : (ρ k).top - ((((ρ k).top - s).toNNReal : ℝ≥0) : ℝ) = s := by
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hstop)]
    ring
  have hsD : (ρ k).top - ((((ρ k).top - s).toNNReal : ℝ≥0) : ℝ) ∈ (ρ k).D := by
    rw [hTm]
    exact (ρ k).ordConnected.out hsθ (ρ k).isGreatest.1
      ⟨by nlinarith only [sq_nonneg θ], hstop⟩
  have haD : min ((ρ k).top - τ₀) (s - θ ^ 2) ∈ (ρ k).D := by
    rcases min_choice ((ρ k).top - τ₀) (s - θ ^ 2) with h | h <;> rw [h]
    · exact (ρ k).noncollapsed_mem
    · exact hsθ
  have hk1 : ((Module.finrank ℝ E + 1 : ℕ) : ℤ) + 1 =
      (Module.finrank ℝ E : ℤ) + 3 - ((1 : ℕ) : ℤ) := by push_cast; ring
  have hkm : ((Module.finrank ℝ E + 1 : ℕ) : ℤ) - 1 =
      (Module.finrank ℝ E : ℤ) + 1 - ((1 : ℕ) : ℤ) := by push_cast; ring
  have key : ∀ r : ℝ, (σ : ℝ) < r → r < ε →
      Icc (splittingStart ((X (some k)).time : ℝ) ε r) ((X (some k)).time : ℝ) ⊆ (ρ k).D →
      (IsStronglySplit (ρ k).toNashSupportRow.solution.base.metric (ρ k).kernel
          (X (some k)).time ε r ((ρ k).point (X (some k)))
          ((Module.finrank ℝ E : ℤ) + 3 - ((1 : ℕ) : ℤ)) ∨
        (IsScaleNormalizedAlmostStatic (ρ k).toNashSupportRow.solution (ρ k).kernel
            (X (some k)).time ε r ((ρ k).point (X (some k))) ∧
          IsStronglySplit (ρ k).toNashSupportRow.solution.base.metric (ρ k).kernel
            (X (some k)).time ε r ((ρ k).point (X (some k)))
            ((Module.finrank ℝ E : ℤ) + 1 - ((1 : ℕ) : ℤ)))) →
      ENNReal.ofReal (((⟨δ, hδ.1.le⟩ : ℝ≥0) : ℝ) * σ) ≤ (ρ k).radius (X (some k)) := by
    intro r hσr hrε hwin hcases
    have hcurv := hreg (ρ k).toNashSupportRow.M (ρ k).toNashSupportRow.timeInterval
      (ρ k).toNashSupportRow.solution (ρ k).ordConnected (fun _ h => h) (ρ k).isRicciFlowOn
      (ρ k).kernel (ρ k).isKernel (min ((ρ k).top - τ₀) (s - θ ^ 2)) (ρ k).top
      (ρ k).isGreatest haD (ρ k).pole ((ρ k).top - s).toNNReal
      (Real.toNNReal_le_toNNReal (by linarith [hT k])) (min_le_left _ _)
      (by linarith [min_le_right ((ρ k).top - τ₀) (s - θ ^ 2)])
      (ρ k).noncollapsed hsD ⟨⟨_, htkD⟩, (ρ k).point (X (some k))⟩ (hmem hsD) ε r
      ⟨hε, hεb.trans (min_le_left _ _)⟩
      ⟨hσ.1.trans hσr, (hrε.le.trans hεb).trans (min_le_right _ _)⟩ hwin hcases
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hσr.le hδ.1.le)).trans hcurv
  by_contra hlt
  refine hns ⟨htkD, fun r hσr hrε => ⟨fun h => hlt (key r hσr
    ((ENNReal.ofReal_lt_ofReal_iff hε).mp hrε) h.1.time_domain
    (Or.inl (by rw [← hk1]; exact h.2))), fun h => hlt (key r hσr
    ((ENNReal.ofReal_lt_ofReal_iff hε).mp hrε) h.1.time_domain
    (Or.inr ⟨h.2.1, by rw [← hkm]; exact h.2.2⟩))⟩⟩

/-- **Child K over K1 alone** (K2 proved). -/
theorem nashRowRadiusPoleCoverOne'_of_stratumCoverTop
    (hK1 : NashRowStratumCoverTopStatement'.{u} E) :
    NashRowRadiusPoleCoverOneStatement'.{u} E :=
  nashRowRadiusPoleCoverOne'_of_children hK1 nashRowOffStratumRadiusOne'

/-- **The row pole cover at every `m`**: `nashRowPoleStratumCover'_of_template''` over the proved
per-row template `nashRowPoleTemplateCover''`, without the unused guard `m < n`. -/
theorem nashRowPoleStratumCoverAnyM' {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o))
    {A : Set ℝ} (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (τ₀ Y₀ : ℝ) (hτ₀ : 0 < τ₀)
    (ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k))) (hTop : ∃ T : ℝ, ∀ k, (ρ k).top ≤ T)
    (m : ℕ) (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) (s : ℝ) (hs₀ : s - ε ^ 2 / 4 ∈ (P none).times)
    (hs : s ∈ (P none).times) (B ρ' : ℝ≥0) (hρ' : (ρ' : ℝ) ∈ Ioc (0 : ℝ) 1) :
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
                (((ρ' * σ) / 8) ^ 2) (((ρ' * σ) / 8) ^ 2) hp := by
  obtain ⟨T, hT⟩ := hTop
  obtain ⟨C₀, hC₀, hbd⟩ := exists_bound_continuousRefinedBufferedStrongCoverConstant
    (Module.finrank ℝ E) Y₀ ⟨τ₀, hτ₀⟩ ⟨ε, hε.1⟩ ⟨(ρ' : ℝ) / 2, half_pos hρ'.1⟩ B
    (Real.toNNReal (T - s))
  refine ⟨C₀, hC₀, fun σ hσ => ?_⟩
  have hwin : Icc (s - ε ^ 2 / 4) s ⊆ (P none).times :=
    (hS.ordConnected_times none).out hs₀ hs
  have hrows : ∀ᶠ k in atTop, Icc (s - ε ^ 2 / 4) s ⊆ I (some k) :=
    (hS.converges _ _ (hwin.trans (P none).subset)).2.1.mono fun _ hk => hk.1
  filter_upwards [hrows] with k hk
  have hsk : s ∈ (P (some k)).times :=
    hS.fullyDefined (some k) (hk ⟨by nlinarith [sq_nonneg ε], le_rfl⟩)
  have hs₀k : s - ε ^ 2 / 4 ∈ (P (some k)).times :=
    hS.fullyDefined (some k) (hk ⟨le_rfl, by nlinarith [sq_nonneg ε]⟩)
  have hstop : s ≤ (ρ k).top :=
    (ρ k).isGreatest.2 ((ρ k).ambient_subset ((P (some k)).subset hsk))
  obtain ⟨c, hcard, hc⟩ := nashRowPoleTemplateCover'' (P (some k))
    (hS.ordConnected_times (some k)) τ₀ Y₀ hτ₀ (ρ k) m ε hε s hs₀k hsk B ρ'
    (⟨(ρ k).top - s, sub_nonneg.2 hstop⟩ : ℝ≥0) hρ' rfl σ hσ
  refine ⟨c, hcard.trans ?_, hc⟩
  have hσpos : 0 < (σ : ℝ) ^ (-(m : ℝ) - ε) := Real.rpow_pos_of_pos hσ.1 _
  have hTs : 0 ≤ T - s := by linarith [hT k]
  refine mul_le_mul_of_nonneg_right (hbd _ (NNReal.coe_le_coe.1 ?_)) hσpos.le
  rw [Real.coe_toNNReal _ hTs]
  exact show (ρ k).top - s ≤ T - s by linarith [hT k]

/-- **The row stratum cover at every `m`**: `nashRowStratumRowCover'_of_children` over
`nashRowPoleStratumCoverAnyM'`, without the unused guards `m < n` and `hIn`. -/
theorem nashRowStratumRowCoverAnyM' {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o))
    {A : Set ℝ} (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (τ₀ Y₀ : ℝ) (hτ₀ : 0 < τ₀)
    (ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k))) (hTop : ∃ T : ℝ, ∀ k, (ρ k).top ≤ T)
    (m : ℕ) (X : ∀ o, (P o).flow.SpaceTime)
    (hX : C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W)
    (Ar Tm : ℝ≥0) (hbase : ((X none).time : ℝ) - Tm ∈ (P none).times)
    (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hmargin : ((X none).time : ℝ) - Tm - ε ^ 2 / 4 ∈ (P none).times)
    (ρ' : ℝ≥0) (hρ' : (ρ' : ℝ) ∈ Ioc (0 : ℝ) 1) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ σ : ℝ≥0, (σ : ℝ) ∈ Ioo (0 : ℝ) ε →
      ∀ᶠ k in atTop, ∃ c : Finset (P (some k)).flow.SpaceTime,
        (c.card : ℝ) ≤ C₀ * (σ : ℝ) ^ (-(m : ℝ) - ε) ∧
        ∀ z : (P (some k)).flow.SpaceTime,
          ((ρ k).point z, (z.time : ℝ)) ∈ scaleNormalizedStrongQuantitativeStratum
            (ρ k).toNashSupportRow.solution (ρ k).kernel ε m σ (ENNReal.ofReal ε) →
          ∀ hb : ((X (some k)).time : ℝ) - Tm ∈ (P (some k)).times,
            z ∈ (P (some k)).flow.parabolicNeighborhood (X (some k)) Ar Tm 0 hb →
            ∃ p ∈ c, ∃ hp : (p.time : ℝ) - (((ρ' * σ) / 8) ^ 2 : ℝ≥0) ∈ (P (some k)).times,
              z ∈ (P (some k)).flow.parabolicNeighborhood p ((ρ' * σ) / 8)
                (((ρ' * σ) / 8) ^ 2) (((ρ' * σ) / 8) ^ 2) hp := by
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
  obtain ⟨C₀, hC₀, hcov⟩ := nashRowPoleStratumCoverAnyM' P C W hS τ₀ Y₀ hτ₀ ρ hTop m ε hε
    (v + ε ^ 2 / 4) (by rwa [add_sub_cancel_right]) hsT (Ar + A') ρ' hρ'
  refine ⟨C₀, hC₀, fun σ hσ => ?_⟩
  filter_upwards [hcov σ hσ, hA'] with k hk hk'
  obtain ⟨c, hcN, hc⟩ := hk
  obtain ⟨hs, hsub⟩ := hk'
  refine ⟨c, hcN, fun z hz hb' hzP => ?_⟩
  obtain ⟨hsz, hW⟩ := hsub z hb' hzP
  exact hc z hz hs hsz hW

private theorem poleCoverOne_pointConvergesWithin_empty {I : Option ℕ → Set ℝ} {A : Set ℝ}
    {F : ∀ o, MetricFlow.{u} (I o)} {C : Correspondence.{u, u} F A} {J : Set ℝ}
    {T : ∀ o, I o} {x : ∀ o, (F o).Slice (T o)}
    (h : C.PointConvergesWithin T x J) : C.PointConvergesWithin T x ∅ := by
  refine ⟨h.1, fun a b hab => ?_⟩
  obtain ⟨_, _, E, hE, hgood, hvol, hW⟩ := h.2 a b hab
  refine ⟨by simp, .of_forall (fun _ => by simp), E, hE, ?_, hvol, hW⟩
  exact hgood.mono fun _ hn => ⟨by simp, hn.2⟩

/-- **Child K1, proved** (`NashRowStratumCoverTopStatement'`): `nashRowStratumCover'_of_rowCover`
at `m = n + 1` over `nashRowStratumRowCoverAnyM'`, with the given row points in place of `hIn`. -/
theorem nashRowStratumCoverTop' : NashRowStratumCoverTopStatement'.{u} E := by
  classical
  intro I P A C W hS hd τ₀ Y₀ hτ₀ ρ hTop x₀ hb Ar Tm hbase ε hε hmargin ρ' hρ'
  have hord : (P none).times.OrdConnected := hS.ordConnected_times none
  have hC : ∀ a b, Icc a b ⊆ (P none).times → volume (Icc a b \ A) = 0 :=
    fun a b hab => (hS.converges a b (hab.trans (P none).subset)).1
  have hadmit : ∀ a b, Icc a b ⊆ (P none).times →
      ∀ᶠ n in atTop, Icc a b ⊆ (P (some n)).times := fun a b hab =>
    (hS.converges a b (hab.trans (P none).subset)).2.1.mono
      fun n hn _ ht => hS.fullyDefined (some n) (hn.1 ht)
  let d : ∀ n : ℕ, (P (some n)).flow.SpaceTime := fun n => Classical.choice (hd n)
  obtain ⟨xs, hxs⟩ := hS.exists_pointConvergesWithin_extend x₀ d
  have hε0 : 0 < ε := hε.1
  let Tm₁ : ℝ≥0 := Tm + ⟨ε ^ 2 / 2, by positivity⟩
  let M : ℝ≥0 := Tm + ⟨ε ^ 2, by positivity⟩
  have hTm₁ : (Tm₁ : ℝ) = Tm + ε ^ 2 / 2 := NNReal.coe_add _ _
  have hM : (M : ℝ) = Tm + ε ^ 2 := NNReal.coe_add _ _
  have hε2 : 0 < ε ^ 2 := by positivity
  have hm₀₁ : Tm < Tm₁ := by rw [← NNReal.coe_lt_coe, hTm₁]; linarith
  have hm₁M : Tm₁ < M := by rw [← NNReal.coe_lt_coe, hTm₁, hM]; linarith
  have hbaseM : (x₀.time : ℝ) - M ∈ (P none).times := by
    rw [hM]; convert hmargin using 1; ring
  have hbase₁ : (x₀.time : ℝ) - Tm₁ ∈ (P none).times :=
    hord.out hmargin hbase ⟨by rw [hTm₁]; linarith, by rw [hTm₁]; linarith⟩
  have hmargin₁ : (x₀.time : ℝ) - Tm₁ - ε ^ 2 / 4 ∈ (P none).times :=
    hord.out hmargin hbase ⟨by rw [hTm₁]; linarith, by rw [hTm₁]; linarith⟩
  obtain ⟨C₀, hC₀, hrc⟩ := nashRowStratumRowCoverAnyM' P C W hS τ₀ Y₀ hτ₀ ρ hTop
    (Module.finrank ℝ E + 1) (extend x₀ xs) hxs (Ar + 1) Tm₁ hbase₁ ε hε hmargin₁ ρ' hρ'
  refine ⟨C₀, hC₀, fun σ hσ Q hQ => ?_⟩
  have hσ0 : (0 : ℝ) < σ := hσ.1
  have hr : 0 < ρ' * σ := mul_pos (by exact_mod_cast hρ'.1) (by exact_mod_cast hσ.1)
  have hrσ : (ρ' : ℝ) * σ ≤ σ := mul_le_of_le_one_left hσ0.le hρ'.2
  have hsq : (((ρ' * σ) ^ 2 : ℝ≥0) : ℝ) ≤ ε ^ 2 := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (hrσ.trans hσ.2.le) 2
  have hdeep : (x₀.time : ℝ) - Tm - (((ρ' * σ) ^ 2 : ℝ≥0) : ℝ) ∈ (P none).times :=
    hord.out hmargin hbase ⟨by linarith, by linarith [((ρ' * σ) ^ 2).coe_nonneg]⟩
  let S : ∀ o, Set (P o).flow.SpaceTime := fun o => match o with
    | none => Q
    | some k => {z | ((ρ k).point z, (z.time : ℝ)) ∈ scaleNormalizedStrongQuantitativeStratum
        (ρ k).toNashSupportRow.solution (ρ k).kernel ε (Module.finrank ℝ E + 1) σ
          (ENNReal.ofReal ε)}
  have happrox : ∀ z ∈ S none, ∃ y : ∀ o, (P o).flow.SpaceTime,
      y none = z ∧ C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ ∧
        ∀ᶠ n in atTop, y (some n) ∈ S (some n) := by
    intro z hz
    obtain ⟨ys, hys⟩ := hS.exists_pointConvergesWithin_extend z d
    have hzS : z ∈ nashRowStrongLimitStratum C W ρ ε σ (Module.finrank ℝ E + 1) := (hQ hz).1.1
    exact ⟨extend z ys, rfl, poleCoverOne_pointConvergesWithin_empty hys,
      hzS (extend z ys) rfl hys⟩
  obtain ⟨c, hcQ, hcN, hc⟩ := exists_finset_localized_cover_before_pole C hC hord hadmit
    (extend x₀ xs) (poleCoverOne_pointConvergesWithin_empty hxs) (lt_add_one Ar) hm₀₁ hm₁M hr
    hbase hbaseM hdeep S (fun z hz => (hQ hz).1.2)
    (C₀ * (σ : ℝ) ^ (-((Module.finrank ℝ E + 1 : ℕ) : ℝ) - ε)) happrox
    ((hrc σ hσ).mono fun _ ⟨c, hcN, hcov⟩ => ⟨c, hcN, fun z hz hb hzP => hcov z hz hb hzP⟩)
  exact ⟨c, fun q hq => (hcQ hq).1, hcN, fun z hz => hc z ⟨hz, (hQ hz).2⟩⟩

/-- **Child K, proved** (`NashRowRadiusPoleCoverOneStatement'`). -/
theorem nashRowRadiusPoleCoverOne' : NashRowRadiusPoleCoverOneStatement'.{u} E :=
  nashRowRadiusPoleCoverOne'_of_children nashRowStratumCoverTop' nashRowOffStratumRadiusOne'

/-- **Child 2 (`NashRowRadiusNullAeStatement'`), proved**: `nashRowRadiusNullAe'_of_cover` over
child K. -/
theorem nashRowRadiusNullAe' : NashRowRadiusNullAeStatement'.{u} E :=
  nashRowRadiusNullAe'_of_cover nashRowRadiusPoleCoverOne'

end RicciFlow.Bamler.Structure
