/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashRowRadiusSublevelCoverUpperSplit
import RicciFlow.Bamler.MetricFlow.PointConvergenceCover
import RicciFlow.Bamler.MetricFlow.PointConvergenceNeighborhood
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDomain
import RicciFlow.Topology.IntervalAdmission

/-! # Child U1 (`NashRowStratumCoverStatement'`) over the row covers

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Prop_prelim_quanti_strat_XX` (b)
(l.4919–4923), whose proof combines Prop 15.21, Prop 15.22, Prop 15.12, Bamler I's basic
covering and `Lem_pass_covering_limit` (l.4869–4896).

The proof splits along the two halves of that combination.

* **Child U1a** `NashRowStratumRowCoverStatement'` (open): the row half. For a pole sequence
  `X_k → x₀` within the correspondence, eventually each row's stratum inside
  `P*(X_k; A, Tm, 0)` is covered by at most `C₀ σ^{-m-ε}` cells `P*(·; ρ'σ/8)`, with `C₀`
  independent of `k` and `σ`.
* **The limit half (proved here)**, `exists_finset_localized_cover_before_pole`:
  `Lem_pass_covering_limit` for a pole that need not be the terminal time of the rows. The
  template `exists_finset_localized_parabolicNeighborhood_cover_of_convergent_source_covers`
  needs the row poles at the row tops and at the limit time; here the limit set lies strictly
  before the pole, which gives the forward clause eventually, and the row base times come from
  compact-interval admission. The target centres lie in the prescribed limit set, so the
  refinement to subsets `Q` is automatic.
* `nashRowStratumCover'_of_rowCover` (proved): the pole sequence and the approximants of the
  points of `Q` are `Setting.exists_pointConvergesWithin_extend`; the row approximants lie
  eventually in the row strata because `Q ⊆ 𝒮̃` is an `eventualPointLimit` within `W`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology Manifold ContDiff ENNReal NNReal

universe u v uE
namespace RicciFlow.Bamler.Structure

/-! ## The limit half: passing row covers to the limit before a non-terminal pole -/

section Limit

variable {I : Option ℕ → Set ℝ} {A : Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)}

private theorem pointConvergesWithin_empty_of_within
    {C : Correspondence.{u, v} F A} {J : Set ℝ} {T : ∀ o, I o} {x : ∀ o, (F o).Slice (T o)}
    (h : C.PointConvergesWithin T x J) : C.PointConvergesWithin T x ∅ := by
  refine ⟨h.1, fun a b hab => ?_⟩
  obtain ⟨_, _, E, hE, hgood, hvol, hW⟩ := h.2 a b hab
  refine ⟨by simp, .of_forall (fun _ => by simp), E, hE, ?_, hvol, hW⟩
  exact hgood.mono fun _ hn => ⟨by simp, hn.2⟩

/-- **`Lem_pass_covering_limit` before a non-terminal pole** (l.4869–4896). Row covers of the
row sets `S (some n)` inside `P*(x_n; A₁, m₁, 0)` by at most `N` cells of radius `r/8` give a
cover of `S none ∩ P*(x_∞; A₀, m₀, 0)` by at most `N` cells of radius `r` with centres in that
set, provided `S none` lies strictly before `t(x_∞)`. The pole times `t(x_n)` may move and need
not be the greatest row times. -/
theorem exists_finset_localized_cover_before_pole (C : Correspondence.{u, v} F A)
    (hC : ∀ a b, Icc a b ⊆ I none → volume (Icc a b \ A) = 0)
    (hTimes : (I none).OrdConnected)
    (hadmit : ∀ a b, Icc a b ⊆ I none → ∀ᶠ n in atTop, Icc a b ⊆ I (some n))
    (x : ∀ o, (F o).SpaceTime)
    (hx : C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅)
    {A₀ A₁ m₀ m₁ M r : ℝ≥0} (hA : A₀ < A₁) (hm : m₀ < m₁) (hmM : m₁ < M) (hr : 0 < r)
    (hbase₀ : ((x none).time : ℝ) - m₀ ∈ I none)
    (hbaseM : ((x none).time : ℝ) - M ∈ I none)
    (hdeep : ((x none).time : ℝ) - m₀ - (r ^ 2 : ℝ≥0) ∈ I none)
    (S : ∀ o, Set (F o).SpaceTime)
    (hbefore : ∀ z ∈ S none, (z.time : ℝ) < (x none).time) (N : ℝ)
    (happrox : ∀ z ∈ S none, ∃ y : ∀ o, (F o).SpaceTime,
      y none = z ∧ C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ ∧
        ∀ᶠ n in atTop, y (some n) ∈ S (some n))
    (hcover : ∀ᶠ n in atTop, ∃ c : Finset (F (some n)).SpaceTime,
      (c.card : ℝ) ≤ N ∧ ∀ z ∈ S (some n),
        ∀ hb : ((x (some n)).time : ℝ) - m₁ ∈ I (some n),
          z ∈ (F (some n)).parabolicNeighborhood (x (some n)) A₁ m₁ 0 hb →
            ∃ p ∈ c, ∃ hp : (p.time : ℝ) - ((r / 8) ^ 2 : ℝ≥0) ∈ I (some n),
              z ∈ (F (some n)).parabolicNeighborhood p (r / 8)
                ((r / 8) ^ 2) ((r / 8) ^ 2) hp) :
    ∃ c : Finset (F none).SpaceTime,
      (c : Set _) ⊆ S none ∩ (F none).parabolicNeighborhood (x none) A₀ m₀ 0 hbase₀ ∧
      (c.card : ℝ) ≤ N ∧ ∀ z ∈ S none ∩
        (F none).parabolicNeighborhood (x none) A₀ m₀ 0 hbase₀,
        ∃ p ∈ c, ∃ hp : (p.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I none,
          z ∈ (F none).parabolicNeighborhood p r (r ^ 2) (r ^ 2) hp := by
  classical
  have hN : 0 ≤ N := by
    obtain ⟨_, c, hc, _⟩ := hcover.exists
    exact (Nat.cast_nonneg c.card).trans hc
  have htx := ((C.pointConvergesWithin_iff _ _ _).mp hx).1
  have hm₁M : (m₁ : ℝ) < M := by exact_mod_cast hmM
  have hm₁ : (0 : ℝ) < m₁ := lt_of_le_of_lt m₀.coe_nonneg (by exact_mod_cast hm)
  have hbase₁ : ((x none).time : ℝ) - m₁ ∈ I none :=
    hTimes.out hbaseM (x none).time.2 ⟨by linarith, by linarith⟩
  have hsourceBase : ∀ᶠ n in atTop, ((x (some n)).time : ℝ) - m₁ ∈ I (some n) :=
    Set.eventually_sub_mem_of_compact_interval_admission hTimes hadmit htx
      (x none).time.2 hbaseM hm₁ hm₁M
  let U : ∀ o, Set (F o).SpaceTime := fun o => match o with
    | none => S none ∩ (F none).parabolicNeighborhood (x none) A₀ m₀ 0 hbase₀
    | some n => {z | z ∈ S (some n) ∧
        ∃ hb : ((x (some n)).time : ℝ) - m₁ ∈ I (some n),
          z ∈ (F (some n)).parabolicNeighborhood (x (some n)) A₁ m₁ 0 hb}
  have hbaseU : ∀ z ∈ U none, (z.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I none := by
    intro z hz
    apply hTimes.out hdeep z.time.2
    have hl : ((x none).time : ℝ) - m₀ ≤ (z.time : ℝ) := hz.2.1
    exact ⟨sub_le_sub_right hl _, sub_le_self _ (r ^ 2).coe_nonneg⟩
  have happroxU : ∀ z ∈ U none, ∃ y : ∀ o, (F o).SpaceTime,
      y none = z ∧ C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ ∧
        ∀ᶠ n in atTop, y (some n) ∈ U (some n) := by
    intro z hz
    obtain ⟨y, hy0, hy, hymem⟩ := happrox z hz.1
    refine ⟨y, hy0, hy, ?_⟩
    have hty := ((C.pointConvergesWithin_iff _ _ _).mp hy).1
    have hlt : ((y none).time : ℝ) < (x none).time := by
      rw [hy0]
      exact hbefore z hz.1
    obtain ⟨d, hd1, hd2⟩ := exists_between hlt
    have hup : ∀ᶠ n in atTop,
        ((y (some n)).time : ℝ) ≤ (x (some n)).time + ((0 : ℝ≥0) : ℝ) := by
      filter_upwards [hty.eventually (gt_mem_nhds hd1), htx.eventually (lt_mem_nhds hd2)]
        with n h1 h2
      simp only [NNReal.coe_zero, add_zero]
      linarith
    have he := C.eventually_mem_parabolicNeighborhood_of_pointConverges_of_eventually_time_le
      hC hTimes x y hx hy hA hm hbase₀ hbase₁ hsourceBase hup
      (by simpa only [hy0] using hz.2)
    exact hymem.and he
  have hcoverU : ∀ᶠ n in atTop, ∃ c : Finset (F (some n)).SpaceTime,
      c.card ≤ ⌊N⌋₊ ∧ ∀ z ∈ U (some n), ∃ p ∈ c,
        ∃ hb : (p.time : ℝ) - ((r / 8) ^ 2 : ℝ≥0) ∈ I (some n),
          z ∈ (F (some n)).parabolicNeighborhood p (r / 8) ((r / 8) ^ 2) ((r / 8) ^ 2) hb := by
    filter_upwards [hcover] with n hn
    obtain ⟨c, hc, hcov⟩ := hn
    refine ⟨c, Nat.le_floor hc, ?_⟩
    intro z hz
    obtain ⟨hb, hmem⟩ := hz.2
    exact hcov z hz.1 hb hmem
  obtain ⟨c, hcU, hcN, hc⟩ :=
    C.exists_finset_parabolicNeighborhood_cover_of_convergent_source_covers
      hC hTimes hadmit U ⌊N⌋₊ hr hbaseU happroxU hcoverU
  exact ⟨c, hcU, (Nat.cast_le.mpr hcN).trans (Nat.floor_le hN), hc⟩

end Limit

/-! ## The row half (child) and the closer -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

variable (E) in
/-- **Child U1a: uniform row covers of the row strata** (the row half of
`Prop_prelim_quanti_strat_XX` (b), l.4919–4923, i.e. Prop 15.21 with Prop 15.22, Prop 15.12 and
Bamler I's basic covering on the rows). For a sequence `X_k → X_∞` within the correspondence
(time-wise on `W`), `A, Tm` with `t(X_∞) - Tm ∈ I`, `ε ∈ (0, 1)` with the margin
`t(X_∞) - Tm - ε²/4 ∈ I`, `m < n` and `ρ' ∈ (0, 1]`, there is `C₀` such that for every
`σ ∈ (0, ε)`, for large `k`, the points of row `k` in the row stratum
`scaleNormalizedStrongQuantitativeStratum` and in `P*(X_k; A, Tm, 0)` are covered by the cells
`P*(p; ρ'σ/8)` of at most `C₀ σ^{-m-ε}` centres.

*Why true.* This is `exists_finset_refined_strong_cover_of_ricciFlowOn` (margin `ε²/4`, pole at
the row top with `-Y ≤ 𝒩_p(τ₀)`) on the row Ricci flow of `ρ k`, with the pole `X_k` moved to
the row pole `p_k` at `top_k`. As in `NashSupportRowUniformNashFloorStatement`: fix a limit time
`s < t(X_∞) - Tm - ε²/4` (left-openness); the rows' conjugate measures at `s` converge to the
limit one, so with `X_k → X_∞` and `H_n`-concentration `d_{W_1}^s(ν_{X_k; s}, ν_{p_k; s}) ≤ A'`
uniformly; hence `P*(X_k; A, Tm, 0) ⊆ P*(p_k; A + A', top_k - s, 0)` (`W₁`-monotonicity,
Bamler I Prop 9.4). The depths `top_k - s` lie in a compact interval because the tops are
bounded by `T` and `t(X_k) → t(X_∞)`, and the template's constant is continuous in `(A, Tm)`,
so one `C₀` serves every `k`. The row strata and the row cells are those of the support pair
(`realize`: the row metric flow is the restriction of the support pair of `ν_{p_k}`, whose
points are all of `M_k` since the kernel is positive). Eventually `[s, t(X_∞)]` lies in the row
times (compact-interval admission), which gives the anchor `a = min(top_k - τ₀, s)`. -/
def NashRowStratumRowCoverStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ),
    Setting P C W (bamlerHn (Module.finrank ℝ E)) → (∀ o, (P o).times.Nontrivial) →
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ m : ℕ, m < Module.finrank ℝ E →
    ∀ X : ∀ o, (P o).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W →
      (∃ b ∈ (P none).times, ((X none).time : ℝ) < b) →
    ∀ (Ar Tm : ℝ≥0), ((X none).time : ℝ) - Tm ∈ (P none).times →
    ∀ ε : ℝ, ε ∈ Ioo (0 : ℝ) 1 → ((X none).time : ℝ) - Tm - ε ^ 2 / 4 ∈ (P none).times →
    ∀ ρ' : ℝ≥0, (ρ' : ℝ) ∈ Ioc (0 : ℝ) 1 →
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
                (((ρ' * σ) / 8) ^ 2) (((ρ' * σ) / 8) ^ 2) hp

/-- **Child U1 over U1a** (`Prop_prelim_quanti_strat_XX` (b), l.4919–4923, refined to subsets):
U1a at the enlarged piece `P*(X_k; A + 1, Tm + ε²/2, 0)`, passed to the limit by
`exists_finset_localized_cover_before_pole` with the limit set `Q`. -/
theorem nashRowStratumCover'_of_rowCover (hrow : NashRowStratumRowCoverStatement'.{u} E) :
    NashRowStratumCoverStatement'.{u} E := by
  classical
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ hTop m hm x₀ hb Ar Tm hbase ε hε hmargin ρ' hρ'
  have hord : (P none).times.OrdConnected := hS.ordConnected_times none
  have hC : ∀ a b, Icc a b ⊆ (P none).times → volume (Icc a b \ A) = 0 :=
    fun a b hab => (hS.converges a b (hab.trans (P none).subset)).1
  have hadmit : ∀ a b, Icc a b ⊆ (P none).times →
      ∀ᶠ n in atTop, Icc a b ⊆ (P (some n)).times := fun a b hab =>
    (hS.converges a b (hab.trans (P none).subset)).2.1.mono
      fun n hn _ ht => hS.fullyDefined (some n) (hn.1 ht)
  have hd : ∀ n : ℕ, Nonempty (P (some n)).flow.SpaceTime := fun n => by
    obtain ⟨t, ht, -⟩ := hIn (some n)
    obtain ⟨p⟩ := ((P (some n)).conjugate.probability ⟨t, ht⟩).nonempty
    exact ⟨⟨⟨t, ht⟩, p⟩⟩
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
  obtain ⟨C₀, hC₀, hrc⟩ := hrow P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop m hm (extend x₀ xs) hxs hb
    (Ar + 1) Tm₁ hbase₁ ε hε hmargin₁ ρ' hρ'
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
        (ρ k).toNashSupportRow.solution (ρ k).kernel ε m σ (ENNReal.ofReal ε)}
  have happrox : ∀ z ∈ S none, ∃ y : ∀ o, (P o).flow.SpaceTime,
      y none = z ∧ C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ ∧
        ∀ᶠ n in atTop, y (some n) ∈ S (some n) := by
    intro z hz
    obtain ⟨ys, hys⟩ := hS.exists_pointConvergesWithin_extend z d
    have hzS : z ∈ nashRowStrongLimitStratum C W ρ ε σ m := (hQ hz).1.1
    exact ⟨extend z ys, rfl, pointConvergesWithin_empty_of_within hys,
      hzS (extend z ys) rfl hys⟩
  obtain ⟨c, hcQ, hcN, hc⟩ := exists_finset_localized_cover_before_pole C hC hord hadmit
    (extend x₀ xs) (pointConvergesWithin_empty_of_within hxs) (lt_add_one Ar) hm₀₁ hm₁M hr
    hbase hbaseM hdeep S (fun z hz => (hQ hz).1.2) (C₀ * (σ : ℝ) ^ (-(m : ℝ) - ε)) happrox
    ((hrc σ hσ).mono fun _ ⟨c, hcN, hcov⟩ => ⟨c, hcN, fun z hz hb hzP => hcov z hz hb hzP⟩)
  exact ⟨c, fun q hq => (hcQ hq).1, hcN, fun z hz => hc z ⟨hz, (hQ hz).2⟩⟩

end RicciFlow.Bamler.Structure
