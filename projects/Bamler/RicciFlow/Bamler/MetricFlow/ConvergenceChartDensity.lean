/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDerived
import RicciFlow.Bamler.MetricFlow.FlowBoxConjugateMeasure

/-!
# The density line of Theorem 9.21(a) before the terminal slice (lane item A0e)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Theorem 9.21(a) (`Thm_smooth_convergence`, arXiv v2 `synthflow31-arxiv-2.tex`), in the owner's
atlas form (`ConvergenceChart`, frozen). Review R-L9B of IC-99 (finding F1, advisory A1) found that
the hypothesis `IsChartDensity` of `ConvergenceChart.density_tendsto_interior` asks for chart
densities at every relatively interior chart time, a maximum of `I o` included, so that the result
says nothing about a pair whose terminal measure is singular on a regular chart (V-9's example E,
the project notes), and that no library producer of the hypothesis
exists. This file removes the terminal slice from the hypothesis and supplies it.

## Main results

- `nonterminalDensity hI μ` (the supplier): for a metric flow `F` over an order-connected `I'`
  and a conjugate heat flow `μ` of `F`, one function `v ≥ 0` on space-time
  (`nonterminalDensity_nonneg`) that is a continuous chart density of `μ` at every relatively
  interior chart time `s` that is not a maximum of `I'` (`continuous_nonterminalDensity`,
  `comap_eq_withDensity_nonterminalDensity`). Hence `isChartDensityBefore_nonterminalDensity`:
  `IsChartDensityBefore F t₀` holds for every **admissible** `t₀`, i.e. `t₀ ≤ tm` for every
  greatest element `tm` of `I'` (vacuous when `I'` has no greatest element, in which case also
  `IsChartDensity F μ v`, `isChartDensity_nonterminalDensity`). Admissibility is exactly what
  keeps the terminal slice out: `s < t₀ ≤ max I'` forces `s` to be non-terminal; for `t₀ > max I'`
  the predicate `IsChartDensityBefore F t₀` reaches the terminal slice.
- `exists_rightOpen_subset_times_iff`: Definition 9.11(5) (`RegularChart.conjugate`, which acts on
  right-open order-connected subsets of the chart times) reaches a relatively interior chart time
  `s` exactly when `s` is not a maximum of `I'`.
- `eq_nonterminalDensity_of_isChartDensityBefore` (review R-A0E, A2): every nonnegative chart
  density before an admissible time agrees with the supplier at the chart times before it.
- `ConvergenceChart.density_tendsto_before` (R-L9B A1's variant): the conclusion of
  `density_tendsto_interior` from `IsChartDensityBefore t₀` at the interior limit-chart times
  `t₀` only.
- `ConvergenceChart.nonterminalDensity_tendsto` and `ConvergenceChart.exists_density_tendsto`:
  **the density line of Theorem 9.21(a), chartwise, with no density hypothesis**: the supplier's
  densities `v^o` satisfy `v^n ∘ ψ_n → v^∞` in `C^∞_loc` at the interior limit-chart times.

## Route

The supplier is a thin adapter over Air's FB-8 engine `regularPartConjugateDensity`
(`FlowBoxConjugateMeasure`, journal Theorem 9.12(d) chartwise), which glues the densities given by
Definition 9.11(5) on right-open sets of chart times across charts
(`RegularChart.density_eq_of_slice_eq_of_sigmaCompact`: slice transitions are local Riemannian
isometries, and continuous densities of one measure agree). It is applied to the conjugate heat
flow restricted to the non-terminal times `nonterminalTimes I'` (`I'` without its greatest
element), a right-open order-connected set (`exists_gt_mem_nonterminalTimes`), so the engine's
right-openness hypothesis holds and `v ≥ 0` everywhere. The chart-time slices are continuous since
`IsConjugateHeatOn` carries smooth slices at every time of its closed interval.

For the atlas corollary, the hypothesis of `density_tendsto_before` asks for densities of every
stage before every interior limit-chart time `t₀`, and neither `Setting` nor F0 gives
`t₀ ∈ I (some n)` for every `n`: F0's `eventually_embedding` gives it only for large `n`
(`ConvergenceChart.eventually_mem_times`), and an early stage may end before `t₀`. Since `C^∞_loc`
convergence depends only on a tail, the corollary applies the hereditary field (f) along the shift
`k ↦ k + N` (`ConvergenceChart.conjugate_tendsto`), where every stage contains `t₀`, and returns
with `CInfLocConvergesOn.of_tail`. So the corollary holds on the full interior; no deviation (in
particular no variable terminal times) is needed.

Plan: the lead's A0e brief (from R-L9B A1, A8), on scout S-L9's union-of-domains route
(the project notes).

## Labels

`density_tendsto_before` is **C given** its hypotheses (an atlas member, `Setting` and chart
densities before every interior limit-chart time): the chartwise density line of (a) below
`t_max`, on the ground of V-9's Claim 1 note (statement-level); its hypothesis no longer includes
any terminal slice of the limit flow, and includes a stage's terminal slice only if that stage
ends before an interior limit-chart time. `nonterminalDensity_tendsto` and `exists_density_tendsto`
are **C given** an atlas member and `Setting`, on the same ground, with no density hypothesis. The
supplier, the set of non-terminal times, the chart check, the agreement lemma and the generic
lemmas are **P**
(infrastructure; the two definitions are data constructions, not hypotheses or packaged claims).
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence

attribute [local instance] borelOf

/-! ## Non-terminal times -/

section NonterminalTimes

variable {I' : Set ℝ}

/-- **The non-terminal times** of a time set `I'`: the times of `I'` with a later time of `I'`,
that is, `I'` without its greatest element, if any (`mem_nonterminalTimes_iff`). Definition 9.11(5)
acts on right-open sets of chart times, which avoid the greatest element of `I'`. Infrastructure
(P). -/
def nonterminalTimes (I' : Set ℝ) : Set ℝ :=
  {t | t ∈ I' ∧ ∃ r ∈ I', t < r}

/-- The non-terminal times of `I'` lie in `I'`. Infrastructure (P). -/
theorem nonterminalTimes_subset : nonterminalTimes I' ⊆ I' :=
  fun _ ht => ht.1

/-- A time of `I'` is non-terminal exactly when it is not a greatest element of `I'`.
Infrastructure (P). -/
theorem mem_nonterminalTimes_iff {t : ℝ} :
    t ∈ nonterminalTimes I' ↔ t ∈ I' ∧ ¬ IsGreatest I' t := by
  constructor
  · rintro ⟨ht, r, hr, htr⟩
    exact ⟨ht, fun h => absurd (h.2 hr) (not_le.2 htr)⟩
  · rintro ⟨ht, hg⟩
    refine ⟨ht, ?_⟩
    by_contra h
    exact hg ⟨ht, fun r hr => not_lt.1 fun hlt => h ⟨r, hr, hlt⟩⟩

/-- The non-terminal times of an interval form an interval. Infrastructure (P). -/
theorem ordConnected_nonterminalTimes (hI : I'.OrdConnected) :
    (nonterminalTimes I').OrdConnected := by
  refine ⟨fun a ha b hb t ht => ⟨hI.out ha.1 hb.1 ht, ?_⟩⟩
  obtain ⟨r, hr, hbr⟩ := hb.2
  exact ⟨r, hr, ht.2.trans_lt hbr⟩

/-- The non-terminal times of an interval have no greatest element (they are right-open).
Infrastructure (P). -/
theorem exists_gt_mem_nonterminalTimes (hI : I'.OrdConnected) :
    ∀ s ∈ nonterminalTimes I', ∃ t ∈ nonterminalTimes I', s < t := by
  rintro s ⟨hs, r, hr, hsr⟩
  have hm : (s + r) / 2 ∈ Icc s r := ⟨by linarith, by linarith⟩
  exact ⟨(s + r) / 2, ⟨hI.out hs hr hm, r, hr, by linarith⟩, by linarith⟩

/-- **Below an admissible time every time is non-terminal**: if `t₀ ≤ tm` for every greatest
element `tm` of `I'`, then every time `s < t₀` of `I'` is non-terminal. Infrastructure (P). -/
theorem mem_nonterminalTimes_of_lt {t₀ s : ℝ} (ht₀ : ∀ tm, IsGreatest I' tm → t₀ ≤ tm)
    (hs : s ∈ I') (hst : s < t₀) : s ∈ nonterminalTimes I' :=
  mem_nonterminalTimes_iff.2 ⟨hs, fun h => absurd (ht₀ s h) (not_le.2 hst)⟩

end NonterminalTimes

/-! ## The supplier -/

section Supplier

variable {I' : Set ℝ} {F : MetricFlow.{u} I'}

/-- **Definition 9.11(5) reaches exactly the non-terminal chart times.** For a metric flow over an
interval `I'` and a relatively interior time `s` of a regular chart `φ` (`s ∈ φ.openTimes`), there
is a right-open order-connected set of chart times containing `s` (a set on which
`RegularChart.conjugate` gives a density) if and only if `s` is not a maximum of `I'`. The
right-open set is `[s, r)` for a later chart time `r`. Infrastructure (P). -/
theorem exists_rightOpen_subset_times_iff (hI : I'.OrdConnected) (φ : F.RegularChart) {s : ℝ}
    (hs : s ∈ φ.openTimes) :
    (∃ J ⊆ φ.times, J.OrdConnected ∧ (∀ a ∈ J, ∃ b ∈ J, a < b) ∧ s ∈ J) ↔
      ¬ IsGreatest I' s := by
  constructor
  · rintro ⟨J, hJ, -, hJr, hsJ⟩ hg
    obtain ⟨b, hbJ, hsb⟩ := hJr s hsJ
    exact absurd (hg.2 (φ.times_subset (hJ hbJ))) (not_le.2 hsb)
  · intro hg
    have hsI : s ∈ I' := φ.times_subset hs.1
    obtain ⟨-, r, hr, hsr⟩ := mem_nonterminalTimes_iff.2 ⟨hsI, hg⟩
    obtain ⟨r', -, hr'φ, hsr'⟩ := exists_gt_mem_of_mem_nhdsWithin hI hs.2 subset_rfl hsI hr hsr
    refine ⟨Ico s r', fun t ht => φ.ordConnected_times.out hs.1 hr'φ ⟨ht.1, ht.2.le⟩,
      ordConnected_Ico, fun a ha => ⟨(a + r') / 2, ⟨?_, ?_⟩, ?_⟩, ⟨le_rfl, hsr'⟩⟩
    · linarith [ha.1, ha.2]
    · linarith [ha.2]
    · linarith [ha.2]

/-- **The supplier of A0e: the density of a conjugate heat flow before the terminal slice.** For a
metric flow `F` over an interval `I'` and a conjugate heat flow `μ` of `F`, the density on the
regular part (journal Theorem 9.12(d), Air's `regularPartConjugateDensity`, glued from
Definition 9.11(5) across charts) of `μ` restricted to the non-terminal times of `I'`: at a
regular point `z` with `𝔱(z)` non-terminal, the continuous density of `μ_{𝔱(z)}` at `z` read in a
chosen chart; elsewhere (off the regular part, and on the terminal slice) `0`. It is a chart
density of `μ` at every non-terminal relatively interior chart time
(`comap_eq_withDensity_nonterminalDensity`). Infrastructure (P), a data construction. -/
def nonterminalDensity (hI : I'.OrdConnected) (μ : F.ConjugateHeatFlow) : F.SpaceTime → ℝ :=
  regularPartConjugateDensity nonterminalTimes_subset (ordConnected_nonterminalTimes hI)
    (μ.restrict F nonterminalTimes_subset)

/-- **The supplier is nonnegative** everywhere. Infrastructure (P). -/
theorem nonterminalDensity_nonneg (hI : I'.OrdConnected) (μ : F.ConjugateHeatFlow)
    (z : F.SpaceTime) : 0 ≤ nonterminalDensity hI μ z :=
  regularPartConjugateDensity_nonneg nonterminalTimes_subset (ordConnected_nonterminalTimes hI)
    (μ.restrict F nonterminalTimes_subset) (exists_gt_mem_nonterminalTimes hI) z

/-- **The supplier has continuous chart-time slices** at the non-terminal relatively interior
chart times: `y ↦ v(φ(y, s))` is continuous (indeed smooth, as a slice of a classical solution of
the conjugate heat equation). Infrastructure (P). -/
theorem continuous_nonterminalDensity (hI : I'.OrdConnected) (μ : F.ConjugateHeatFlow)
    (φ : F.RegularChart) {s : ℝ} (hs : s ∈ φ.openTimes) (hsm : ¬ IsGreatest I' s) :
    Continuous fun y => nonterminalDensity hI μ (φ.toSpaceTime (y, ⟨s, hs.1⟩)) :=
  continuous_regularPartConjugateDensity_toSpaceTime nonterminalTimes_subset
    (ordConnected_nonterminalTimes hI) (μ.restrict F nonterminalTimes_subset)
    (exists_gt_mem_nonterminalTimes hI) φ hs
    (mem_nonterminalTimes_iff.2 ⟨φ.times_subset hs.1, hsm⟩)

/-- **The supplier is a chart density of `μ`** at every non-terminal relatively interior chart
time `s`: `φ_s^* μ_s = v(φ(·, s)) dg'_s` (journal Theorem 9.12(d) chartwise, for the times where
Definition 9.11(5) applies). Infrastructure (P). -/
theorem comap_eq_withDensity_nonterminalDensity (hI : I'.OrdConnected) (μ : F.ConjugateHeatFlow)
    (φ : F.RegularChart) {s : ℝ} (hs : s ∈ φ.openTimes) (hsm : ¬ IsGreatest I' s) :
    Measure.comap (φ.slice ⟨s, hs.1⟩) (μ.probability ⟨s, φ.times_subset hs.1⟩).toMeasure =
      (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)).withDensity
        fun y => ENNReal.ofReal (nonterminalDensity hI μ (φ.toSpaceTime (y, ⟨s, hs.1⟩))) :=
  comap_eq_withDensity_regularPartConjugateDensity nonterminalTimes_subset
    (ordConnected_nonterminalTimes hI) (μ.restrict F nonterminalTimes_subset)
    (exists_gt_mem_nonterminalTimes hI) φ hs
    (mem_nonterminalTimes_iff.2 ⟨φ.times_subset hs.1, hsm⟩)

/-- **The supplier is a chart density before every admissible time** (`IsChartDensityBefore`,
the density hypothesis of Theorem 9.21(f) in the atlas form): for every `t₀` with `t₀ ≤ tm` for
each greatest element `tm` of `I'`, `v` is a chart density of `μ` restricted to `I' ∩ (-∞, t₀)`.
The admissibility condition keeps the terminal slice out, and it is vacuous when `I'` has no
greatest element. Infrastructure (P). -/
theorem isChartDensityBefore_nonterminalDensity (hI : I'.OrdConnected) (μ : F.ConjugateHeatFlow)
    {t₀ : ℝ} (ht₀ : ∀ tm, IsGreatest I' tm → t₀ ≤ tm) :
    IsChartDensityBefore F t₀ (μ.restrict F inter_subset_left) (nonterminalDensity hI μ) :=
  fun φ s hs hs₀ =>
    have hsm : ¬ IsGreatest I' s := fun h => absurd (ht₀ s h) (not_le.2 hs₀)
    ⟨continuous_nonterminalDensity hI μ φ hs hsm,
      comap_eq_withDensity_nonterminalDensity hI μ φ hs hsm⟩

/-- **Without a terminal slice the supplier is a chart density at all times**: if `I'` has no
greatest element, then `IsChartDensity F μ v` (the hypothesis of
`ConvergenceChart.density_tendsto_interior`). Infrastructure (P). -/
theorem isChartDensity_nonterminalDensity (hI : I'.OrdConnected) (μ : F.ConjugateHeatFlow)
    (hm : ∀ tm, ¬ IsGreatest I' tm) : IsChartDensity F μ (nonterminalDensity hI μ) :=
  fun φ s hs =>
    ⟨continuous_nonterminalDensity hI μ φ hs (hm s),
      comap_eq_withDensity_nonterminalDensity hI μ φ hs (hm s)⟩

/-- **Agreement with every nonnegative chart density before an admissible time** (review R-A0E,
A2): a nonnegative `w` with `IsChartDensityBefore F t₀` for `μ` restricted to `I' ∩ (-∞, t₀)`, at
an admissible `t₀`, equals the supplier at every relatively interior chart time before `t₀`.
Continuous densities of the same measure agree on a chart slice
(`RegularChart.density_eq_of_slice_eq_of_sigmaCompact`). Without `0 ≤ w`, only
`ENNReal.ofReal ∘ w` is determined. Infrastructure (P). -/
theorem eq_nonterminalDensity_of_isChartDensityBefore (hI : I'.OrdConnected)
    (μ : F.ConjugateHeatFlow) {t₀ : ℝ} (ht₀ : ∀ tm, IsGreatest I' tm → t₀ ≤ tm)
    (w : F.SpaceTime → ℝ) (hw0 : ∀ z, 0 ≤ w z)
    (hw : IsChartDensityBefore F t₀ (μ.restrict F inter_subset_left) w)
    (φ : F.RegularChart) {s : ℝ} (hs : s ∈ φ.openTimes) (hs₀ : s < t₀) (p : φ.Carrier) :
    w (φ.toSpaceTime (p, ⟨s, hs.1⟩)) =
      nonterminalDensity hI μ (φ.toSpaceTime (p, ⟨s, hs.1⟩)) := by
  have hv := isChartDensityBefore_nonterminalDensity hI μ ht₀ φ s hs hs₀
  have hw' := hw φ s hs hs₀
  exact Bamler.MetricFlow.RegularChart.density_eq_of_slice_eq_of_sigmaCompact φ φ hs.1 hs.1
    _ hw'.1 hv.1 (fun _ => hw0 _) (fun _ => nonterminalDensity_nonneg hI μ _) hw'.2 hv.2
    (p := p) (q := p) rfl

end Supplier

/-! ## The density line before the terminal slice -/

/-- **`C^∞_loc` convergence on `U × M` from convergence below every time of `U`**: for an open
set `U` of times, if `f_k → f_∞` in `C^∞_loc` on `{(t, y) | t ∈ U, t < t₀}` for every `t₀ ∈ U`,
then on `{(t, y) | t ∈ U}`. These sets are open and directed (`U` is closed under `max`), and they
cover, since `U` is open (`CInfLocConvergesOn.iUnion_of_directed`); for empty `U` the claim is
empty. Infrastructure (P). -/
theorem CInfLocConvergesOn.of_forall_lt {n : ℕ} {M : Type w} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {U : Set ℝ} (hU : IsOpen U) {f : ℕ → ℝ × M → ℝ}
    {fInf : ℝ × M → ℝ} (h : ∀ t₀ ∈ U, CInfLocConvergesOn (n := n) {z | z.1 ∈ U ∧ z.1 < t₀} f fInf) :
    CInfLocConvergesOn (n := n) {z | z.1 ∈ U} f fInf := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
  · exact ⟨fun _ _ z hz => (notMem_empty z.1 hz).elim,
      fun _ _ K _ hKU _ _ _ => ⟨0, fun _ _ _ _ z hz => (notMem_empty _ (hKU hz).2).elim⟩⟩
  have : Nonempty U := ⟨⟨t, ht⟩⟩
  refine (CInfLocConvergesOn.iUnion_of_directed (ι := U)
    (S := fun t₀ : U => {z : ℝ × M | z.1 ∈ U ∧ z.1 < t₀})
    (fun _ => (hU.preimage continuous_fst).inter (isOpen_lt continuous_fst continuous_const))
    (fun a b => ?_) fun t₀ => h t₀ t₀.2).mono ?_
  · rcases le_total (a : ℝ) b with hab | hba
    · exact ⟨b, fun _ hz => ⟨hz.1, hz.2.trans_le hab⟩, fun _ hz => hz⟩
    · exact ⟨a, fun _ hz => hz, fun _ hz => ⟨hz.1, hz.2.trans_le hba⟩⟩
  · intro z hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU z.1 hz
    have hdist : dist (z.1 + ε / 2) z.1 < ε := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    have hlt : z.1 < z.1 + ε / 2 := lt_add_of_pos_right _ (half_pos hε)
    exact mem_iUnion.2 ⟨⟨z.1 + ε / 2, hball hdist⟩, hz, hlt⟩

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **The density line of Theorem 9.21(a), chartwise, from densities before interior times**
(R-L9B A1's variant of `density_tendsto_interior`): for an atlas member `K` and functions `v o`
that are chart densities of the distinguished conjugate heat flows restricted to `t < t₀`
(`IsChartDensityBefore`) for every interior limit-chart time `t₀`, `v^n ∘ ψ_n → v^∞` in `C^∞_loc`
at the interior limit-chart times. For each `t₀` this is (f) along `κ = id` with the constant
terminal times `t₀` (Lemma 6.9 on compacts and the truncation); the union over the interior
limit-chart times `t₀` is the interior (`CInfLocConvergesOn.of_forall_lt`). Label **C given** its
hypotheses (the chartwise density line of (a) below `t_max`, V-9 Claim 1 note). The hypothesis
never reaches the terminal slice of the limit flow (interior limit-chart times lie below
`max I^∞`); it reaches a stage's terminal slice only when that stage ends before an interior
limit-chart time (see `exists_density_tendsto` for the corollary without any density
hypothesis). `density_tendsto_interior` follows with `IsChartDensity.isChartDensityBefore`. -/
theorem ConvergenceChart.density_tendsto_before {H : ℝ≥0} (hS : Setting P C J H)
    (K : ConvergenceChart P C J) (v : ∀ o, (P o).flow.SpaceTime → ℝ)
    (hv : ∀ o, ∀ t₀ ∈ interior K.lim.times, IsChartDensityBefore (P o).flow t₀
      ((P o).conjugate.restrict (P o).flow inter_subset_left) (v o)) :
    CInfLocConvergesOn (n := K.lim.dim) {z | z.1 ∈ interior K.lim.times}
      (fun n => pullFun (K.chart n) (K.toCarrier n) (v (some n))) (pullFun K.lim id (v none)) := by
  have h69 := hS.converges.conjugateFlowConvergesWithinOnCompacts
  exact CInfLocConvergesOn.of_forall_lt isOpen_interior fun t₀ ht₀ =>
    K.conjugateTendsto_self (fun _ => t₀) tendsto_const_nhds
      (fun o => (P o).conjugate.restrict (P o).flow inter_subset_left) v ∅
      (conjugateFlowConvergesWithinOnCompacts_truncate h69 t₀) fun o => hv o t₀ ht₀

/-- **Limit-chart times are eventually stage times** (F0's `eventually_embedding`): every time of
the limit chart of an atlas member is a time of the stage flows `X^n` for all large `n`. Neither
F0 nor `Setting` gives this for every `n`. Infrastructure (P). -/
theorem ConvergenceChart.eventually_mem_times (K : ConvergenceChart P C J) {t : ℝ}
    (ht : t ∈ K.lim.times) : ∀ᶠ n in atTop, t ∈ (P (some n)).times := by
  filter_upwards [K.eventually_embedding] with n hn
  exact (K.chart n).times_subset (hn.1 ht)

/-- **The density line of Theorem 9.21(a), chartwise, for the supplier's densities**: for an atlas
member `K`, the densities `v^o = nonterminalDensity` of the distinguished conjugate heat flows
satisfy `v^n ∘ ψ_n → v^∞` in `C^∞_loc` at the interior limit-chart times. No density hypothesis.
For an interior limit-chart time `t₀`, all stages from some `N` on contain `t₀`
(`eventually_mem_times`), so along the shift `k ↦ k + N` every flow admits `t₀` and the supplier
gives the chart densities before `t₀` (`isChartDensityBefore_nonterminalDensity`); (f) along the
shift (`ConvergenceChart.conjugate_tendsto`, hereditary) with the constant terminal times `t₀`
gives the convergence below `t₀` for the tail, hence for the sequence
(`CInfLocConvergesOn.of_tail`); the union over `t₀` is the interior. Label **C given** an atlas
member and `Setting` (V-9 Claim 1 note, statement-level). -/
theorem ConvergenceChart.nonterminalDensity_tendsto {H : ℝ≥0} (hS : Setting P C J H)
    (K : ConvergenceChart P C J) :
    CInfLocConvergesOn (n := K.lim.dim) {z | z.1 ∈ interior K.lim.times}
      (fun n => pullFun (K.chart n) (K.toCarrier n)
        (nonterminalDensity (hS.ordConnected_times (some n)) (P (some n)).conjugate))
      (pullFun K.lim id (nonterminalDensity (hS.ordConnected_times none) (P none).conjugate)) := by
  have h69 := hS.converges.conjugateFlowConvergesWithinOnCompacts
  refine CInfLocConvergesOn.of_forall_lt isOpen_interior fun t₀ ht₀ => ?_
  have ht₀K : t₀ ∈ K.lim.times := interior_subset ht₀
  obtain ⟨N, hN⟩ := eventually_atTop.1 (K.eventually_mem_times ht₀K)
  have hκ : StrictMono (· + N : ℕ → ℕ) := fun _ _ hab => Nat.add_lt_add_right hab N
  have hmem : ∀ o : Option ℕ, t₀ ∈ (P (o.map (· + N))).times := by
    rintro (_ | k)
    · exact K.lim.times_subset ht₀K
    · exact hN (k + N) (Nat.le_add_left N k)
  refine CInfLocConvergesOn.of_tail N ?_
  exact K.conjugate_tendsto (· + N) hκ (fun _ => t₀) tendsto_const_nhds
    (fun o => (P (o.map (· + N))).conjugate.restrict (P (o.map (· + N))).flow inter_subset_left)
    (fun o => nonterminalDensity (hS.ordConnected_times (o.map (· + N)))
      (P (o.map (· + N))).conjugate) ∅
    (fun a b hab => (conjugateFlowConvergesWithinOnCompacts_truncate h69 t₀ a b hab).comp_strictMono
      hκ)
    fun o => isChartDensityBefore_nonterminalDensity _ _ fun _ htm => htm.2 (hmem o)

/-- **The density line of Theorem 9.21(a), chartwise, with no density hypothesis** (V-9's Claim 1
note): for an atlas member `K` there are functions `v o ≥ 0` that are chart densities of the
distinguished conjugate heat flows before every admissible time (`t₀ ≤ max (P o).times` when that
maximum exists; the supplier's property, `isChartDensityBefore_nonterminalDensity`) and satisfy
`v^n ∘ ψ_n → v^∞` in `C^∞_loc` at the interior limit-chart times. The functions are the supplier
`nonterminalDensity` (`nonterminalDensity_tendsto`). Label **C given** an atlas member and
`Setting`: the printed density line on `U_i` is ill-posed at `t_max`, where the distinguished
measure need not have a density (V-9, Claim 1 and example E); the conclusion's domain is the
interior of the limit-chart times, which lies below `t_max`. -/
theorem ConvergenceChart.exists_density_tendsto {H : ℝ≥0} (hS : Setting P C J H)
    (K : ConvergenceChart P C J) :
    ∃ v : ∀ o, (P o).flow.SpaceTime → ℝ, (∀ o x, 0 ≤ v o x) ∧
      (∀ o, ∀ t₀ : ℝ, (∀ tm, IsGreatest (P o).times tm → t₀ ≤ tm) →
        IsChartDensityBefore (P o).flow t₀
          ((P o).conjugate.restrict (P o).flow inter_subset_left) (v o)) ∧
      CInfLocConvergesOn (n := K.lim.dim) {z | z.1 ∈ interior K.lim.times}
        (fun n => pullFun (K.chart n) (K.toCarrier n) (v (some n))) (pullFun K.lim id (v none)) :=
  ⟨fun o => nonterminalDensity (hS.ordConnected_times o) (P o).conjugate,
    fun _ => nonterminalDensity_nonneg _ _, fun _ _ ht₀ =>
      isChartDensityBefore_nonterminalDensity _ _ ht₀, K.nonterminalDensity_tendsto hS⟩

end Bamler.MetricFlow.SmoothConvergence
