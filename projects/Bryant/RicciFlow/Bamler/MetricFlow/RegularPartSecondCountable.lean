/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.LeftAccumulationTime
import RicciFlow.Bamler.MetricFlow.ParabolicTopology
import RicciFlow.Bamler.MetricFlow.RegularPart
import RicciFlow.Bamler.MetricFlow.Separability
import RicciFlow.Topology.SecondCountableSubspace

/-!
# Second countability of the regular part of a metric flow

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.2,
Theorem 9.12(a) (`Thm_regular_part_XX`): `R` is a Ricci flow spacetime, in particular a second
countable manifold. This file proves that `R = F.regularPart` (`RegularPart`), with the subspace
topology of the natural topology, is second countable.

## The topology of `F.SpaceTime`

`F.SpaceTime` carries Bamler's natural topology (journal Definition 3.32, `naturalTopology`):
`U` is open iff every `x ∈ U` has `r > 0` with `P(x, r') ⊆ U` for every admissible parabolic ball,
`0 < r' ≤ r`. A point at a time that is not a left-accumulation time of `I` is isolated
(`isOpen_singleton_of_not_leftAccumulation`). So `F.SpaceTime` is not second countable in general:
over `I = [0, 1]` an uncountable slice `X_0` is an uncountable discrete open set. The result is
therefore stated for the subspace `R`.

## The paper's argument and the correction

The paper covers `R` by countably many chart images: it takes a countable dense subset of `𝒳`
from Proposition 3.34(i), which needs `H`-concentration
(`separableSpace_of_isHConcentrated_interval`), and uses Claim 9.12.1 (chart transitions are
independent of time) to see that the selected images cover `R`. Theorem 9.12 assumes no
`H`-concentration (SCOPING §5 item 6), and Claim 9.12.1 is part of the smooth lane. The proof
here uses neither; it uses only that slices are separable (journal Definition 3.1, the field
`MetricFlow.separable`) and the defining rule of the natural topology.

1. **Density near `R`** (`IsRegularPoint.exists_slice_mem_of_isOpen`). Let `Q ⊆ I` be countable
   and dense, and `D_t ⊆ X_t` countable and dense. The chart through a regular point `x` passes
   through times `q ∈ Q` just before `t(x)`; these are left-accumulation times, so the slice
   inclusion `X_q → 𝒳` is continuous (`continuous_sliceInclusion`), and every open set around
   `x` meets `⋃_{q ∈ Q} D_q`. This replaces Proposition 3.34(i) near `R`.
2. **A countable neighbourhood basis** (`IsRegularPoint.exists_mem_pastKernelBalls_subset`). The
   truncated past-kernel balls `{y : s < t(y) < b, d_{W₁}(ν_{z;s}, ν_{y;s}) < 1/(n+1)}`, with
   `s ∈ Q`, `z ∈ ⋃_{q ∈ Q} D_q`, `n ∈ ℕ`, `b ∈ ℚ` (`pastKernelBalls`), are open
   (`isOpen_pastKernelBall`) and form a neighbourhood basis at every regular point at a
   left-accumulation time. The proof uses parabolic balls with base time in `Q`, the triangle
   inequality for `W₁`, and step 1. This replaces the countable family of charts and Claim 9.12.1.
3. **Isolated times** (`IsRegularPoint.exists_eq_of_not_isLeftAccumulationTime`). A regular point
   at a time that is not a left-accumulation time is isolated, and its time is isolated in `I`.

## Main results

- `secondCountableTopology_regularPart_of_ordConnected_of_noMinOrder`: **journal
  Theorem 9.12(a), second countability, in the paper's setting** (a metric flow over a left-open
  interval). Proved as stated, without `H`-concentration and without time-independence of chart
  transitions; the correction is to the proof, not to the statement.
- `secondCountableTopology_regularPart_of_ordConnected`: the same over any interval with at least
  two times, for example a closed interval `[a, b]`.
- `secondCountableTopology_regularPart_inter_isLeftAccumulationTime`: for every metric flow over
  every set of times, the regular points at left-accumulation times form a second countable
  subspace.
- `secondCountableTopology_regularPart_iff`: `R` is second countable iff it has only countably
  many points at times that are not left-accumulation times.
- `secondCountableTopology_regularPart_of_forall_isLeftAccumulationTime`,
  `secondCountableTopology_regularPart_of_forall_exists_ne`: sufficient conditions on `I`.

## Generality

The repository's Definition 9.11 makes sense over any set of times (`RegularPart`). At an
isolated time `t₀` of `I`, every point of `X_{t₀}` is regular through a `0`-dimensional chart
over the single time `t₀`, and is isolated in `𝒳`. So `R` is not second countable as soon as some
isolated time has an uncountable slice: `RegularPartSecondCountableExamples` builds such a flow
over `I = {0}` with `X_0 = ℝ` and checks that `R` is not second countable. The paper's `I` is
left-open, so this does not affect the paper.

## Left open

The smooth structure of `R`, and the identification of `R` as a Ricci flow spacetime, remain in
the smooth lane (`RegularPart`, `Bamler/Spacetime/RegularPartSpacetime`).
-/

open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure TopologicalSpace Topology
open scoped ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ}

/-- Membership in a parabolic neighbourhood, with the base time given as an element `s` of `I`
equal to `t(x) - T⁻`. -/
private theorem mem_parabolicNeighborhood_of_eq (F : MetricFlow.{u} I) {x y : F.SpaceTime}
    {A Tm Tp : ℝ≥0} (hb : (x.time : ℝ) - Tm ∈ I) (s : I) (hs : (s : ℝ) = x.time - Tm)
    (hsx : s ≤ x.time) (hsy : s ≤ y.time) (hup : (y.time : ℝ) ≤ x.time + Tp)
    (hc : wassersteinOnePrimal (F.kernelProbability s x.time hsx x.point)
      (F.kernelProbability s y.time hsy y.point) < A) :
    y ∈ F.parabolicNeighborhood x A Tm Tp hb := by
  obtain ⟨s, hsI⟩ := s
  change s = _ at hs
  subst hs
  exact ⟨hsy, hup, hc⟩

variable {F : MetricFlow.{u} I}

/-- **Slice points over dense times are dense near regular points.** Let `x` be regular at a
left-accumulation time, `Q` dense in `I` and `D t` dense in `X_t` for every `t`. Every open set
around `x` contains a point `(q, y)` with `q ∈ Q` and `y ∈ D q`. The chart through `x` passes
through times `q ∈ Q` just before `t(x)`; such `q` are left-accumulation times, so the slice
inclusion `X_q → 𝒳` is continuous and the open set meets the dense set `D q`. -/
theorem IsRegularPoint.exists_slice_mem_of_isOpen {x : F.SpaceTime} (hx : F.IsRegularPoint x)
    (ht : IsLeftAccumulationTime I x.time) {Q : Set I} (hQ : Dense Q)
    {D : ∀ t : I, Set (F.Slice t)} (hD : ∀ t, Dense (D t)) {N : Set F.SpaceTime}
    (hN : IsOpen N) (hxN : x ∈ N) : ∃ q ∈ Q, ∃ y ∈ D q, (⟨q, y⟩ : F.SpaceTime) ∈ N := by
  obtain ⟨φ, hφ, ⟨p, t₀⟩, rfl⟩ := hx
  have hpre : φ.toSpaceTime ⁻¹' N ∈ 𝓝 (p, t₀) :=
    (hN.preimage φ.isOpenEmbedding_toSpaceTime.continuous).mem_nhds hxN
  obtain ⟨U, hU, T, hT, hUT⟩ := mem_nhds_prod_iff.mp hpre
  obtain ⟨ε, hε, hεT⟩ := Metric.mem_nhds_iff.mp hT
  obtain ⟨ε', hε', hε'φ⟩ := Metric.mem_nhdsWithin_iff.mp hφ
  obtain ⟨s₀, hs₀I, hs₀l, hs₀u⟩ := ht ε' hε'
  have ht₀ : ((φ.toSpaceTime (p, t₀)).time : ℝ) = t₀ := rfl
  rw [ht₀] at hs₀l hs₀u
  have hs₀φ : s₀ ∈ φ.times := hε'φ ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith, hs₀I⟩
  obtain ⟨q, hqQ, hql, hqu⟩ :=
    exists_mem_dense_strictPast hQ _ ht (min ε ((t₀ : ℝ) - s₀)) (lt_min hε (by linarith))
  have hqu' : (q : ℝ) < t₀ := hqu
  rw [ht₀] at hql
  have hqε := min_le_left ε ((t₀ : ℝ) - s₀)
  have hqs := min_le_right ε ((t₀ : ℝ) - s₀)
  have hs₀q : s₀ < q := by linarith
  have hqφ : (q : ℝ) ∈ φ.times := φ.ordConnected_times.out hs₀φ t₀.2 ⟨hs₀q.le, hqu'.le⟩
  have hqT : (⟨q, hqφ⟩ : φ.times) ∈ T := hεT (by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor <;> simp only <;> linarith)
  have hmem : φ.toSpaceTime (p, ⟨q, hqφ⟩) ∈ N := hUT ⟨mem_of_mem_nhds hU, hqT⟩
  have hqacc : IsLeftAccumulationTime I q :=
    isLeftAccumulationTime_of_Ioo_subset hs₀q fun τ hτ =>
      φ.times_subset (φ.ordConnected_times.out hs₀φ hqφ ⟨hτ.1.le, hτ.2.le⟩)
  have hO : IsOpen ((fun y : F.Slice q => (⟨q, y⟩ : F.SpaceTime)) ⁻¹' N) :=
    hN.preimage (F.continuous_sliceInclusion q hqacc)
  obtain ⟨y, hyD, hyN⟩ := (hD q).exists_mem_open hO ⟨φ.slice ⟨q, hqφ⟩ p, hmem⟩
  exact ⟨q, hqQ, y, hyD, hyN⟩

section Family

variable (F) in
/-- **The countable family of truncated past-kernel balls.** Its members are
`{y : s < t(y) < b, d_{W₁}(ν_{z;s}, ν_{y;s}) < 1/(n+1)}` (`pastKernelBall` cut at time `b`) for
base times `s ∈ Q`, centres `z = (q, y)` with `q ∈ Q`, `s ≤ q`, `y ∈ D q`, `n ∈ ℕ` and rational
time bounds `b`. -/
def pastKernelBalls (Q : Set I) (D : ∀ t : I, Set (F.Slice t)) : Set (Set F.SpaceTime) :=
  ⋃ s ∈ Q, ⋃ q ∈ Q, ⋃ h : s ≤ q, ⋃ y ∈ D q, ⋃ n : ℕ, ⋃ b : ℚ,
    {F.pastKernelBall s (F.kernelProbability s q h y) (1 / ((n : ℝ) + 1)).toNNReal ∩
      {x | (x.time : ℝ) < b}}

/-- The family of truncated past-kernel balls over countable data is countable. -/
theorem countable_pastKernelBalls {Q : Set I} {D : ∀ t : I, Set (F.Slice t)} (hQ : Q.Countable)
    (hD : ∀ t, (D t).Countable) : (F.pastKernelBalls Q D).Countable :=
  hQ.biUnion fun _ _ => hQ.biUnion fun q _ => countable_iUnion fun _ => (hD q).biUnion fun _ _ =>
    countable_iUnion fun _ => countable_iUnion fun _ => countable_singleton _

/-- Every truncated past-kernel ball is open in the natural topology
(`isOpen_pastKernelBall`, `continuous_time`). -/
theorem isOpen_of_mem_pastKernelBalls {Q : Set I} {D : ∀ t : I, Set (F.Slice t)}
    {W : Set F.SpaceTime} (hW : W ∈ F.pastKernelBalls Q D) : IsOpen W := by
  simp only [pastKernelBalls, mem_iUnion, mem_singleton_iff] at hW
  obtain ⟨s, -, q, -, h, y, -, n, b, rfl⟩ := hW
  exact (F.isOpen_pastKernelBall _ _ _).inter (isOpen_lt F.continuous_time continuous_const)

/-- **Truncated past-kernel balls over dense data form a neighbourhood basis at every regular
point at a left-accumulation time.** Let `x` be such a point, `Q` dense in `I`, `D t` dense in
`X_t`, and `V` an open set around `x`. Some member `W` of `pastKernelBalls Q D` has
`x ∈ W ⊆ V`.

Proof: `V` contains the parabolic balls `P(x, r')` for all small admissible `r'` (the defining
rule of the natural topology); take `r'` with base time `t(x) - r'² = s ∈ Q`. `P(x, r')` contains
every `y'` with `s ≤ t(y') ≤ 2t(x) - s` and `d_{W₁}(ν_{x;s}, ν_{y';s}) < r'`. The truncated
past-kernel ball of `x` at base `s` and radius `A = 1/(n+1)` is an open neighbourhood of `x`, so
it contains a dense slice point `z` (`IsRegularPoint.exists_slice_mem_of_isOpen`, which uses the
regular chart). The truncated past-kernel ball of `z` with the same data contains `x` and, by
the triangle inequality, lies in `P(x, r')` once `2A < r'`. -/
theorem IsRegularPoint.exists_mem_pastKernelBalls_subset {x : F.SpaceTime}
    (hx : F.IsRegularPoint x) (ht : IsLeftAccumulationTime I x.time) {Q : Set I} (hQ : Dense Q)
    {D : ∀ t : I, Set (F.Slice t)} (hD : ∀ t, Dense (D t)) {V : Set F.SpaceTime}
    (hV : IsOpen V) (hxV : x ∈ V) : ∃ W ∈ F.pastKernelBalls Q D, x ∈ W ∧ W ⊆ V := by
  obtain ⟨r, hr, hVr⟩ := (F.isOpen_natural_iff V).mp hV x hxV
  obtain ⟨s, hsQ, hsl, hsu⟩ := exists_mem_dense_strictPast hQ x.time ht ((r : ℝ) ^ 2)
    (by positivity)
  have hsuR : (s : ℝ) < x.time := hsu
  have hτ : (0 : ℝ) < (x.time : ℝ) - s := by linarith
  set r' : ℝ≥0 := NNReal.sqrt ((x.time : ℝ) - s).toNNReal with hr'def
  have hr'sq : ((r' ^ 2 : ℝ≥0) : ℝ) = (x.time : ℝ) - s := by
    rw [hr'def, NNReal.sq_sqrt, Real.coe_toNNReal _ hτ.le]
  have hr'pos : 0 < r' := NNReal.sqrt_pos.2 (Real.toNNReal_pos.2 hτ)
  have hr'posR : (0 : ℝ) < r' := by exact_mod_cast hr'pos
  have hr'le : r' ≤ r := by
    have h1 : (r' : ℝ) ^ 2 < (r : ℝ) ^ 2 := by
      rw [← NNReal.coe_pow, hr'sq]
      linarith
    have : (r' : ℝ) ≤ r := by nlinarith [r'.coe_nonneg, r.coe_nonneg]
    exact_mod_cast this
  have hb : (x.time : ℝ) - (r' ^ 2 : ℝ≥0) ∈ I := by
    rw [hr'sq, sub_sub_cancel]
    exact s.2
  have hP := hVr r' hr'pos hr'le hb
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hr'posR)
  set A : ℝ≥0 := (1 / ((n : ℝ) + 1)).toNNReal
  have hAR : (A : ℝ) = 1 / ((n : ℝ) + 1) := Real.coe_toNNReal _ (by positivity)
  have hApos : (0 : ℝ≥0∞) < A := ENNReal.coe_pos.mpr (Real.toNNReal_pos.2 (by positivity))
  have hAA : ((A + A : ℝ≥0) : ℝ≥0∞) < r' := by
    refine ENNReal.coe_lt_coe.mpr ?_
    rw [← NNReal.coe_lt_coe, NNReal.coe_add, hAR]
    linarith
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn
    (show (x.time : ℝ) < x.time + ((x.time : ℝ) - s) by linarith)
  have hxN : x ∈ F.pastKernelBall s (F.kernelProbability s x.time hsu.le x.point) A ∩
      {y | (y.time : ℝ) < b} :=
    ⟨⟨hsu, by rw [wassersteinOnePrimal_self]; exact hApos⟩, hb1⟩
  obtain ⟨q, hqQ, y, hyD, ⟨hzs, hzw⟩, -⟩ := hx.exists_slice_mem_of_isOpen ht hQ hD
    ((F.isOpen_pastKernelBall _ _ _).inter (isOpen_lt F.continuous_time continuous_const)) hxN
  refine ⟨F.pastKernelBall s (F.kernelProbability s q hzs.le y) A ∩ {y | (y.time : ℝ) < b},
    ?_, ⟨⟨hsu, ?_⟩, hb1⟩, ?_⟩
  · simp only [pastKernelBalls, mem_iUnion, mem_singleton_iff]
    exact ⟨s, hsQ, q, hqQ, hzs.le, y, hyD, n, b, rfl⟩
  · rw [wassersteinOnePrimal_comm]
    exact hzw
  · rintro y' ⟨⟨hy's, hy'w⟩, hy'b⟩
    have hy'b' : (y'.time : ℝ) < b := hy'b
    refine hP (mem_parabolicNeighborhood_of_eq F hb s (by rw [hr'sq]; ring) hsu.le hy's.le
      (by rw [hr'sq]; linarith) ?_)
    calc wassersteinOnePrimal (F.kernelProbability s x.time hsu.le x.point)
          (F.kernelProbability s y'.time hy's.le y'.point)
        ≤ wassersteinOnePrimal (F.kernelProbability s x.time hsu.le x.point)
            (F.kernelProbability s q hzs.le y) +
          wassersteinOnePrimal (F.kernelProbability s q hzs.le y)
            (F.kernelProbability s y'.time hy's.le y'.point) :=
          wassersteinOnePrimal_triangle _ _ _
      _ < (A : ℝ≥0∞) + A := ENNReal.add_lt_add hzw hy'w
      _ = ((A + A : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_add _ _).symm
      _ < r' := hAA

end Family

section SecondCountable

/-- Countable dense data: a countable dense set of times and countable dense slices. -/
private theorem exists_countable_dense_data (F : MetricFlow.{u} I) :
    ∃ (Q : Set I) (D : ∀ t : I, Set (F.Slice t)), Q.Countable ∧ Dense Q ∧
      (∀ t, (D t).Countable) ∧ ∀ t, Dense (D t) := by
  obtain ⟨Q, hQc, hQd⟩ := exists_countable_dense I
  choose D hDc hDd using fun t : I => exists_countable_dense (F.Slice t)
  exact ⟨Q, D, hQc, hQd, hDc, hDd⟩

/-- **The regular part at left-accumulation times is second countable**, for every metric flow
over every set of times, with no `H`-concentration and no assumption on chart transitions. -/
theorem secondCountableTopology_regularPart_inter_isLeftAccumulationTime
    (F : MetricFlow.{u} I) :
    SecondCountableTopology ↥(F.regularPart ∩ {x | IsLeftAccumulationTime I x.time}) := by
  obtain ⟨Q, D, hQc, hQd, hDc, hDd⟩ := exists_countable_dense_data F
  exact secondCountableTopology_subtype_of_forall_isOpen (F.countable_pastKernelBalls hQc hDc)
    (fun _ => isOpen_of_mem_pastKernelBalls) fun x hx _ hV hxV =>
      IsRegularPoint.exists_mem_pastKernelBalls_subset hx.1 hx.2 hQd hDd hV hxV

/-- **A regular point at a time that is not a left-accumulation time sits at an isolated time
of `I`.** Such a point is isolated in the natural topology, so its chart point is isolated in
`M' × I'`; hence `{t(x)}` is open in the chart interval `I'`, which is a neighbourhood of `t(x)`
in `I`. -/
theorem IsRegularPoint.exists_eq_of_not_isLeftAccumulationTime {x : F.SpaceTime}
    (hx : F.IsRegularPoint x) (ht : ¬ IsLeftAccumulationTime I x.time) :
    ∃ ε > 0, ∀ τ ∈ I, |τ - x.time| < ε → τ = x.time := by
  obtain ⟨φ, hφ, ⟨p, t₀⟩, rfl⟩ := hx
  have hopen : IsOpen (φ.toSpaceTime ⁻¹' {φ.toSpaceTime (p, t₀)}) :=
    (F.isOpen_singleton_of_not_leftAccumulation _ ht).preimage
      φ.isOpenEmbedding_toSpaceTime.continuous
  rw [← image_singleton, φ.injective_toSpaceTime.preimage_image] at hopen
  have hT : IsOpen ({t₀} : Set φ.times) := by
    simpa only [image_singleton] using isOpenMap_snd _ hopen
  obtain ⟨ε'', hε'', hball⟩ := Metric.isOpen_iff.mp hT t₀ rfl
  obtain ⟨ε', hε', hε'φ⟩ := Metric.mem_nhdsWithin_iff.mp hφ
  refine ⟨min ε' ε'', lt_min hε' hε'', fun τ hτI hτ => ?_⟩
  have hτ' : |τ - t₀| < min ε' ε'' := hτ
  have hτφ : τ ∈ φ.times := hε'φ ⟨by
    rw [Metric.mem_ball, Real.dist_eq]
    exact hτ'.trans_le (min_le_left _ _), hτI⟩
  have hmem : (⟨τ, hτφ⟩ : φ.times) ∈ ({t₀} : Set φ.times) := hball (by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    exact hτ'.trans_le (min_le_right _ _))
  exact congrArg Subtype.val (mem_singleton_iff.mp hmem)

/-- **Second countability of the regular part, sufficiency.** If only countably many regular
points sit at times that are not left-accumulation times, the regular part is second countable.
No `H`-concentration and no assumption on chart transitions is used. -/
theorem secondCountableTopology_regularPart_of_countable
    (h : {x : F.SpaceTime | x ∈ F.regularPart ∧ ¬ IsLeftAccumulationTime I x.time}.Countable) :
    SecondCountableTopology F.regularPart := by
  obtain ⟨Q, D, hQc, hQd, hDc, hDd⟩ := exists_countable_dense_data F
  refine secondCountableTopology_subtype_of_forall_isOpen (𝒲 := F.pastKernelBalls Q D ∪
      (fun x => ({x} : Set F.SpaceTime)) ''
        {x | x ∈ F.regularPart ∧ ¬ IsLeftAccumulationTime I x.time})
    ((F.countable_pastKernelBalls hQc hDc).union (h.image _)) ?_ ?_
  · rintro W (hW | ⟨x, hx, rfl⟩)
    · exact isOpen_of_mem_pastKernelBalls hW
    · exact F.isOpen_singleton_of_not_leftAccumulation x hx.2
  · intro x hx V hV hxV
    by_cases ht : IsLeftAccumulationTime I x.time
    · obtain ⟨W, hW, hxW, hWV⟩ :=
        IsRegularPoint.exists_mem_pastKernelBalls_subset hx ht hQd hDd hV hxV
      exact ⟨W, Or.inl hW, hxW, hWV⟩
    · exact ⟨{x}, Or.inr ⟨x, ⟨hx, ht⟩, rfl⟩, rfl, singleton_subset_iff.mpr hxV⟩

/-- **Second countability of the regular part, necessity.** Regular points at times that are not
left-accumulation times are isolated, and a second countable space has only countably many
isolated points. -/
theorem countable_of_secondCountableTopology_regularPart
    [SecondCountableTopology F.regularPart] :
    {x : F.SpaceTime | x ∈ F.regularPart ∧ ¬ IsLeftAccumulationTime I x.time}.Countable := by
  refine ((countable_setOf_isOpen_singleton (X := F.regularPart)).image Subtype.val).mono ?_
  rintro x ⟨hx, ht⟩
  refine ⟨⟨x, hx⟩, ?_, rfl⟩
  have hpre : ({⟨x, hx⟩} : Set F.regularPart) = Subtype.val ⁻¹' {x} := by
    ext y
    simp [Subtype.ext_iff]
  change IsOpen ({⟨x, hx⟩} : Set F.regularPart)
  rw [hpre]
  exact (F.isOpen_singleton_of_not_leftAccumulation x ht).preimage continuous_subtype_val

/-- **Exact criterion for second countability of the regular part**: the regular points at
times that are not left-accumulation times must be countable. -/
theorem secondCountableTopology_regularPart_iff :
    SecondCountableTopology F.regularPart ↔
      {x : F.SpaceTime | x ∈ F.regularPart ∧ ¬ IsLeftAccumulationTime I x.time}.Countable :=
  ⟨fun _ => countable_of_secondCountableTopology_regularPart,
    secondCountableTopology_regularPart_of_countable⟩

/-- **The regular part is second countable when every time is a left-accumulation time.** -/
theorem secondCountableTopology_regularPart_of_forall_isLeftAccumulationTime
    (hI : ∀ t : I, IsLeftAccumulationTime I t) : SecondCountableTopology F.regularPart :=
  secondCountableTopology_regularPart_of_countable <|
    countable_empty.mono fun x hx => (hx.2 (hI x.time)).elim

/-- **The regular part is second countable when `I` has no isolated times.** Regular points at
times that are not left-accumulation times only occur at isolated times of `I`
(`IsRegularPoint.exists_eq_of_not_isLeftAccumulationTime`). -/
theorem secondCountableTopology_regularPart_of_forall_exists_ne
    (hI : ∀ t ∈ I, ∀ ε > 0, ∃ τ ∈ I, τ ≠ t ∧ |τ - t| < ε) :
    SecondCountableTopology F.regularPart :=
  secondCountableTopology_regularPart_of_countable <| countable_empty.mono fun x ⟨hx, ht⟩ => by
    obtain ⟨ε, hε, hiso⟩ := IsRegularPoint.exists_eq_of_not_isLeftAccumulationTime hx ht
    obtain ⟨τ, hτI, hτne, hτε⟩ := hI x.time x.time.2 ε hε
    exact (hτne (hiso τ hτI hτε)).elim

/-- **The regular part of a metric flow over an interval with at least two times is second
countable.** No `H`-concentration and no assumption on chart transitions is used.

This covers intervals with a least element, for example a closed interval `[a, b]`, but there the
statement says nothing at the left end: the regular part has no points at the time `min I`.
Indeed `min I` is not a left-accumulation time of `I`, so a regular point there would sit at an
isolated time of `I` (`IsRegularPoint.exists_eq_of_not_isLeftAccumulationTime`), while `min I`
is not isolated in an interval with at least two times. -/
theorem secondCountableTopology_regularPart_of_ordConnected (hI : I.OrdConnected)
    (hI2 : I.Nontrivial) : SecondCountableTopology F.regularPart := by
  refine secondCountableTopology_regularPart_of_forall_exists_ne fun t ht ε hε => ?_
  obtain ⟨u, hu, hut⟩ := hI2.exists_ne t
  rcases lt_or_gt_of_ne hut with hlt | hlt
  · refine ⟨max u (t - ε / 2), hI.out hu ht ⟨le_max_left _ _, max_le hlt.le (by linarith)⟩,
      (max_lt hlt (by linarith)).ne, ?_⟩
    rw [abs_lt]
    constructor <;> linarith [le_max_right u (t - ε / 2), max_lt hlt (by linarith : t - ε / 2 < t)]
  · refine ⟨min u (t + ε / 2), hI.out ht hu ⟨le_min hlt.le (by linarith), min_le_left _ _⟩,
      (lt_min hlt (by linarith)).ne', ?_⟩
    rw [abs_lt]
    constructor <;> linarith [min_le_right u (t + ε / 2), lt_min hlt (by linarith : t < t + ε / 2)]

/-- **Journal Theorem 9.12(a), second countability, in the paper's setting**: the regular part
of a metric flow over a left-open interval is second countable. No `H`-concentration and no
assumption on chart transitions is used.

The instance `[NoMinOrder I]` is found for `Iio`, `Iic` (the paper's `(-∞, 0]`), `Ioo` and `Ioc`,
but not for `I = univ`; there, use `secondCountableTopology_regularPart_of_ordConnected`. -/
theorem secondCountableTopology_regularPart_of_ordConnected_of_noMinOrder (hI : I.OrdConnected)
    [NoMinOrder I] : SecondCountableTopology F.regularPart :=
  secondCountableTopology_regularPart_of_forall_isLeftAccumulationTime
    fun t => isLeftAccumulationTime_of_ordConnected hI t (exists_lt t)

end SecondCountable

end Bamler.MetricFlow

end
