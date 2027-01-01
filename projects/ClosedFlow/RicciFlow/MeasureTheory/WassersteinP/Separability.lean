/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.Measure.FiniteApproximation
import RicciFlow.MeasureTheory.Measure.FiniteSupportPushforward
import RicciFlow.MeasureTheory.WassersteinOne.FiniteRounding
import RicciFlow.MeasureTheory.WassersteinP.Map
import RicciFlow.MeasureTheory.WassersteinP.Space

/-!
# Rational finitely supported probabilities are dense for `W_p`

Journal Lemma 2.4 for every real exponent `1 ≤ p`. On a complete separable
metric space, for every dense subset `S`, every probability measure of finite
`p`-th moment is the limit in primal `p`-transport of probability measures of
finite support in `S` with rational masses. Consequently the probability
measures of finite `p`-th moment form a separable set for the `p`-transport
distance.

The proof does not use compactly supported truncations. A probability measure
of finite `p`-th moment is first approximated by a simple-function pushforward,
using absolute continuity of the `p`-th moment integral off a set of small
measure. The finitely many atoms are then moved into `S`, at uniformly small
cost. Finally their masses are rounded to a common denominator on the finite
range; there the `p`-th power cost is at most a diameter factor times the
first-moment cost, which the existing rounding estimate controls. The errors
are combined by the `p`-transport triangle inequality, which glues couplings on
the standard Borel space underlying a complete separable metric space.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology

namespace MeasureTheory.ProbabilityMeasure

/-- For a positive exponent, `t ↦ (ofReal t) ^ p` takes arbitrarily small
positive values at positive arguments. -/
private theorem exists_pos_ofReal_rpow_lt {p : ℝ} (hp : 0 < p) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ ENNReal.ofReal t ^ p < η := by
  have hlim : Tendsto (fun t : ℝ => ENNReal.ofReal t ^ p) (𝓝 0) (𝓝 0) := by
    have h := ((ENNReal.continuous_rpow_const (y := p)).tendsto (ENNReal.ofReal 0)).comp
      (ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 (0 : ℝ))))
    simpa only [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp, Function.comp_def,
      id] using h
  obtain ⟨t, ht, ht0⟩ :=
    (((hlim.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hη)).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨t, ht0, ht⟩

/-- A probability measure with finite `p`-th moment about one point has
simple-function pushforwards with arbitrarily small average `p`-th power
displacement, for every positive exponent. -/
theorem exists_simpleFunc_lintegral_edist_rpow_lt
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {p : ℝ} (hp : 0 < p) (μ : ProbabilityMeasure X) {x₀ : X}
    (hμ : ∫⁻ x, edist x₀ x ^ p ∂(μ : Measure X) ≠ ∞) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ f : SimpleFunc X X, ∫⁻ x, edist x (f x) ^ p ∂(μ : Measure X) < η := by
  obtain ⟨δ, hδ, hsmall⟩ :=
    exists_pos_setLIntegral_lt_of_measure_lt hμ (ENNReal.half_pos hη.ne').ne'
  obtain ⟨t, ht0, htη⟩ := exists_pos_ofReal_rpow_lt hp (ENNReal.half_pos hη.ne')
  obtain ⟨f, U, hU, -, hUc, hnear, hfar, -⟩ := exists_simpleFunc_approximation μ x₀ t ht0 δ hδ
  refine ⟨f, ?_⟩
  have hUm : MeasurableSet U := hU.measurableSet
  calc
    _ = (∫⁻ x in U, edist x (f x) ^ p ∂(μ : Measure X)) +
        ∫⁻ x in Uᶜ, edist x (f x) ^ p ∂(μ : Measure X) := (lintegral_add_compl _ hUm).symm
    _ ≤ ENNReal.ofReal t ^ p + ∫⁻ x in Uᶜ, edist x₀ x ^ p ∂(μ : Measure X) := by
      gcongr ?_ + ?_
      · calc
          _ ≤ ∫⁻ _ in U, ENNReal.ofReal t ^ p ∂(μ : Measure X) :=
            setLIntegral_mono measurable_const fun x hx => by
              rw [edist_dist]
              exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hnear x hx)) hp.le
          _ = ENNReal.ofReal t ^ p * (μ : Measure X) U := setLIntegral_const _ _
          _ ≤ ENNReal.ofReal t ^ p := mul_le_of_le_one_right' prob_le_one
      · exact (setLIntegral_congr_fun hUm.compl fun x hx => by
          rw [hfar x hx, edist_comm]).le
    _ < η / 2 + η / 2 := ENNReal.add_lt_add htη (hsmall _ hUc)
    _ = η := ENNReal.add_halves η

/-- A probability measure with finite `p`-th moment about one point is
approximated in primal `p`-transport by its pushforward under a simple
function, for every positive exponent. -/
theorem exists_simpleFunc_wassersteinPrimal_map_lt
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {p : ℝ} (hp : 0 < p) (μ : ProbabilityMeasure X) {x₀ : X}
    (hμ : ∫⁻ x, edist x₀ x ^ p ∂(μ : Measure X) ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ f : SimpleFunc X X, wassersteinPrimal p μ (μ.map f) < ε := by
  have hε' : 0 < min ε 1 := lt_min hε one_pos
  have hεtop : min ε 1 ≠ ∞ := (min_le_right ε 1).trans_lt ENNReal.one_lt_top |>.ne
  obtain ⟨f, hf⟩ := exists_simpleFunc_lintegral_edist_rpow_lt hp μ hμ
    (ENNReal.rpow_pos (p := p) hε' hεtop)
  refine ⟨f, ?_⟩
  calc
    _ ≤ (∫⁻ x, edist x (f x) ^ p ∂(μ : Measure X)) ^ (1 / p) :=
      wassersteinPrimal_map_self_le hp.le μ f.measurable
    _ < (min ε 1 ^ p) ^ (1 / p) := ENNReal.rpow_lt_rpow hf (one_div_pos.mpr hp)
    _ = min ε 1 := by rw [one_div, ENNReal.rpow_rpow_inv hp.ne']
    _ ≤ ε := min_le_left ε 1

/-- Moving the finitely many atoms of a simple-function pushforward into a dense
set, each by less than `t`, changes the primal `p`-transport distance by at most
`t`, for every positive exponent. -/
theorem exists_simpleFunc_mem_wassersteinPrimal_map_le
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {p : ℝ} (hp : 0 < p) (μ : ProbabilityMeasure X)
    (f : SimpleFunc X X) {S : Set X} (hS : Dense S) {t : ℝ} (ht : 0 < t) :
    ∃ g : SimpleFunc X X, (∀ x, g x ∈ S) ∧
      wassersteinPrimal p (μ.map f) (μ.map g) ≤ ENNReal.ofReal t := by
  choose s hsS hs using fun y => hS.exists_dist_lt y ht
  refine ⟨f.map s, fun x => hsS (f x), ?_⟩
  calc
    _ ≤ (∫⁻ x, edist (f x) (f.map s x) ^ p ∂(μ : Measure X)) ^ (1 / p) :=
      wassersteinPrimal_map_map_le hp.le μ f.measurable (f.map s).measurable
    _ ≤ (∫⁻ _, ENNReal.ofReal t ^ p ∂(μ : Measure X)) ^ (1 / p) := by
      gcongr with x
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (hs (f x)).le
    _ = ENNReal.ofReal t := by
      rw [lintegral_const, measure_univ, mul_one, one_div, ENNReal.rpow_rpow_inv hp.ne']

/-- On a space of diameter at most `D`, the primal `p`-transport distance is at
most the `p`-th root of `D ^ (p - 1)` times the first-moment distance, for every
real `1 ≤ p`. -/
theorem wassersteinPrimal_le_rpow_mul_wassersteinOnePrimal
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {p : ℝ} (hp : 1 ≤ p)
    {D : ℝ≥0∞} (hD : ∀ x y : X, edist x y ≤ D) (hD0 : D ≠ 0) (hDtop : D ≠ ∞)
    (μ ν : ProbabilityMeasure X) :
    wassersteinPrimal p μ ν ≤ (D ^ (p - 1) * wassersteinOnePrimal μ ν) ^ (1 / p) := by
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp
  have hc0 : D ^ (p - 1) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hD0) hDtop).ne'
  have hctop : D ^ (p - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp1 hDtop
  apply ENNReal.rpow_le_rpow _ (one_div_nonneg.mpr (zero_le_one.trans hp))
  rw [wassersteinOnePrimal]
  simp only [ENNReal.mul_iInf_of_ne hc0 hctop]
  refine le_iInf fun q => le_iInf fun hq => iInf_le_of_le q (iInf_le_of_le hq ?_)
  calc
    _ ≤ ∫⁻ z, D ^ (p - 1) * edist z.1 z.2 ∂q := lintegral_mono fun z => by
      calc
        edist z.1 z.2 ^ p = edist z.1 z.2 ^ ((p - 1) + 1) := by rw [sub_add_cancel]
        _ = edist z.1 z.2 ^ (p - 1) * edist z.1 z.2 := by
          rw [ENNReal.rpow_add_of_nonneg _ _ hp1 zero_le_one, ENNReal.rpow_one]
        _ ≤ D ^ (p - 1) * edist z.1 z.2 := by
          gcongr
          exact hD _ _
    _ = _ := lintegral_const_mul' _ _ hctop

/-- The pushforward of a probability measure under a simple function is
approximated arbitrarily well in primal `p`-transport, for every real `1 ≤ p`,
by probabilities on the finite range whose masses are natural numbers over a
common positive denominator. -/
theorem exists_rational_wassersteinPrimal_map_simpleFunc_lt
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {p : ℝ} (hp : 1 ≤ p) (μ : ProbabilityMeasure X)
    (g : SimpleFunc X X) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (N : ℕ) (ν : ProbabilityMeasure g.range) (m : g.range → ℕ), 0 < N ∧
      (∑ x, m x) = N ∧ (∀ x, (ν : Measure g.range).real {x} = (m x : ℝ) / N) ∧
      wassersteinPrimal p (μ.map g) (ν.map (fun x : g.range => (x : X))) < ε := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let gT : X → g.range := fun x => ⟨g x, g.mem_range_self x⟩
  have hgT : Measurable gT := g.measurable.subtype_mk
  let ρ : ProbabilityMeasure g.range := μ.map gT
  have hρ : ρ.map (fun x : g.range => (x : X)) = μ.map g := by
    apply Subtype.ext
    change ((μ : Measure X).map gT).map (fun x : g.range => (x : X)) = (μ : Measure X).map g
    rw [Measure.map_map measurable_subtype_coe hgT]
    rfl
  let D : ℝ≥0∞ := (∑ x : g.range, ∑ y : g.range, edist x y) + 1
  have hD (x y : g.range) : edist x y ≤ D :=
    ((Finset.single_le_sum (f := fun y => edist x y) (fun _ _ => zero_le)
      (Finset.mem_univ y)).trans
    (Finset.single_le_sum (f := fun x => ∑ y : g.range, edist x y) (fun _ _ => zero_le)
      (Finset.mem_univ x))).trans le_self_add
  have hD0 : D ≠ 0 := (zero_lt_one.trans_le le_add_self).ne'
  have hDtop : D ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => edist_ne_top _ _,
      ENNReal.one_ne_top⟩
  have hlim : Tendsto (fun N : ℕ => (D ^ (p - 1) *
      (D * ENNReal.ofReal ((Fintype.card g.range : ℝ) / (2 * N)))) ^ (1 / p))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (Fintype.card g.range : ℝ) / (2 * N)) atTop (𝓝 0) := by
      simpa only [div_div] using
        tendsto_const_div_atTop_nhds_zero_nat ((Fintype.card g.range : ℝ) / 2)
    have h2 := ENNReal.Tendsto.const_mul
      (ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h1) (Or.inr hDtop))
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp) hDtop))
    have h3 := ((ENNReal.continuous_rpow_const (y := 1 / p)).tendsto _).comp h2
    simpa only [ENNReal.ofReal_zero, mul_zero, Function.comp_def,
      ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0)] using h3
  obtain ⟨N, hNε, hN⟩ := ((hlim.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop 0)).exists
  obtain ⟨ν, m, hm, hatom, herr⟩ := exists_rational_wassersteinOnePrimal_approx ρ hD hN
  refine ⟨N, ν, m, hN, hm, hatom, ?_⟩
  rw [← hρ]
  calc
    _ ≤ (1 : NNReal) * wassersteinPrimal p ρ ν :=
      wassersteinPrimal_map_le hp0 ρ ν isometry_subtype_coe.lipschitzWith
    _ = wassersteinPrimal p ρ ν := by rw [ENNReal.coe_one, one_mul]
    _ ≤ (D ^ (p - 1) * wassersteinOnePrimal ρ ν) ^ (1 / p) :=
      wassersteinPrimal_le_rpow_mul_wassersteinOnePrimal hp hD hD0 hDtop ρ ν
    _ ≤ (D ^ (p - 1) * (D * ENNReal.ofReal ((Fintype.card g.range : ℝ) / (2 * N)))) ^
        (1 / p) := by
      gcongr
    _ < ε := hNε

/-- Finite `p`-transport distance to a point mass means finite `p`-th moment about
that point, for every positive exponent. -/
theorem lintegral_edist_rpow_ne_top_of_wassersteinPrimal_dirac_ne_top
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {p : ℝ} (hp : 0 < p) {μ : ProbabilityMeasure X} {x₀ : X}
    (hμ : wassersteinPrimal p μ (Measure.dirac x₀).toProbabilityMeasure ≠ ∞) :
    ∫⁻ x, edist x₀ x ^ p ∂(μ : Measure X) ≠ ∞ := by
  intro h
  rw [wassersteinPrimal_dirac_right, h, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)] at hμ
  exact hμ rfl

/-- A probability measure at finite `p`-transport distance from a probability
measure of finite `p`-th moment also has finite `p`-th moment, for `1 ≤ p`. -/
theorem wassersteinPrimal_dirac_ne_top_of_ne_top
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] [StandardBorelSpace X] {p : ℝ} (hp : 1 ≤ p)
    {μ ν : ProbabilityMeasure X} {x₀ : X}
    (hμ : wassersteinPrimal p μ (Measure.dirac x₀).toProbabilityMeasure ≠ ∞)
    (hμν : wassersteinPrimal p μ ν ≠ ∞) :
    wassersteinPrimal p ν (Measure.dirac x₀).toProbabilityMeasure ≠ ∞ := by
  apply ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hμν, hμ⟩)
  exact (wassersteinPrimal_triangle hp _ μ _).trans_eq
    (by rw [wassersteinPrimal_comm p _ μ])

/-- **Journal Lemma 2.4, intrinsic form.** For every real `1 ≤ p`, on a
complete separable metric space, every probability measure of finite `p`-th
moment is approximated in primal `p`-transport, to any positive accuracy, by a
probability measure on a finite subset of a prescribed dense set whose masses
are natural numbers over a common positive denominator. -/
theorem exists_finset_rational_wassersteinPrimal_lt
    {X : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] {p : ℝ} (hp : 1 ≤ p) {S : Set X} (hS : Dense S)
    (μ : ProbabilityMeasure X) {x₀ : X}
    (hμ : wassersteinPrimal p μ (Measure.dirac x₀).toProbabilityMeasure ≠ ∞)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ T : Finset X, (T : Set X) ⊆ S ∧
      ∃ (N : ℕ) (ν : ProbabilityMeasure T) (m : T → ℕ), 0 < N ∧ (∑ x, m x) = N ∧
        (∀ x, (ν : Measure T).real {x} = (m x : ℝ) / N) ∧
        wassersteinPrimal p μ (ν.map (fun x : T => (x : X))) < ε := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hmom := lintegral_edist_rpow_ne_top_of_wassersteinPrimal_dirac_ne_top hp0 hμ
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
  obtain ⟨f, hf⟩ := exists_simpleFunc_wassersteinPrimal_map_lt hp0 μ hmom hε3
  obtain ⟨t, -, ht0, htε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε3
  obtain ⟨g, hgS, hg⟩ :=
    exists_simpleFunc_mem_wassersteinPrimal_map_le hp0 μ f hS (ENNReal.ofReal_pos.mp ht0)
  obtain ⟨N, ν, m, hN, hm, hatom, hν⟩ :=
    exists_rational_wassersteinPrimal_map_simpleFunc_lt hp μ g hε3
  refine ⟨g.range, fun y hy => ?_, N, ν, m, hN, hm, hatom, ?_⟩
  · obtain ⟨x, rfl⟩ := (SimpleFunc.mem_range.mp hy)
    exact hgS x
  calc
    _ ≤ wassersteinPrimal p μ (μ.map f) + wassersteinPrimal p (μ.map f) (μ.map g) +
        wassersteinPrimal p (μ.map g) (ν.map (fun x : g.range => (x : X))) :=
      (wassersteinPrimal_triangle hp _ (μ.map g) _).trans
        (add_le_add (wassersteinPrimal_triangle hp _ _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 :=
      ENNReal.add_lt_add (ENNReal.add_lt_add hf (hg.trans_lt htε)) hν
    _ = ε := ENNReal.add_thirds ε

/-- **Journal Lemma 2.4, density.** For every real `1 ≤ p`, on a complete
separable metric space and for every dense subset `S`, every probability
measure of finite `p`-th moment is approximated in primal `p`-transport, to any
positive accuracy, by a probability measure of finite `p`-th moment whose
support is a finite subset of `S` and whose point masses are all rational. -/
theorem exists_finite_support_rational_wassersteinPrimal_lt
    {X : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] {p : ℝ} (hp : 1 ≤ p) {S : Set X} (hS : Dense S)
    (μ : ProbabilityMeasure X) {x₀ : X}
    (hμ : wassersteinPrimal p μ (Measure.dirac x₀).toProbabilityMeasure ≠ ∞)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ ν : ProbabilityMeasure X, (ν : Measure X).support.Finite ∧
      (ν : Measure X).support ⊆ S ∧ (∀ x, ∃ r : ℚ, (ν : Measure X).real {x} = r) ∧
      wassersteinPrimal p ν (Measure.dirac x₀).toProbabilityMeasure ≠ ∞ ∧
      wassersteinPrimal p μ ν < ε := by
  obtain ⟨T, hTS, N, ν, m, -, -, hatom, hν⟩ :=
    exists_finset_rational_wassersteinPrimal_lt hp hS μ hμ hε
  have hsupp := support_map_finset_subtype_subset T ν
  refine ⟨ν.map (fun x : T => (x : X)), T.finite_toSet.subset hsupp, hsupp.trans hTS,
    fun x => ?_, wassersteinPrimal_dirac_ne_top_of_ne_top hp hμ (hν.trans_le le_top).ne, hν⟩
  rw [Measure.real, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply measurable_subtype_coe (measurableSet_singleton x)]
  by_cases hx : x ∈ T
  · refine ⟨(m ⟨x, hx⟩ : ℚ) / N, ?_⟩
    have he : (fun y : T => (y : X)) ⁻¹' {x} = {⟨x, hx⟩} := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff]
    rw [he, ← Measure.real, hatom]
    push_cast
    rfl
  · refine ⟨0, ?_⟩
    have he : (fun y : T => (y : X)) ⁻¹' {x} = ∅ := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro rfl
      exact hx y.property
    simp [he]

/-- Probability measures on finite subsets of a countable set with rational
point masses form a countable family. -/
theorem countable_iUnion_map_finset_rational {X : Type*} [MeasurableSpace X]
    {S : Set X} (hS : S.Countable) :
    (⋃ T ∈ {T : Finset X | (T : Set X) ⊆ S},
      (fun ν : ProbabilityMeasure T => ν.map (fun x : T => (x : X))) ''
        {ν | ∀ x, ∃ r : ℚ, (ν : Measure T).real {x} = r}).Countable := by
  have hA : {T : Finset X | (T : Set X) ⊆ S}.Countable := by
    refine ((Set.countable_ofPred_finite_subset hS).preimage
      (f := fun T : Finset X => (T : Set X)) Finset.coe_injective).mono ?_
    intro T hT
    exact ⟨T.finite_toSet, hT⟩
  refine hA.biUnion fun T _ => Countable.image ?_ _
  let F : ProbabilityMeasure T → (T → ℝ) := fun ν x => (ν : Measure T).real {x}
  have hF : Function.Injective F := by
    intro ν ν' h
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.ext_iff_singleton.mpr
    intro x
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (congr_fun h x)
  apply ((Set.countable_range fun r : T → ℚ => fun x => (r x : ℝ)).preimage hF).mono
  intro ν hν
  choose r hr using hν
  exact ⟨r, funext fun x => (hr x).symm⟩

/-- **Journal Lemma 2.4, separability.** For every real `1 ≤ p`, on a complete
separable metric space there is a countable family of probability measures of
finite `p`-th moment which is dense, in primal `p`-transport, among all
probability measures of finite `p`-th moment. -/
theorem exists_countable_dense_wassersteinPrimal
    {X : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] {p : ℝ} (hp : 1 ≤ p) (x₀ : X) :
    ∃ D : Set (ProbabilityMeasure X), D.Countable ∧
      (∀ ν ∈ D, wassersteinPrimal p ν (Measure.dirac x₀).toProbabilityMeasure ≠ ∞) ∧
      ∀ μ : ProbabilityMeasure X,
        wassersteinPrimal p μ (Measure.dirac x₀).toProbabilityMeasure ≠ ∞ →
        ∀ ε : ℝ≥0∞, 0 < ε → ∃ ν ∈ D, wassersteinPrimal p μ ν < ε := by
  obtain ⟨S, hSc, hS⟩ := exists_countable_dense X
  refine ⟨{ν | wassersteinPrimal p ν (Measure.dirac x₀).toProbabilityMeasure ≠ ∞} ∩
    ⋃ T ∈ {T : Finset X | (T : Set X) ⊆ S},
      (fun ν : ProbabilityMeasure T => ν.map (fun x : T => (x : X))) ''
        {ν | ∀ x, ∃ r : ℚ, (ν : Measure T).real {x} = r},
    (countable_iUnion_map_finset_rational hSc).mono inter_subset_right,
    fun ν hν => hν.1, fun μ hμ ε hε => ?_⟩
  obtain ⟨T, hTS, N, ν, m, -, -, hatom, hν⟩ :=
    exists_finset_rational_wassersteinPrimal_lt hp hS μ hμ hε
  refine ⟨ν.map (fun x : T => (x : X)),
    ⟨wassersteinPrimal_dirac_ne_top_of_ne_top hp hμ (hν.trans_le le_top).ne,
      mem_biUnion hTS ⟨ν, fun x => ⟨(m x : ℚ) / N, ?_⟩, rfl⟩⟩, hν⟩
  rw [hatom]
  push_cast
  rfl

end MeasureTheory.ProbabilityMeasure

namespace MeasureTheory.WassersteinP

/-- **Journal Lemma 2.4, separability in the transport space.** For every real
`1 ≤ p`, on a complete separable metric space, the probability measures of
finite `p`-th moment form a separable subset of the extended `p`-transport
space. -/
theorem isSeparable_setOf_edist_dirac_ne_top
    {p : ℝ} [Fact (1 ≤ p)] {X : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (x₀ : X) :
    IsSeparable {μ : WassersteinP p X |
      edist μ (ofProbabilityMeasure (Measure.dirac x₀).toProbabilityMeasure) ≠ ∞} := by
  obtain ⟨D, hDc, -, hD⟩ :=
    ProbabilityMeasure.exists_countable_dense_wassersteinPrimal (p := p) Fact.out x₀
  refine ⟨ofProbabilityMeasure '' D, hDc.image _, fun μ hμ => ?_⟩
  refine EMetric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨ν, hν, hμν⟩ := hD μ.toProbabilityMeasure hμ ε hε
  exact ⟨ofProbabilityMeasure ν, mem_image_of_mem _ hν, hμν⟩

/-- For every real `1 ≤ p`, the space of probability measures of finite `p`-th
moment with the primal `p`-transport distance is separable when the underlying
metric space is complete and separable. -/
theorem separableSpace_setOf_edist_dirac_ne_top
    {p : ℝ} [Fact (1 ≤ p)] {X : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (x₀ : X) :
    SeparableSpace {μ : WassersteinP p X |
      edist μ (ofProbabilityMeasure (Measure.dirac x₀).toProbabilityMeasure) ≠ ∞} :=
  (isSeparable_setOf_edist_dirac_ne_top x₀).separableSpace

end MeasureTheory.WassersteinP
