/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.Space
import RicciFlow.MeasureTheory.WassersteinP.Separability

/-!
# Rational finitely supported probabilities are dense for primal transport

Journal Lemma 2.4 for `p = 1`. On a complete separable metric space, for every
dense subset `S`, every probability measure of finite first moment is the limit
in primal first-moment transport of probability measures of finite support in
`S` with rational masses. Consequently the probability measures of finite first
moment form a separable set for the transport distance.

Each statement about `wassersteinOnePrimal` is the case `p = 1` of the general
statement in `RicciFlow.MeasureTheory.WassersteinP.Separability`, through
`wassersteinPrimal_one`.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology

namespace MeasureTheory.ProbabilityMeasure

/-- Moving the finitely many atoms of a simple-function pushforward into a dense
set, each by less than `t`, changes the primal transport distance by at most `t`. -/
theorem exists_simpleFunc_mem_wassersteinOnePrimal_map_le
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] (μ : ProbabilityMeasure X) (f : SimpleFunc X X)
    {S : Set X} (hS : Dense S) {t : ℝ} (ht : 0 < t) :
    ∃ g : SimpleFunc X X, (∀ x, g x ∈ S) ∧
      wassersteinOnePrimal (μ.map f) (μ.map g) ≤ ENNReal.ofReal t := by
  simpa only [wassersteinPrimal_one] using
    exists_simpleFunc_mem_wassersteinPrimal_map_le one_pos μ f hS ht

/-- The pushforward of a probability measure under a simple function is
approximated arbitrarily well in primal transport by probabilities on the finite
range whose masses are natural numbers over a common positive denominator. -/
theorem exists_rational_wassersteinOnePrimal_map_simpleFunc_lt
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : ProbabilityMeasure X) (g : SimpleFunc X X)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (N : ℕ) (ν : ProbabilityMeasure g.range) (m : g.range → ℕ), 0 < N ∧
      (∑ x, m x) = N ∧ (∀ x, (ν : Measure g.range).real {x} = (m x : ℝ) / N) ∧
      wassersteinOnePrimal (μ.map g) (ν.map (fun x : g.range => (x : X))) < ε := by
  simpa only [wassersteinPrimal_one] using
    exists_rational_wassersteinPrimal_map_simpleFunc_lt le_rfl μ g hε

/-- A probability measure at finite primal transport distance from a probability
measure of finite first moment also has finite first moment. -/
theorem wassersteinOnePrimal_dirac_ne_top_of_ne_top
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] [StandardBorelSpace X] {μ ν : ProbabilityMeasure X} {x₀ : X}
    (hμ : wassersteinOnePrimal μ (Measure.dirac x₀).toProbabilityMeasure ≠ ∞)
    (hμν : wassersteinOnePrimal μ ν ≠ ∞) :
    wassersteinOnePrimal ν (Measure.dirac x₀).toProbabilityMeasure ≠ ∞ := by
  rw [← wassersteinPrimal_one] at hμ hμν ⊢
  exact wassersteinPrimal_dirac_ne_top_of_ne_top le_rfl hμ hμν

/-- **Journal Lemma 2.4, `p = 1`, intrinsic form.** On a complete separable
metric space, every probability measure of finite first moment is approximated
in primal transport, to any positive accuracy, by a probability measure on a
finite subset of a prescribed dense set whose masses are natural numbers over a
common positive denominator. -/
theorem exists_finset_rational_wassersteinOnePrimal_lt
    {X : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] {S : Set X} (hS : Dense S)
    (μ : ProbabilityMeasure X) {x₀ : X}
    (hμ : wassersteinOnePrimal μ (Measure.dirac x₀).toProbabilityMeasure ≠ ∞)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ T : Finset X, (T : Set X) ⊆ S ∧
      ∃ (N : ℕ) (ν : ProbabilityMeasure T) (m : T → ℕ), 0 < N ∧ (∑ x, m x) = N ∧
        (∀ x, (ν : Measure T).real {x} = (m x : ℝ) / N) ∧
        wassersteinOnePrimal μ (ν.map (fun x : T => (x : X))) < ε := by
  rw [← wassersteinPrimal_one] at hμ
  simpa only [wassersteinPrimal_one] using
    exists_finset_rational_wassersteinPrimal_lt le_rfl hS μ hμ hε

/-- **Journal Lemma 2.4, `p = 1`, density.** On a complete separable metric
space, for every dense subset `S`, every probability measure of finite first
moment is approximated in primal transport, to any positive accuracy, by a
probability measure of finite first moment whose support is a finite subset of
`S` and whose point masses are all rational. -/
theorem exists_finite_support_rational_wassersteinOnePrimal_lt
    {X : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] {S : Set X} (hS : Dense S)
    (μ : ProbabilityMeasure X) {x₀ : X}
    (hμ : wassersteinOnePrimal μ (Measure.dirac x₀).toProbabilityMeasure ≠ ∞)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ ν : ProbabilityMeasure X, (ν : Measure X).support.Finite ∧
      (ν : Measure X).support ⊆ S ∧ (∀ x, ∃ r : ℚ, (ν : Measure X).real {x} = r) ∧
      wassersteinOnePrimal ν (Measure.dirac x₀).toProbabilityMeasure ≠ ∞ ∧
      wassersteinOnePrimal μ ν < ε := by
  rw [← wassersteinPrimal_one] at hμ
  simpa only [wassersteinPrimal_one] using
    exists_finite_support_rational_wassersteinPrimal_lt le_rfl hS μ hμ hε

/-- **Journal Lemma 2.4, `p = 1`, separability.** On a complete separable metric
space there is a countable family of probability measures of finite first moment
which is dense, in primal transport, among all probability measures of finite
first moment. -/
theorem exists_countable_dense_wassersteinOnePrimal
    {X : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (x₀ : X) :
    ∃ D : Set (ProbabilityMeasure X), D.Countable ∧
      (∀ ν ∈ D, wassersteinOnePrimal ν (Measure.dirac x₀).toProbabilityMeasure ≠ ∞) ∧
      ∀ μ : ProbabilityMeasure X,
        wassersteinOnePrimal μ (Measure.dirac x₀).toProbabilityMeasure ≠ ∞ →
        ∀ ε : ℝ≥0∞, 0 < ε → ∃ ν ∈ D, wassersteinOnePrimal μ ν < ε := by
  simpa only [wassersteinPrimal_one] using exists_countable_dense_wassersteinPrimal le_rfl x₀

end MeasureTheory.ProbabilityMeasure

namespace MeasureTheory.WassersteinOne

/-- **Journal Lemma 2.4, `p = 1`, separability in the transport space.** On a
complete separable metric space, the probability measures of finite first
moment form a separable subset of the extended metric transport space. -/
theorem isSeparable_setOf_edist_dirac_ne_top
    {X : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (x₀ : X) :
    IsSeparable {μ : WassersteinOne X |
      edist μ (ofProbabilityMeasure (Measure.dirac x₀).toProbabilityMeasure) ≠ ∞} := by
  obtain ⟨D, hDc, -, hD⟩ := ProbabilityMeasure.exists_countable_dense_wassersteinOnePrimal x₀
  refine ⟨ofProbabilityMeasure '' D, hDc.image _, fun μ hμ => ?_⟩
  refine EMetric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨ν, hν, hμν⟩ := hD μ.toProbabilityMeasure hμ ε hε
  exact ⟨ofProbabilityMeasure ν, mem_image_of_mem _ hν, hμν⟩

/-- The space of probability measures of finite first moment, with the primal
transport distance, is separable when the underlying metric space is complete
and separable. -/
theorem separableSpace_setOf_edist_dirac_ne_top
    {X : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (x₀ : X) :
    SeparableSpace {μ : WassersteinOne X |
      edist μ (ofProbabilityMeasure (Measure.dirac x₀).toProbabilityMeasure) ≠ ∞} :=
  (isSeparable_setOf_edist_dirac_ne_top x₀).separableSpace

end MeasureTheory.WassersteinOne
