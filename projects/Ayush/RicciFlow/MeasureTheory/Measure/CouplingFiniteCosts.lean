/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import RicciFlow.MeasureTheory.Measure.CouplingIntegralBounds
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
/-! # One actual coupling for finitely many costs -/
universe u v w q a
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace MeasureTheory.Measure
/-- Actual common-marginal couplings with finitely many vanishing costs produce
ONE old-old coupling before all those costs, with a uniform Cauchy bound. -/
theorem exists_isCoupling_cauchy_of_finite_common_marginal_costs
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] [∀ n, StandardBorelSpace (X n)]
    {Z : Type*} [MeasurableSpace Z] {ι : Type*} [Finite ι]
    (μ : ∀ n, ProbabilityMeasure (X n)) (ν : ProbabilityMeasure Z)
    (q : ∀ n, Measure (X n × Z)) (hq : ∀ n, (q n).IsCoupling (μ n) ν)
    (a : ∀ n, ι → X n × Z → ℝ≥0∞) (ha : ∀ n k, Measurable (a n k))
    (c : ∀ i j, ι → X i × X j → ℝ≥0∞) (hc : ∀ i j k, Measurable (c i j k))
    (htri : ∀ i j k x y z, c i j k (x, y) ≤ a i k (x, z) + a j k (y, z))
    (hlim : ∀ k, Tendsto (fun n => ∫⁻ z, a n k z ∂q n) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ i ≥ N, ∀ j ≥ N, ∃ r : Measure (X i × X j),
      r.IsCoupling (μ i) (μ j) ∧ ∀ k, (∫⁻ z, c i j k z ∂r) ≤ ENNReal.ofReal ε := by
  have hsmall : ∀ᶠ n in atTop, ∀ k, (∫⁻ z, a n k z ∂q n) ≤ ENNReal.ofReal (ε / 2) := by
    apply Filter.eventually_all.mpr
    intro k
    exact ((hlim k).eventually_lt_const (ENNReal.ofReal_pos.mpr (by positivity))).mono
      (fun _ h => h.le)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
  refine ⟨N, ?_⟩
  intro i hi j hj
  obtain ⟨r, hr, hb⟩ := exists_isCoupling_with_common_second_integral_bounds
    (μ i : Measure (X i)) (μ j : Measure (X j)) (ν : Measure Z) (hq i) (hq j)
  refine ⟨r, hr, ?_⟩
  intro k
  calc
    (∫⁻ z, c i j k z ∂r) ≤ (∫⁻ z, a i k z ∂q i) + ∫⁻ z, a j k z ∂q j :=
      (hb (a i k) (a j k) (c i j k) (ha i k) (ha j k) (hc i j k)).1 (htri i j k)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add (hN i hi k) (hN j hj k)
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      linarith
end MeasureTheory.Measure
