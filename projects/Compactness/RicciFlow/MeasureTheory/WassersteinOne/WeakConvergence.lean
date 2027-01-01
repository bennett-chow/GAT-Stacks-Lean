/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.ApproximationCost
import RicciFlow.MeasureTheory.WassersteinOne.FiniteRangeConvergence
import RicciFlow.MeasureTheory.Measure.FiniteApproximation
import RicciFlow.MeasureTheory.WassersteinOne.PrimalMetric
import RicciFlow.MeasureTheory.MetricVariance.WeakMoments
import RicciFlow.MeasureTheory.MetricVariance.WeakConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Weak convergence with bounded variance implies transport convergence

This proves the transport assertion of Bamler compactness, arXiv 2008.09298v2
Lemma 2.10 / Inventiones Lemma 2.9. The proof constructs finite approximations
with continuity cells and controls the exceptional mass by second moments.
It uses actual couplings and does not assume Kantorovich--Rubinstein duality.
The companion lower-semicontinuity assertion is in MetricVariance.WeakConvergence.
-/

open Filter
open scoped ENNReal Topology

namespace MeasureTheory.ProbabilityMeasure

private theorem exists_small_approximation_error (K : NNReal) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧
      ((ENNReal.ofReal η + (K : ℝ≥0∞) ^ (1 / (2 : ℝ)) *
          (ENNReal.ofReal η) ^ (1 / (2 : ℝ))) + ENNReal.ofReal η) +
        (ENNReal.ofReal η + (K : ℝ≥0∞) ^ (1 / (2 : ℝ)) *
          (ENNReal.ofReal η) ^ (1 / (2 : ℝ))) < ε := by
  let a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he : Tendsto (fun n => ENNReal.ofReal (a n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp ha
  have hr : Tendsto (fun n => (ENNReal.ofReal (a n)) ^ (1 / (2 : ℝ)))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.continuous_rpow_const (y := (1 / (2 : ℝ)))).continuousAt.tendsto.comp he
  have hm : Tendsto (fun n => (K : ℝ≥0∞) ^ (1 / (2 : ℝ)) *
      (ENNReal.ofReal (a n)) ^ (1 / (2 : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuousAt_const_mul
      (Or.inl (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top))).tendsto.comp hr
  have hsum := ((he.add hm).add he).add (he.add hm)
  simp only [add_zero] at hsum
  obtain ⟨n, hn⟩ := (hsum.eventually (gt_mem_nhds hε)).exists
  exact ⟨a n, by dsimp [a]; positivity, hn⟩

/-- Weak convergence and an eventual uniform centered second-moment bound imply
convergence in the primal transport distance. -/
theorem tendsto_wassersteinOnePrimal_of_tendsto_of_centered_bound
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [StandardBorelSpace X]
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) (x₀ : X) {K : NNReal}
    (hK : ∀ᶠ i in atTop, metricVariance (Measure.dirac x₀) (μs i : Measure X) ≤ K) :
    Tendsto (fun i => wassersteinOnePrimal (μs i) μ) atTop (𝓝 0) := by
  have hKμ : metricVariance (Measure.dirac x₀) (μ : Measure X) ≤ K := by
    simpa using metricVariance_le_of_tendsto
      (μs := fun _ => (Measure.dirac x₀).toProbabilityMeasure)
      (μ := (Measure.dirac x₀).toProbabilityMeasure) tendsto_const_nhds hμ hK
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨η, hη, herr⟩ := exists_small_approximation_error K hε
  obtain ⟨f, U, hUopen, hUnull, hmass, hnear, hfar, hfnull⟩ :=
    exists_simpleFunc_approximation μ x₀ η hη (ENNReal.ofReal η) (by positivity)
  have hmassconv : Tendsto (fun i => (μs i : Measure X) Uᶜ) atTop
      (𝓝 ((μ : Measure X) Uᶜ)) :=
    tendsto_measure_of_null_frontier_of_tendsto' hμ (by simpa using hUnull)
  have hmasssmall : ∀ᶠ i in atTop, (μs i : Measure X) Uᶜ < ENNReal.ofReal η :=
    hmassconv.eventually (gt_mem_nhds hmass)
  have hfinite := tendsto_wassersteinOnePrimal_map_of_tendsto hμ f.measurable
    f.finite_range hfnull
  have hfiniteSmall : ∀ᶠ i in atTop,
      wassersteinOnePrimal ((μs i).map f) (μ.map f) ≤ ENNReal.ofReal η :=
    ENNReal.tendsto_nhds_zero.mp hfinite _ (by positivity)
  let B := ENNReal.ofReal η + (K : ℝ≥0∞) ^ (1 / (2 : ℝ)) *
    (ENNReal.ofReal η) ^ (1 / (2 : ℝ))
  have hcost (ν : ProbabilityMeasure X)
      (hv : metricVariance (Measure.dirac x₀) (ν : Measure X) ≤ K)
      (hm : (ν : Measure X) Uᶜ ≤ ENNReal.ofReal η) :
      wassersteinOnePrimal ν (ν.map f) ≤ B := by
    apply (wassersteinOnePrimal_map_self_le_of_approx ν f.measurable hUopen.measurableSet x₀
      (ENNReal.ofReal η) (fun x hx => by
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal (hnear x hx)) hfar).trans
    exact add_le_add le_rfl (mul_le_mul
      (ENNReal.rpow_le_rpow hv (by positivity))
      (ENNReal.rpow_le_rpow hm (by positivity)) bot_le bot_le)
  filter_upwards [hK, hmasssmall, hfiniteSmall] with i hi hmi hfi
  calc
    wassersteinOnePrimal (μs i) μ ≤
        wassersteinOnePrimal (μs i) ((μs i).map f) +
          wassersteinOnePrimal ((μs i).map f) μ :=
      wassersteinOnePrimal_triangle _ _ _
    _ ≤ wassersteinOnePrimal (μs i) ((μs i).map f) +
        (wassersteinOnePrimal ((μs i).map f) (μ.map f) +
          wassersteinOnePrimal (μ.map f) μ) :=
      add_le_add le_rfl (wassersteinOnePrimal_triangle _ _ _)
    _ ≤ B + (ENNReal.ofReal η + B) := by
      rw [wassersteinOnePrimal_comm (μ.map f) μ]
      exact add_le_add (hcost (μs i) hi hmi.le) (add_le_add hfi (hcost μ hKμ hmass.le))
    _ ≤ ε := by rw [← add_assoc]; exact herr.le

/-- Weak convergence and an eventual uniform self-variance bound imply
convergence in the primal transport distance. This is the transport conclusion
of Bamler compactness, arXiv Lemma 2.10 / journal Lemma 2.9. -/
theorem tendsto_wassersteinOnePrimal_of_tendsto_of_bounded_metricVariance
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [StandardBorelSpace X]
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) {C : NNReal}
    (hvar : ∀ᶠ i in atTop, metricVariance (μs i : Measure X) (μs i : Measure X) ≤ C) :
    Tendsto (fun i => wassersteinOnePrimal (μs i) μ) atTop (𝓝 0) := by
  obtain ⟨x₀⟩ := μ.nonempty
  obtain ⟨K, hK⟩ := exists_eventually_metricVariance_dirac_le_of_tendsto hμ x₀ hvar
  exact tendsto_wassersteinOnePrimal_of_tendsto_of_centered_bound hμ x₀ hK

/-- The same bounded-variance criterion gives convergence in the dual distance. -/
theorem tendsto_wassersteinOne_of_tendsto_of_bounded_metricVariance
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [StandardBorelSpace X]
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) {C : NNReal}
    (hvar : ∀ᶠ i in atTop, metricVariance (μs i : Measure X) (μs i : Measure X) ≤ C) :
    Tendsto (fun i => wassersteinOne (μs i) μ) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_wassersteinOnePrimal_of_tendsto_of_bounded_metricVariance hμ hvar)
    (fun _ => bot_le) (fun i => wassersteinOne_le_wassersteinOnePrimal (μs i) μ)

end MeasureTheory.ProbabilityMeasure
