/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.MetricVariance
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Weak lower semicontinuity of metric variance

Product weak convergence and the nonnegative continuous Portmanteau inequality
control independent-pair second moments, including infinite moments. Taking the
two sequences equal gives the lower-semicontinuity assertion of Bamler
compactness, arXiv Lemma 2.10 / journal Lemma 2.9.
-/

open Filter
open scoped ENNReal Topology

namespace MeasureTheory

/-- Independent-pair variance is lower semicontinuous along two weakly
convergent sequences of probability measures. -/
theorem metricVariance_le_liminf_of_tendsto
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    {μs νs : ℕ → ProbabilityMeasure X} {μ ν : ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) (hν : Tendsto νs atTop (𝓝 ν)) :
    metricVariance (μ : Measure X) (ν : Measure X) ≤
      atTop.liminf (fun n => metricVariance (μs n : Measure X) (νs n : Measure X)) := by
  have hp : Tendsto (fun n => (μs n).prod (νs n)) atTop (𝓝 (μ.prod ν)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hμ.prodMk_nhds hν)
  have h := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := (μ.prod ν : Measure (X × X))) (μs := fun n => ((μs n).prod (νs n) : Measure (X × X)))
    (f := fun p : X × X => dist p.1 p.2 ^ 2)
    (by fun_prop) (fun _ => sq_nonneg _)
    (fun _ ho => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hp ho)
  have hv (a b : ProbabilityMeasure X) :
      (∫⁻ p : X × X, ENNReal.ofReal (dist p.1 p.2 ^ 2) ∂(a.prod b : Measure (X × X))) =
        metricVariance (a : Measure X) (b : Measure X) := by
    simp_rw [ENNReal.ofReal_pow dist_nonneg, ← edist_dist]
    exact lintegral_prod _ (by fun_prop)
  simpa only [hv] using h

/-- A uniform eventual variance bound passes to a pair of weak limits. -/
theorem metricVariance_le_of_tendsto
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    {μs νs : ℕ → ProbabilityMeasure X} {μ ν : ProbabilityMeasure X} {C : ℝ≥0∞}
    (hμ : Tendsto μs atTop (𝓝 μ)) (hν : Tendsto νs atTop (𝓝 ν))
    (hC : ∀ᶠ n in atTop, metricVariance (μs n : Measure X) (νs n : Measure X) ≤ C) :
    metricVariance (μ : Measure X) (ν : Measure X) ≤ C :=
  (metricVariance_le_liminf_of_tendsto hμ hν).trans
    (liminf_le_of_frequently_le hC.frequently)

end MeasureTheory
