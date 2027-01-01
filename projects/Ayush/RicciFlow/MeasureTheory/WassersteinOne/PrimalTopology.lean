/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.PrimalMetric
import RicciFlow.MeasureTheory.WassersteinOne.Topology

/-!
# Weak convergence and separation for primal Wasserstein distance

Weak duality transfers these facts from bounded Lipschitz tests. No new metric
instance is installed on probability measures, whose default topology is weak.
-/

open Filter
open scoped ENNReal Topology

namespace MeasureTheory.ProbabilityMeasure

/-- Convergence in the primal transport distance implies weak convergence. -/
theorem tendsto_of_wassersteinOnePrimal_tendsto_zero
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (h : Tendsto (fun i => wassersteinOnePrimal (μs i) μ) l (𝓝 0)) :
    Tendsto μs l (𝓝 μ) := by
  apply tendsto_of_wassersteinOne_tendsto_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) (fun i => wassersteinOne_le_wassersteinOnePrimal (μs i) μ)

/-- The primal distance separates Borel probability measures. -/
@[simp] theorem wassersteinOnePrimal_eq_zero_iff
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ ν : ProbabilityMeasure X) :
    wassersteinOnePrimal μ ν = 0 ↔ μ = ν := by
  constructor
  · intro h
    apply (wassersteinOne_eq_zero_iff μ ν).mp
    exact le_antisymm (by simpa only [h] using wassersteinOne_le_wassersteinOnePrimal μ ν) bot_le
  · rintro rfl
    exact wassersteinOnePrimal_self μ

end MeasureTheory.ProbabilityMeasure
