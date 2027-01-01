/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.CauchyTightness
import RicciFlow.MeasureTheory.WassersteinOne.LowerSemicontinuity
import RicciFlow.MeasureTheory.WassersteinOne.PrimalTopology
import RicciFlow.MeasureTheory.Measure.TightSubsequence

/-!
# Completeness of primal transport convergence

Tightness gives a weakly convergent subsequence. Lower semicontinuity of
transport transfers the Cauchy bounds to its limit. Finite first moments
are not assumed: the result holds for every finite-distance component.
-/

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory.ProbabilityMeasure

/-- Every transport-Cauchy sequence has a probability limit in both the
transport and weak topologies on a complete separable metric space. -/
theorem exists_tendsto_wassersteinOnePrimal_of_cauchy
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X] (μs : ℕ → ProbabilityMeasure X)
    (hc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      wassersteinOnePrimal (μs m) (μs n) < ε) :
    ∃ μ : ProbabilityMeasure X, Tendsto μs atTop (𝓝 μ) ∧
      Tendsto (fun n => wassersteinOnePrimal (μs n) μ) atTop (𝓝 0) := by
  have hT := isTightMeasureSet_range_of_wassersteinOnePrimal_cauchy μs (fun ε hε => by
    obtain ⟨N, hN⟩ := hc ε hε
    exact ⟨N, fun n hn => hN n hn N le_rfl⟩)
  obtain ⟨μ, φ, hφ, hμ⟩ := tendsto_subseq_of_isTightMeasureSet μs hT
  have htransport : Tendsto (fun n => wassersteinOnePrimal (μs n) μ) atTop (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    filter_upwards [eventually_ge_atTop N] with n hn
    apply wassersteinOnePrimal_le_of_tendsto (μs := fun _ => μs n)
      tendsto_const_nhds hμ
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop N)] with i hi
    exact (hN n hn (φ i) hi).le
  exact ⟨μ, tendsto_of_wassersteinOnePrimal_tendsto_zero htransport, htransport⟩

end MeasureTheory.ProbabilityMeasure
