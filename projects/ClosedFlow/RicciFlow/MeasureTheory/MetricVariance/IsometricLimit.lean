/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.MetricVariance.WeakConvergence
import RicciFlow.MeasureTheory.MetricVariance.Isometry
/-! # Variance bounds for limits of isometrically embedded varying spaces -/
open Filter
open scoped ENNReal Topology
universe u
namespace MeasureTheory
/-- Weak convergence in a common ambient preserves the limiting upper bound
on independent-pair variance of isometrically embedded varying spaces. -/
theorem metricVariance_le_of_tendsto_map_isometry
    {X : ℕ → Type u} [∀ n, MetricSpace (X n)] [∀ n, MeasurableSpace (X n)]
    [∀ n, BorelSpace (X n)]
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]
    (μs : ∀ n, ProbabilityMeasure (X n)) (μ : ProbabilityMeasure Y)
    (i : ∀ n, X n → Y) (hi : ∀ n, Isometry (i n))
    (hμ : Tendsto (fun n => (μs n).map (i n)) atTop (𝓝 μ))
    {V : ℝ≥0∞}
    (hV : Tendsto (fun n => metricVariance (μs n : Measure (X n)) (μs n))
      atTop (𝓝 V)) :
    metricVariance (μ : Measure Y) μ ≤ V := by
  have heq (n : ℕ) :
      metricVariance ((μs n).map (i n) : Measure Y) ((μs n).map (i n)) =
        metricVariance (μs n : Measure (X n)) (μs n) := by
    simp only [ProbabilityMeasure.toMeasure_map]
    exact metricVariance_map_isometry _ _ (hi n)
  have h := metricVariance_le_liminf_of_tendsto hμ hμ
  simp_rw [heq] at h
  rwa [hV.liminf_eq] at h
end MeasureTheory
