/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.WeakConditioning

/-! The open-set Portmanteau bound for finite weak limits, including
zero total mass. Normalized probabilities and convergence of total masses
reduce it to the pinned probability-measure theorem. -/

noncomputable section
open Set Metric Filter TopologicalSpace
open scoped Topology ENNReal

namespace MeasureTheory.FiniteMeasure

/-- Weak convergence of finite measures gives the open-set lower
mass bound, including a zero limit measure and an empty ambient space. -/
theorem le_liminf_measure_open_of_tendsto
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μs : ℕ → FiniteMeasure X} {μ : FiniteMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) {U : Set X} (hU : IsOpen U) :
    (μ : Measure X) U ≤ atTop.liminf (fun n => (μs n : Measure X) U) := by
  cases isEmpty_or_nonempty X with
  | inl hX => simp [Set.eq_empty_of_isEmpty U]
  | inr hX =>
    by_cases hz : μ = 0
    · subst μ
      simp
    have hn := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      (tendsto_normalize_of_tendsto hμ hz) hU
    have heq (ν : FiniteMeasure X) : (ν : Measure X) U =
        (ν.mass : ℝ≥0∞) * (ν.normalize : Measure X) U := by
      simpa only [ENNReal.coe_mul, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using
        congrArg (fun r : NNReal => (r : ℝ≥0∞)) (ν.self_eq_mass_mul_normalize U)
    have hm : Tendsto (fun n => ((μs n).mass : ℝ≥0∞)) atTop (𝓝 (μ.mass : ℝ≥0∞)) :=
      (ENNReal.continuous_coe.tendsto μ.mass).comp hμ.mass
    rw [heq μ]
    calc
      _ ≤ (μ.mass : ℝ≥0∞) * atTop.liminf (fun n => ((μs n).normalize : Measure X) U) :=
        mul_le_mul' le_rfl hn
      _ = atTop.liminf (fun n => ((μs n).mass : ℝ≥0∞)) *
          atTop.liminf (fun n => ((μs n).normalize : Measure X) U) := by rw [hm.liminf_eq]
      _ ≤ atTop.liminf (fun n => ((μs n).mass : ℝ≥0∞) *
          ((μs n).normalize : Measure X) U) := ENNReal.le_liminf_mul
      _ = _ := by simp_rw [← heq]

end MeasureTheory.FiniteMeasure
