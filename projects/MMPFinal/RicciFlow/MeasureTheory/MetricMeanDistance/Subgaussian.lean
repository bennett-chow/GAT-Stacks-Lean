/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.MetricMeanDistance.FirstMoment
import RicciFlow.MeasureTheory.Information.SubgaussianRelativeEntropy

/-!
# Independent distance costs from row concentration

The actual mean-distance test is produced from an anchored first moment.
Its Lipschitz property permits the row concentration bound, and constant
probability domination gives a finite logarithmic cost. The conclusion
bounds the canonical extended independent distance, so no undefined real
integral can substitute for a divergent distance cost.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace MeasureTheory
/-- Row concentration and domination give a finite actual independent distance cost. -/
theorem metricMeanDistance_le_of_subgaussian_and_domination
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {α β : Measure X} [IsProbabilityMeasure α] [IsProbabilityMeasure β] {o : X}
    (hα : Integrable (fun y => dist o y) α) {c C : ℝ≥0}
    (hrow : ∀ f : X → ℝ, LipschitzWith 1 f →
      HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂α) c α)
    (hdom : β ≤ (C : ℝ≥0∞) • α) :
    metricMeanDistance β α ≤ ENNReal.ofReal
      (2 * (∫ y, dist o y ∂α) + Real.sqrt (2 * (c : ℝ) * Real.log C)) := by
  have hβ : Integrable (fun y => dist o y) β :=
    (hα.smul_measure (by simp)).mono_measure hdom
  rw [metricMeanDistance_eq_ofReal_integral_integral_of_first_moments hα hβ]
  apply ENNReal.ofReal_le_ofReal
  let F := fun x => ∫ y, dist x y ∂α
  have hs := (integrable_integral_dist_and_integral_le hα hα).2
  have hb := (hrow F (lipschitzWith_integral_dist hα)).abs_integral_sub_le_sqrt_log_of_le_smul hdom
  have hu := (le_abs_self ((∫ x, F x ∂β) - ∫ x, F x ∂α)).trans hb
  simp only [probReal_univ, one_mul] at hs
  dsimp [F] at hu
  linarith
end MeasureTheory

