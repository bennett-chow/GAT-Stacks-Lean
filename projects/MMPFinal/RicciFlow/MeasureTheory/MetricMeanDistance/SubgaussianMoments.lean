/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Moments.SubgaussianSecondMoment
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Anchored moments for dominated rows

Concentration of all centered Lipschitz tests supplies the distance test's
L2 domain and second-moment bound. Finite constant domination transfers
both to the actual outer measure. No prior first-moment hypothesis or
probability assumption on the outer measure is needed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace MeasureTheory
/-- Row concentration and domination give an anchored second moment for the actual outer measure. -/
theorem memLp_dist_and_integral_sq_le_of_subgaussian_and_domination
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {α β : Measure X} [IsProbabilityMeasure α] {o : X} {c C : ℝ≥0}
    (hrow : ∀ f : X → ℝ, LipschitzWith 1 f →
      HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂α) c α)
    (hdom : β ≤ (C : ℝ≥0∞) • α) :
    MemLp (fun x => dist o x) 2 β ∧
      (∫ x, dist o x ^ 2 ∂β) ≤ (C : ℝ) *
        ((∫ x, dist o x ∂α) ^ 2 + 4 * Real.exp ((c : ℝ) / 2)) := by
  obtain ⟨hα, hb⟩ :=
    (hrow (fun x => dist o x) (LipschitzWith.dist_right o)).memLp_and_integral_sq_le_of_centered
  have hscaled : MemLp (fun x => dist o x) 2 ((C : ℝ≥0∞) • α) :=
    hα.smul_measure (by simp)
  refine ⟨hscaled.mono_measure hdom, ?_⟩
  have hi := integral_mono_measure hdom (Filter.Eventually.of_forall fun x => sq_nonneg (dist o x))
    hscaled.integrable_sq
  rw [integral_smul_measure] at hi
  simp only [ENNReal.coe_toReal, smul_eq_mul] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left hb C.coe_nonneg)
end MeasureTheory
