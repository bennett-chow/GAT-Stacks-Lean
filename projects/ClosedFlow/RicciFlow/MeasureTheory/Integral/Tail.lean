/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Real tail probabilities and integrability

For a finite measure, the actual tail masses detect integrability of a
nonnegative measurable real function through the nonnegative layer-cake formula.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped Topology

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- Markov inequality for real tail masses of a nonnegative integrable function. -/
theorem measureReal_gt_le_integral_div {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x) {r : ℝ} (hr : 0 < r) :
    μ.real {x | r < f x} ≤ (∫ x, f x ∂μ) / r := by
  apply (le_div_iff₀ hr).2
  calc
    μ.real {x | r < f x} * r ≤ μ.real {x | r ≤ f x} * r :=
      mul_le_mul_of_nonneg_right (measureReal_mono (fun x (h : r < f x) => h.le)) hr.le
    _ ≤ ∫ x, f x ∂μ := by
      simpa only [mul_comm] using
        mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hn) hf r

/-- Real tail masses are measurable in the threshold, by antitonicity. -/
theorem measurable_measureReal_gt (μ : Measure α) (f : α → ℝ) :
    Measurable (fun r : ℝ => μ.real {x | r < f x}) :=
  Measurable.ennreal_toReal <| Antitone.measurable
    (fun _ _ hst => measure_mono (fun _ h => lt_of_le_of_lt hst h))

/-- An integrable tail-mass function proves integrability of a nonnegative measurable function. -/
theorem integrable_of_integrable_measureReal_gt {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (ht : IntegrableOn (fun r : ℝ => μ.real {x | r < f x}) (Ioi 0)) :
    Integrable f μ := by
  refine ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall hn)).2 ?_⟩
  rw [lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall hn) hf.aemeasurable]
  have heq : (fun r : ℝ => ENNReal.ofReal (μ.real {x | r < f x})) =
      (fun r : ℝ => μ {x | r < f x}) := by
    funext r
    exact ENNReal.ofReal_toReal (measure_ne_top μ _)
  rw [← heq]
  exact ht.lintegral_lt_top

end MeasureTheory
