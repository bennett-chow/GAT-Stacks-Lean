/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The quantitative spacetime cutoff cost at a radius shell

A genuine spacetime shell of volume order δ²sqrtδ pays the temporal δ⁻²
cutoff derivative. A slice estimate of order δsqrtδ does not supply this input.
-/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace RicciFlow.VolumeDichotomy

/-- The true nonnegative directional cost is of order sqrtδ if its support
has ordinary spacetime volume of order δ²sqrtδ and its height is at most C/δ².
All geometric support and volume inputs are explicit. -/
theorem characteristic_cutoff_shell_cost_le
    {X : Type*} [MeasurableSpace X] (ω : Measure X) (S : Set X)
    (meas : MeasurableSet S) (cost : X → ℝ≥0∞) {δ C V : ℝ}
    (pos : 0 < δ) (hC : 0 ≤ C)
    (off : ∀ x ∉ S, cost x = 0)
    (height : ∀ x ∈ S, cost x ≤ ENNReal.ofReal (C / δ ^ 2))
    (shell : ω S ≤ ENNReal.ofReal (V * δ ^ 2 * Real.sqrt δ)) :
    (∫⁻ x, cost x ∂ω) ≤ ENNReal.ofReal (C * V * Real.sqrt δ) := by
  have hc : 0 ≤ C / δ ^ 2 := div_nonneg hC (sq_nonneg _)
  calc
    (∫⁻ x, cost x ∂ω) ≤ ∫⁻ x, S.indicator (fun _ => ENNReal.ofReal (C / δ ^ 2)) x ∂ω := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ S
      · simpa only [indicator_of_mem hx] using height x hx
      · simp only [off x hx, indicator_of_notMem hx, le_refl]
    _ = ENNReal.ofReal (C / δ ^ 2) * ω S := by rw [lintegral_indicator_const meas]
    _ ≤ ENNReal.ofReal (C / δ ^ 2) * ENNReal.ofReal (V * δ ^ 2 * Real.sqrt δ) :=
      mul_le_mul_right shell _
    _ = ENNReal.ofReal (C * V * Real.sqrt δ) := by
      rw [← ENNReal.ofReal_mul hc]
      congr 1
      field_simp [pos.ne']

end RicciFlow.VolumeDichotomy
