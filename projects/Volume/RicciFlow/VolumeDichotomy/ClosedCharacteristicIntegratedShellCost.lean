/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicCutoffShellCost
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Characteristic derivative cost for a family of physical slice measures -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace RicciFlow.VolumeDichotomy

/-- A bound on the time integral of the actual slice shell masses pays the
inverse-square directional derivative. The result allows nonmeasurable shell
boundaries and uses only a slice-almost-everywhere support and height bound. -/
theorem characteristic_integrated_shell_cost_le
    {M : Type*} [MeasurableSpace M] (ν : ℝ → Measure M) (T : Set ℝ) (meas : MeasurableSet T)
    (S : ℝ → Set M) (cost : ℝ → M → ℝ≥0∞) {r D B : ℝ} (hr : 0 < r) (hD : 0 ≤ D)
    (height : ∀ t ∈ T, ∀ᵐ y ∂ν t, cost t y ≠ 0 →
      y ∈ S t ∧ cost t y ≤ ENNReal.ofReal (D / r ^ 2))
    (mass : (∫⁻ t in T, ν t (S t)) ≤ ENNReal.ofReal (B * r ^ 3 * Real.sqrt r)) :
    (∫⁻ t in T, ∫⁻ y, cost t y ∂ν t) ≤ ENNReal.ofReal (D * B * r * Real.sqrt r) := by
  let C := ENNReal.ofReal (D / r ^ 2)
  have slice (t : ℝ) (ht : t ∈ T) : (∫⁻ y, cost t y ∂ν t) ≤ C * ν t (S t) := by
    let V := toMeasurable (ν t) (S t)
    calc
      _ ≤ ∫⁻ y, V.indicator (fun _ => C) y ∂ν t := by
        apply lintegral_mono_ae
        filter_upwards [height t ht] with y hy
        by_cases h : cost t y = 0
        · simp only [h,zero_le]
        · have inner := (subset_toMeasurable (ν t) (S t)) (hy h).1
          rw [indicator_of_mem (show y ∈ V from inner)]
          exact (hy h).2
      _ = C * ν t (S t) := by
        rw [lintegral_indicator_const (measurableSet_toMeasurable ..),measure_toMeasurable]
  calc
    _ ≤ ∫⁻ t in T, C * ν t (S t) := setLIntegral_mono' meas slice
    _ = C * ∫⁻ t in T, ν t (S t) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ C * ENNReal.ofReal (B * r ^ 3 * Real.sqrt r) := mul_le_mul_right mass _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (div_nonneg hD (sq_nonneg r))]
      congr 1
      field_simp [hr.ne']

end RicciFlow.VolumeDichotomy
