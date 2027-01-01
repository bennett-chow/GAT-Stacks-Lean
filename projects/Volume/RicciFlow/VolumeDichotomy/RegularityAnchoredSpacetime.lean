/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityAnchoredPoincare
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Finite time-integrated energy from a fixed spatial anchor -/
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal
namespace RicciFlow.VolumeDichotomy

/-- An anchored norm estimate transfers finite squared energy across time.
The anchor factor is positive and all coefficients are fixed before time. -/
theorem anchored_squared_energy_lt_top {T : Type*} [MeasurableSpace T]
    (τ : Measure T) [IsFiniteMeasure τ] (U V : T → ℝ≥0∞)
    {a m c b : ℝ≥0∞} (ha : a ≠ ⊤) (hm : m ≠ ⊤)
    (hc : c ≠ ⊤) (hc₀ : c ≠ 0) (hb : b ≠ ⊤)
    (h : ∀ t, U t * c ≤ (a * V t + m * c) * (c + b))
    (hV : (∫⁻ t, V t ^ 2 ∂τ) < ⊤) :
    (∫⁻ t, U t ^ 2 ∂τ) < ⊤ := by
  let A := 4 * a ^ 2 * (c + b) ^ 2
  let B := 4 * (m * c) ^ 2 * (c + b) ^ 2
  have hA : A ≠ ⊤ := by finiteness
  have hB : B ≠ ⊤ := by finiteness
  have hpoint (t : T) : c ^ 2 * U t ^ 2 ≤ A * V t ^ 2 + B := by
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ≥0∞) ≤ U t * c) (h t) 2
    have hadd : (a * V t + m * c) ^ 2 ≤
        4 * ((a * V t) ^ 2 + (m * c) ^ 2) := by
      have hh := ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow
        (p := (2 : ℝ)) (a * V t) (m * c) (by norm_num)
      norm_num only [ENNReal.rpow_two, show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num] at hh
      exact hh
    calc
      c ^ 2 * U t ^ 2 = (U t * c) ^ 2 := by ring
      _ ≤ ((a * V t + m * c) * (c + b)) ^ 2 := hsq
      _ = (a * V t + m * c) ^ 2 * (c + b) ^ 2 := mul_pow _ _ _
      _ ≤ (4 * ((a * V t) ^ 2 + (m * c) ^ 2)) * (c + b) ^ 2 := by gcongr
      _ = A * V t ^ 2 + B := by dsimp [A, B]; ring
  have hfin : (∫⁻ t, c ^ 2 * U t ^ 2 ∂τ) < ⊤ := by
    apply lt_of_le_of_lt (lintegral_mono hpoint)
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul' A _ hA,
      lintegral_const]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top hA.lt_top hV,
        ENNReal.mul_lt_top hB.lt_top (measure_lt_top τ univ)⟩
  rw [lintegral_const_mul' (c ^ 2) _ (by finiteness)] at hfin
  by_contra hh
  have ht : (∫⁻ t, U t ^ 2 ∂τ) = ⊤ := top_unique (not_lt.mp hh)
  rw [ht, ENNReal.mul_top (pow_ne_zero 2 hc₀)] at hfin
  exact hfin.false

end RicciFlow.VolumeDichotomy
