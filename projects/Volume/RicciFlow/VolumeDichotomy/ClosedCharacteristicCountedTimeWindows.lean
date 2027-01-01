/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Retaining the temporal extent of a single finite parabolic cover

The cover is fixed before the slice is sampled. Each center contributes only
on its own time window of length2r², so time integration keeps the r² gain.
-/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace RicciFlow.VolumeDichotomy

/-- A finite parabolic cover with per-ball slice cost B contributes at most
its cardinality times B times2r² to an ordinary time-band integral. No
measurability of the bounded packing supremum is needed. -/
theorem time_integrated_counted_parabolic_windows_le
    {ι : Type*} [Fintype ι] (centers : ι → ℝ) (r B : ℝ)
    (T : Set ℝ) (meas : MeasurableSet T) (m : ℝ → ℝ≥0∞)
    (bound : ∀ t ∈ T, m t ≤ ∑ j,
      (Icc (centers j - r ^ 2) (centers j + r ^ 2)).indicator
        (fun _ => ENNReal.ofReal B) t) :
    (∫⁻ t in T, m t) ≤ (Fintype.card ι : ℝ≥0∞) *
      (ENNReal.ofReal B * ENNReal.ofReal (2 * r ^ 2)) := by
  classical
  let W (j : ι) := Icc (centers j - r ^ 2) (centers j + r ^ 2)
  have each (j : ι) : (∫⁻ t, (W j).indicator (fun _ => ENNReal.ofReal B) t) =
      ENNReal.ofReal B * ENNReal.ofReal (2 * r ^ 2) := by
    rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
    congr 2
    ring
  calc
    (∫⁻ t in T, m t) ≤ ∫⁻ t in T, ∑ j, (W j).indicator (fun _ => ENNReal.ofReal B) t := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem meas] with t ht
      exact bound t ht
    _ ≤ ∫⁻ t, ∑ j, (W j).indicator (fun _ => ENNReal.ofReal B) t :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
      rw [lintegral_finsetSum]
      · simp only [each, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      · intro j _
        exact measurable_const.indicator measurableSet_Icc

/-- In dimension four a single parabolic cover of size A r^(-5/2)
with per-ball slice volume D r⁴ has spacetime cost2 A D r³ sqrt(r).
The cover precedes the time sample, so its temporal factor is retained. -/
theorem time_integrated_counted_parabolic_windows_power_le
    {ι : Type*} [Fintype ι] (centers : ι → ℝ) {r A D : ℝ}
    (hr : 0 < r) (hD : 0 ≤ D)
    (count : (Fintype.card ι : ℝ) ≤ A * r ^ (-5 / 2 : ℝ))
    (T : Set ℝ) (meas : MeasurableSet T) (m : ℝ → ℝ≥0∞)
    (bound : ∀ t ∈ T, m t ≤ ∑ j,
      (Icc (centers j - r ^ 2) (centers j + r ^ 2)).indicator
        (fun _ => ENNReal.ofReal (D * r ^ 4)) t) :
    (∫⁻ t in T, m t) ≤ ENNReal.ofReal (2 * A * D * r ^ 3 * Real.sqrt r) := by
  refine (time_integrated_counted_parabolic_windows_le centers r (D * r ^ 4)
    T meas m bound).trans ?_
  have nonneg : 0 ≤ (Fintype.card ι : ℝ) * (D * r ^ 4) := by positivity
  rw [← mul_assoc, ← ENNReal.ofReal_natCast (Fintype.card ι),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul nonneg]
  apply ENNReal.ofReal_le_ofReal
  have powers : r ^ (-5 / 2 : ℝ) * r ^ (4 : ℕ) = r * Real.sqrt r := by
    rw [← Real.rpow_natCast r 4, ← Real.rpow_add hr, Real.sqrt_eq_rpow,
      show (-5 / 2 : ℝ) + (4 : ℕ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hr, Real.rpow_one]
  calc
    (Fintype.card ι : ℝ) * (D * r ^ 4) * (2 * r ^ 2) ≤
        (A * r ^ (-5 / 2 : ℝ)) * (D * r ^ 4) * (2 * r ^ 2) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right count (by positivity)) (by positivity)
    _ = 2 * A * D * (r ^ (-5 / 2 : ℝ) * r ^ (4 : ℕ)) * r ^ 2 := by ring
    _ = 2 * A * D * r ^ 3 * Real.sqrt r := by rw [powers]; ring

end RicciFlow.VolumeDichotomy
