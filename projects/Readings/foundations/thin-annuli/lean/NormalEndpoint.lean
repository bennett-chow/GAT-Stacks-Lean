/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # Length and area in an embedded normal strip -/

noncomputable section
open Real Set MeasureTheory
open scoped ENNReal NNReal

namespace RicciFlow.Geometry.NormalEndpoint

/-- In normal coordinates, the squared speed of (s,t) is j² s'² + t'². -/
def speedSq (j ds dt : ℝ) : ℝ := (j * ds)^2 + dt^2

-- BEGIN READER foot_derivative_bound
theorem foot_derivative_bound {j c ds dt : ℝ} (hc : 0 < c) (hj : c ≤ j)
    (hunit : speedSq j ds dt ≤ 1) : |ds| ≤ 1 / c := by
  have hp : 0 < j := lt_of_lt_of_le hc hj
  have hsq : (j * ds)^2 ≤ 1 := by
    unfold speedSq at hunit
    linarith [sq_nonneg dt]
  have hab : |j * ds| ≤ 1 := by
    rw [← sq_abs] at hsq
    nlinarith [abs_nonneg (j * ds)]
  rw [abs_mul, abs_of_pos hp] at hab
  apply (le_div_iff₀ hc).2
  calc
    |ds| * c ≤ |ds| * j := mul_le_mul_of_nonneg_left hj (abs_nonneg _)
    _ ≤ 1 := by simpa [mul_comm] using hab
-- END READER foot_derivative_bound

-- BEGIN READER footprint_length
theorem footprint_length {K : ℝ≥0} {p : ℝ → ℝ} {B : Set ℝ}
    (hp : LipschitzOnWith K p B) :
    volume (p '' B) ≤ (K : ℝ≥0∞) * volume B := by
  simpa using hp.hausdorffMeasure_image_le (d := (1 : ℝ)) zero_le_one
-- END READER footprint_length

-- BEGIN READER full_strip_area
theorem full_strip_area {c d : ℝ} (hd : 0 ≤ d) {A : Set ℝ}
    (hA : MeasurableSet A) (hfinite : volume A ≠ ⊤) (j : ℝ → ℝ → ℝ)
    (hj : ∀ s ∈ A, ∀ t ∈ Icc 0 d, c ≤ j s t)
    (hrows : ∀ s ∈ A, IntervalIntegrable (j s) volume 0 d)
    (hstrip : IntegrableOn (fun s => ∫ t in 0..d, j s t) A) :
    c * d * (volume A).toReal ≤ ∫ s in A, ∫ t in 0..d, j s t := by
  have row : ∀ s ∈ A, c*d ≤ ∫ t in 0..d, j s t := by
    intro s hs
    calc
      c*d = ∫ _t in (0:ℝ)..d, c := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
      _ ≤ _ := intervalIntegral.integral_mono_on hd intervalIntegrable_const
        (hrows s hs) (fun t ht => hj s hs t ht)
  have hconst : IntegrableOn (fun _ : ℝ => c*d) A :=
    integrableOn_const hfinite
  calc
    c*d*(volume A).toReal = ∫ _s in A, c*d := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
      rfl
    _ ≤ _ := setIntegral_mono_on hconst hstrip hA row
-- END READER full_strip_area

end RicciFlow.Geometry.NormalEndpoint
