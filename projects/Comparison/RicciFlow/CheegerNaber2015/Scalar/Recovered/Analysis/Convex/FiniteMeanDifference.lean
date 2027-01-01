/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Analysis.Convex.Combination
import Mathlib.Basic.Real.Basic

/-! Difference bounds for actual finite means with different active supports. -/
noncomputable section
namespace Finset

/-- A finite weighted mean preserves absolute error bounds required only at
indices with positive weight. Zero-weight coefficients are unrestricted. -/
theorem abs_sub_centerMass_le_of_pos_weights
    {ι : Type*} (s : Finset ι) {w v : ι → ℝ} {c B : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hW : 0 < ∑ i ∈ s, w i)
    (hv : ∀ i ∈ s, 0 < w i → |c - v i| ≤ B) :
    |c - s.centerMass w v| ≤ B := by
  let W := ∑ i ∈ s, w i
  have he : s.centerMass w (fun i => c - v i) = c - s.centerMass w v := by
    simp only [Finset.centerMass, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
    change W⁻¹ * (W * c) - W⁻¹ * (∑ i ∈ s, w i * v i) = c - W⁻¹ * ∑ i ∈ s, w i * v i
    rw [← mul_assoc, inv_mul_cancel₀ hW.ne', one_mul]
  rw [← he]
  change |W⁻¹ * ∑ i ∈ s, w i * (c - v i)| ≤ B
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hW.le)]
  calc
    _ ≤ W⁻¹ * ∑ i ∈ s, |w i * (c - v i)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hW.le)
    _ ≤ W⁻¹ * ∑ i ∈ s, w i * B := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hW.le)
      apply Finset.sum_le_sum
      intro i hi
      by_cases hwi : w i = 0
      · simp only [hwi, zero_mul, abs_zero, le_refl]
      · rw [abs_mul, abs_of_nonneg (hw i hi)]
        exact mul_le_mul_of_nonneg_left (hv i hi (lt_of_le_of_ne (hw i hi) (Ne.symm hwi)))
          (hw i hi)
    _ = B := by rw [← Finset.sum_mul]; exact inv_mul_cancel_left₀ hW.ne' B

/-- Two finite weighted means inherit a bound on pairwise differences of their
active coefficients. Their index sets and weights need not agree. -/
theorem abs_centerMass_sub_centerMass_le
    {ι κ : Type*} (s : Finset ι) (t : Finset κ) {w v : ι → ℝ} {a b : κ → ℝ} {B : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hW : 0 < ∑ i ∈ s, w i)
    (ha : ∀ j ∈ t, 0 ≤ a j) (hA : 0 < ∑ j ∈ t, a j)
    (hpair : ∀ i ∈ s, 0 < w i → ∀ j ∈ t, 0 < a j → |v i - b j| ≤ B) :
    |s.centerMass w v - t.centerMass a b| ≤ B := by
  rw [abs_sub_comm]
  apply abs_sub_centerMass_le_of_pos_weights s hw hW
  intro i hi hwi
  rw [abs_sub_comm]
  exact abs_sub_centerMass_le_of_pos_weights t ha hA (hpair i hi hwi)
end Finset
