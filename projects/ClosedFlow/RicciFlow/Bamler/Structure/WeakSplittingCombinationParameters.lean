/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.InnerProductSpace.BoundedOrthonormalFamily

/-! # Uniform finite-combination budgets for all splitting dimensions -/

set_option autoImplicit false
noncomputable section
open Set

namespace RicciFlow.Bamler.Structure

/-- An absolute coefficient-sum bound that works simultaneously for all
selected families producing k+1 coordinates with k<n. -/
def weakSplittingCoefficientSumBound (n : ℕ) (A ℓ : ℝ) : ℝ :=
  ((Nat.ceil ((16 * A / ℓ + 1) ^ n) + 1 : ℕ) : ℝ) *
    InnerProductSpace.orthonormalCoefficientBound A ℓ n

theorem weakSplittingCoefficientSumBound_nonneg (n : ℕ) (A ℓ : ℝ) :
    0 ≤ weakSplittingCoefficientSumBound n A ℓ :=
  mul_nonneg (Nat.cast_nonneg _) (InnerProductSpace.orthonormalCoefficientBound_nonneg A ℓ n)

/-- Both the selected subfamily size and the coefficient bound are
controlled before the splitting dimension k<n is chosen. -/
theorem selected_coefficient_sum_bound_le {n k : ℕ} {A ℓ : ℝ}
    (hk : k < n) (hA : 0 < A) (hℓ : 0 < ℓ) :
    ((Nat.ceil ((16 * A / ℓ + 1) ^ k) + 1 : ℕ) : ℝ) *
      InnerProductSpace.orthonormalCoefficientBound A ℓ (k + 1) ≤
        weakSplittingCoefficientSumBound n A ℓ := by
  have hbase : 1 ≤ 16 * A / ℓ + 1 := by
    have hh : 0 ≤ 16 * A / ℓ := div_nonneg (mul_nonneg (by norm_num) hA.le) hℓ.le
    linarith only [hh]
  have hsize : ((Nat.ceil ((16 * A / ℓ + 1) ^ k) + 1 : ℕ) : ℝ) ≤
      ((Nat.ceil ((16 * A / ℓ + 1) ^ n) + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right
      (Nat.ceil_mono (pow_le_pow_right₀ hbase hk.le)) 1
  exact mul_le_mul hsize
    (InnerProductSpace.orthonormalCoefficientBound_mono A ℓ (Nat.succ_le_of_lt hk))
    (InnerProductSpace.orthonormalCoefficientBound_nonneg A ℓ (k + 1)) (Nat.cast_nonneg _)

/-- One target accuracy for both heat and Gram errors, independent of k
and of the number of original functions. -/
def weakSplittingErrorTolerance (n : ℕ) (A ℓ ε : ℝ) : ℝ :=
  let C := weakSplittingCoefficientSumBound n A ℓ
  ε / (1 + C + C ^ 2 * (1 + (ε⁻¹ - ε)))

/-- The chosen accuracy is positive and satisfies both finite-combination
budgets, including the exact base-mean calibration factor. -/
theorem weakSplittingErrorTolerance_spec (n : ℕ) (A ℓ : ℝ) {ε : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) :
    let C := weakSplittingCoefficientSumBound n A ℓ
    let η := weakSplittingErrorTolerance n A ℓ ε
    0 < η ∧ C * η ≤ ε ∧ C ^ 2 * (1 + (ε⁻¹ - ε)) * η ≤ ε := by
  dsimp only
  let C := weakSplittingCoefficientSumBound n A ℓ
  let F := 1 + (ε⁻¹ - ε)
  let den := 1 + C + C ^ 2 * F
  have hC : 0 ≤ C := weakSplittingCoefficientSumBound_nonneg n A ℓ
  have hF : 0 ≤ F := by
    have hi := (one_le_inv₀ hε.1).mpr hε.2
    dsimp only [F]
    linarith only [hi, hε.2]
  have hCF : 0 ≤ C ^ 2 * F := mul_nonneg (sq_nonneg C) hF
  have hden : 0 < den := by dsimp only [den]; linarith only [hC, hCF]
  have hη : 0 < ε / den := div_pos hε.1 hden
  have he : den * (ε / den) = ε := mul_div_cancel₀ ε hden.ne'
  refine ⟨hη, ?_, ?_⟩
  · calc
      C * (ε / den) ≤ den * (ε / den) :=
        mul_le_mul_of_nonneg_right (by dsimp only [den]; linarith only [hCF]) hη.le
      _ = ε := he
  · calc
      (C ^ 2 * F) * (ε / den) ≤ den * (ε / den) :=
        mul_le_mul_of_nonneg_right (by dsimp only [den]; linarith only [hC]) hη.le
      _ = ε := he

end RicciFlow.Bamler.Structure
