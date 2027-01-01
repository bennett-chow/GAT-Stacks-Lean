/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialSeparationParameters
import RicciFlow.Bamler.Structure.PotentialDifferenceGradientFourth
import RicciFlow.Bamler.Structure.PotentialDifferenceCommonInner

/-! # Parameters for almost-static fluctuation transfer

The pole-gap cap depends only on dimension. The moment envelopes, interpolation
budget and selfsimilarity threshold depend only on the numerical source data.
The specifications retain the exact constants of the moving-measure transfer.
-/

set_option autoImplicit false
noncomputable section

namespace RicciFlow.Bamler.Structure

def almostStaticFluctuationPoleGap (n : ℕ) : ℝ :=
  min (potentialSeparationPoleGap n) (splittingWeightedComparisonGap n 0 (1 / 8))

def almostStaticFluctuationSecondMomentBound (n : ℕ) (Y D ρ : ℝ) : ℝ :=
  max 1 (32 * potentialDifferenceGradientFourthBound n Y (2 * D) (1 / 2) ρ (3 * ρ / 2) +
    4 * ρ ^ 3)

def almostStaticFluctuationComparisonBound (n : ℕ) (Y D ρ : ℝ) : ℝ :=
  max 1 (splittingWeightedComparisonBound n Y D ρ 0 (1 / 8))

def almostStaticFluctuationErrorBudget (n : ℕ) (Y D ρ : ℝ) : ℝ :=
  min ρ (ρ ^ 4 / (64 * almostStaticFluctuationComparisonBound n Y D ρ ^ 2 *
    Real.sqrt (almostStaticFluctuationSecondMomentBound n Y D ρ) *
      Real.exp (((n : ℝ) + 1) / 2)))

def almostStaticFluctuationSelfsimilarThreshold (n : ℕ) (Y D ρ : ℝ) : ℝ :=
  min (1 / 10) (min (ρ / 2)
    (min (potentialDifferenceTransferThreshold n Y (2 * D) (1 / 2) ρ (3 * ρ / 2))
      (min (splittingWeightedComparisonThreshold n Y D ρ (3 * ρ / 2) 0 (1 / 8))
        (potentialDifferenceCommonInnerThreshold n Y (2 * D) (1 / 2) (ρ / 2)
          (almostStaticFluctuationErrorBudget n Y D ρ / 4)))))

theorem almostStaticFluctuationPoleGap_spec (n : ℕ) :
    0 < almostStaticFluctuationPoleGap n ∧
      almostStaticFluctuationPoleGap n ≤ potentialSeparationPoleGap n ∧
      almostStaticFluctuationPoleGap n ≤ splittingWeightedComparisonGap n 0 (1 / 8) ∧
      almostStaticFluctuationPoleGap n ≤ 1 / 10 := by
  refine ⟨lt_min (potentialSeparationPoleGap_pos n)
    (splittingWeightedComparisonGap_spec n 0 (1 / 8)).1,
    min_le_left _ _, min_le_right _ _, ?_⟩
  exact (min_le_left _ _).trans (min_le_left _ _)

theorem almostStaticFluctuationBounds_spec (n : ℕ) (Y D ρ : ℝ) :
    1 ≤ almostStaticFluctuationSecondMomentBound n Y D ρ ∧
      32 * potentialDifferenceGradientFourthBound n Y (2 * D) (1 / 2) ρ (3 * ρ / 2) +
          4 * ρ ^ 3 ≤ almostStaticFluctuationSecondMomentBound n Y D ρ ∧
      1 ≤ almostStaticFluctuationComparisonBound n Y D ρ ∧
      splittingWeightedComparisonBound n Y D ρ 0 (1 / 8) ≤
        almostStaticFluctuationComparisonBound n Y D ρ := by
  exact ⟨le_max_left _ _, le_max_right _ _, le_max_left _ _, le_max_right _ _⟩

theorem almostStaticFluctuationErrorBudget_spec (n : ℕ) (Y D : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    0 < almostStaticFluctuationErrorBudget n Y D ρ ∧
      almostStaticFluctuationErrorBudget n Y D ρ ≤ ρ ∧
      almostStaticFluctuationComparisonBound n Y D ρ *
          Real.sqrt (almostStaticFluctuationErrorBudget n Y D ρ) *
          Real.sqrt (Real.sqrt (almostStaticFluctuationSecondMomentBound n Y D ρ) *
            Real.sqrt (Real.exp ((n : ℝ) + 1))) ≤ ρ ^ 2 / 8 := by
  let B := almostStaticFluctuationSecondMomentBound n Y D ρ
  let C := almostStaticFluctuationComparisonBound n Y D ρ
  let η := almostStaticFluctuationErrorBudget n Y D ρ
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one
    (almostStaticFluctuationBounds_spec n Y D ρ).1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one
    (almostStaticFluctuationBounds_spec n Y D ρ).2.2.1
  have hden : 0 < 64 * C ^ 2 * Real.sqrt B * Real.exp (((n : ℝ) + 1) / 2) := by
    positivity
  have hη : 0 < η := lt_min hρ (div_pos (pow_pos hρ 4) hden)
  refine ⟨hη, min_le_left _ _, ?_⟩
  have hcap : η ≤ ρ ^ 4 /
      (64 * C ^ 2 * Real.sqrt B * Real.exp (((n : ℝ) + 1) / 2)) := min_le_right _ _
  have hmul := (le_div_iff₀ hden).mp hcap
  have hroot : 0 ≤ Real.sqrt B * Real.sqrt (Real.exp ((n : ℝ) + 1)) := by positivity
  have hsquare : (C * Real.sqrt η *
      Real.sqrt (Real.sqrt B * Real.sqrt (Real.exp ((n : ℝ) + 1)))) ^ 2 =
      C ^ 2 * η * Real.sqrt B * Real.exp (((n : ℝ) + 1) / 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hη.le, Real.sq_sqrt hroot, ← Real.exp_half]
    ring
  have hsq : (C * Real.sqrt η *
      Real.sqrt (Real.sqrt B * Real.sqrt (Real.exp ((n : ℝ) + 1)))) ^ 2 ≤
      (ρ ^ 2 / 8) ^ 2 := by
    rw [hsquare]
    nlinarith only [hmul]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq

theorem almostStaticFluctuationTransferBudget_spec (n : ℕ) (Y D : ℝ)
    {ρ A B G : ℝ} (hρ : 0 < ρ)
    (hA : A ≤ almostStaticFluctuationErrorBudget n Y D ρ)
    (hB : B ≤ almostStaticFluctuationSecondMomentBound n Y D ρ)
    (hG : G ≤ Real.exp ((n : ℝ) + 1)) :
    almostStaticFluctuationComparisonBound n Y D ρ * Real.sqrt A *
      Real.sqrt (Real.sqrt B * Real.sqrt G) ≤ ρ ^ 2 / 8 := by
  have hC : 0 ≤ almostStaticFluctuationComparisonBound n Y D ρ :=
    zero_le_one.trans (almostStaticFluctuationBounds_spec n Y D ρ).2.2.1
  apply le_trans _ (almostStaticFluctuationErrorBudget_spec n Y D hρ).2.2
  gcongr

theorem almostStaticFluctuationSelfsimilarThreshold_pos (n : ℕ) (Y D : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    0 < almostStaticFluctuationSelfsimilarThreshold n Y D ρ := by
  have hη := (almostStaticFluctuationErrorBudget_spec n Y D hρ).1
  exact lt_min (by norm_num) (lt_min (half_pos hρ)
    (lt_min (potentialDifferenceTransferThreshold_pos n Y (2 * D) (3 * ρ / 2)
      (by norm_num) hρ)
      (lt_min (splittingWeightedComparisonThreshold_pos n Y D (3 * ρ / 2) 0 (1 / 8) hρ)
        (potentialDifferenceCommonInnerThreshold_spec n Y (2 * D) (by norm_num)
          (half_pos hρ) (div_pos hη (by norm_num))).1)))

theorem almostStaticFluctuationSelfsimilarThreshold_spec (n : ℕ) (Y D : ℝ)
    {ρ δ : ℝ} (hδ : δ ≤ almostStaticFluctuationSelfsimilarThreshold n Y D ρ) :
    δ ≤ 1 / 10 ∧ δ ≤ ρ / 2 ∧
      δ ≤ potentialDifferenceTransferThreshold n Y (2 * D) (1 / 2) ρ (3 * ρ / 2) ∧
      δ ≤ splittingWeightedComparisonThreshold n Y D ρ (3 * ρ / 2) 0 (1 / 8) ∧
      δ ≤ potentialDifferenceCommonInnerThreshold n Y (2 * D) (1 / 2) (ρ / 2)
        (almostStaticFluctuationErrorBudget n Y D ρ / 4) := by
  have h₁ := hδ.trans (min_le_right _ _)
  have h₂ := h₁.trans (min_le_right _ _)
  have h₃ := h₂.trans (min_le_right _ _)
  exact ⟨hδ.trans (min_le_left _ _), h₁.trans (min_le_left _ _),
    h₂.trans (min_le_left _ _), h₃.trans (min_le_left _ _), h₃.trans (min_le_right _ _)⟩

end RicciFlow.Bamler.Structure
