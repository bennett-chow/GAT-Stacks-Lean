/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeakSplittingCombinationParameters
import RicciFlow.Combinatorics.PowerPacking
import RicciFlow.Bamler.Structure.PotentialDifferenceBaseGradientEnergy
import RicciFlow.Bamler.Structure.PotentialDifferenceInnerParameters
import RicciFlow.Bamler.Structure.PotentialSeparationParameters

/-! # Uniform original-data parameters for unit-scale weak splitting -/

set_option autoImplicit false
noncomputable section
open Set

namespace RicciFlow.Bamler.Structure

/-- The power-law cardinality constant depends only on n,Y,D, uniformly
over the splitting dimension k<=n and the separation scale. -/
def potentialSplittingCardinalityThreshold (n : ℕ) (Y D : ℝ) : ℝ :=
  let A := 1 + |potentialDifferenceBaseGradientEnergyBound n Y D|
  2 * (16 * A + 1) ^ n

theorem potentialSplittingCardinalityThreshold_pos (n : ℕ) (Y D : ℝ) :
    0 < potentialSplittingCardinalityThreshold n Y D := by
  have hA : 0 < 1 + |potentialDifferenceBaseGradientEnergyBound n Y D| := by
    linarith only [abs_nonneg (potentialDifferenceBaseGradientEnergyBound n Y D)]
  exact mul_pos (by norm_num) (pow_pos (by linarith only [hA]) n)

/-- One threshold enforces every original-data input of the analytic
splitting constructor. The target accuracy is fixed using n, so neither
k nor the number of poles enters the choice. -/
def potentialSplittingSelfsimilarThreshold (n : ℕ) (Y D ε ℓ : ℝ) : ℝ :=
  let θ := min ε (1 / 2)
  let A := 1 + |potentialDifferenceBaseGradientEnergyBound n Y D|
  let η := weakSplittingErrorTolerance (n + 1) A ℓ θ
  min θ (min (potentialDifferenceSourceLargeBudgetThreshold n Y D 1 2)
    (min (potentialSeparationSelfsimilarThreshold n Y D (ℓ ^ 2))
      (min (potentialDifferenceInnerThreshold n Y D θ η)
        (potentialDifferenceSourceSmallBudgetThreshold n Y D θ θ⁻¹ η))))

theorem potentialSplittingSelfsimilarThreshold_pos (n : ℕ) (Y D : ℝ)
    {ε ℓ : ℝ} (hε : 0 < ε) (hℓ : 0 < ℓ) :
    0 < potentialSplittingSelfsimilarThreshold n Y D ε ℓ := by
  let θ := min ε (1 / 2)
  let A := 1 + |potentialDifferenceBaseGradientEnergyBound n Y D|
  let η := weakSplittingErrorTolerance (n + 1) A ℓ θ
  have hθ : θ ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_min hε (by norm_num), (min_le_right _ _).trans (by norm_num)⟩
  have hη : 0 < η := (weakSplittingErrorTolerance_spec (n + 1) A ℓ hθ).1
  exact lt_min hθ.1 (lt_min
    (potentialDifferenceSourceLargeBudgetThreshold_pos n Y D 2 (by norm_num))
    (lt_min (potentialSeparationSelfsimilarThreshold_pos n Y D (sq_pos_of_pos hℓ))
      (lt_min (potentialDifferenceInnerThreshold_spec n Y D hθ.1 hη).1
        (potentialDifferenceSourceSmallBudgetThreshold_pos n Y D θ⁻¹ hθ.1 hη))))

/-- The source power-law cardinality bound supplies the exact finite
packing threshold, uniformly in k<=n. -/
theorem ceil_packing_lt_of_potentialSplitting_cardinality
    {n k N : ℕ} (Y D : ℝ) {ℓ : ℝ} (hk : k ≤ n) (hℓ : ℓ ∈ Ioc (0 : ℝ) 1)
    (hcard : potentialSplittingCardinalityThreshold n Y D * (ℓ⁻¹) ^ k ≤ (N : ℝ)) :
    let A := 1 + |potentialDifferenceBaseGradientEnergyBound n Y D|
    Nat.ceil ((16 * A / ℓ + 1) ^ k) < N := by
  dsimp only
  let A := 1 + |potentialDifferenceBaseGradientEnergyBound n Y D|
  exact RicciFlow.Combinatorics.ceil_scaled_power_lt_of_cardinality
    (C := 16 * A) (by dsimp only [A]; positivity) hk hℓ hcard

end RicciFlow.Bamler.Structure
