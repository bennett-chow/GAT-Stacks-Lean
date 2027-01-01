/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeakSplittingCombinationParameters
import RicciFlow.Bamler.Structure.PotentialDifferenceCommonBaseEnergy
import RicciFlow.Bamler.Structure.PotentialSeparationCommonParameters
import RicciFlow.Combinatorics.PowerPacking

/-! # Uniform almost-splitting parameters for common-time transport -/

set_option autoImplicit false
noncomputable section
open Set

namespace RicciFlow.Bamler.Structure

/-- The cardinality coefficient is independent of the scale, target
accuracy, number of poles and k<=n. The transport parameter beta=1/2
permits the full common-time interval [T-2,T]. -/
def potentialCommonSplittingCardinalityThreshold (n : ℕ) (Y D : ℝ) : ℝ :=
  let A := 1 + |1 + 2 * potentialDifferenceLargeBudgetBound n Y D (1 / 2) 1 2|
  2 * (16 * A + 1) ^ n

theorem potentialCommonSplittingCardinalityThreshold_pos (n : ℕ) (Y D : ℝ) :
    0 < potentialCommonSplittingCardinalityThreshold n Y D := by
  unfold potentialCommonSplittingCardinalityThreshold
  positivity

/-- The common-time weak constructor uses one input threshold chosen
before the poles, their number, and the splitting dimension k<=n. -/
def potentialCommonSplittingSelfsimilarThreshold (n : ℕ) (Y D ε ℓ : ℝ) : ℝ :=
  let θ := min ε (1 / 2)
  let A := 1 + |1 + 2 * potentialDifferenceLargeBudgetBound n Y D (1 / 2) 1 2|
  let η := weakSplittingErrorTolerance (n + 1) A ℓ θ
  min θ (min (potentialDifferenceHessianThreshold n Y D (1 / 2) 1 2 1)
    (min (potentialSeparationCommonThreshold n Y D (1 / 2) (ℓ ^ 2))
      (min (potentialDifferenceCommonInnerThreshold n Y D (1 / 2) θ η)
        (potentialDifferenceSmallBudgetThreshold n Y D (1 / 2) θ θ⁻¹ η))))

theorem potentialCommonSplittingSelfsimilarThreshold_pos (n : ℕ) (Y D : ℝ)
    {ε ℓ : ℝ} (hε : 0 < ε) (hℓ : 0 < ℓ) :
    0 < potentialCommonSplittingSelfsimilarThreshold n Y D ε ℓ := by
  let θ := min ε (1 / 2)
  let A := 1 + |1 + 2 * potentialDifferenceLargeBudgetBound n Y D (1 / 2) 1 2|
  let η := weakSplittingErrorTolerance (n + 1) A ℓ θ
  have hθ : θ ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_min hε (by norm_num), (min_le_right _ _).trans (by norm_num)⟩
  have hη : 0 < η := (weakSplittingErrorTolerance_spec (n + 1) A ℓ hθ).1
  exact lt_min hθ.1 (lt_min
    (potentialDifferenceHessianThreshold_spec n Y D 2 (by norm_num) (by norm_num)
      (by norm_num)).1
    (lt_min (potentialSeparationCommonThreshold_pos n Y D (by norm_num) (sq_pos_of_pos hℓ))
      (lt_min (potentialDifferenceCommonInnerThreshold_spec n Y D
        (by norm_num) hθ.1 hη).1
        (potentialDifferenceSmallBudgetThreshold_spec n Y D θ⁻¹
          (by norm_num) hθ.1 hη).1)))

end RicciFlow.Bamler.Structure
