/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialSplittingParameters
import RicciFlow.Bamler.Structure.AlmostStaticFluctuationParameters

/-! # Uniform weak-splitting cutoff with dimension-only pole separation

The original heat, pairing and cardinality budgets are retained. Only the
separation cutoff is replaced by the actual moving-measure fluctuation cutoff.
All numerical choices precede the geometry and the finite pole family.
-/

set_option autoImplicit false
noncomputable section
open Set

namespace RicciFlow.Bamler.Structure

def potentialSplittingDimensionOnlySelfsimilarThreshold (n : ℕ) (Y D ε ℓ : ℝ) : ℝ :=
  let θ := min ε (1 / 2)
  let A := 1 + |potentialDifferenceBaseGradientEnergyBound n Y D|
  let η := weakSplittingErrorTolerance (n + 1) A ℓ θ
  min θ (min (potentialDifferenceSourceLargeBudgetThreshold n Y D 1 2)
    (min (almostStaticFluctuationSelfsimilarThreshold n Y D (ℓ ^ 2))
      (min (potentialDifferenceInnerThreshold n Y D θ η)
        (potentialDifferenceSourceSmallBudgetThreshold n Y D θ θ⁻¹ η))))

theorem potentialSplittingDimensionOnlySelfsimilarThreshold_pos (n : ℕ) (Y D : ℝ)
    {ε ℓ : ℝ} (hε : 0 < ε) (hℓ : 0 < ℓ) :
    0 < potentialSplittingDimensionOnlySelfsimilarThreshold n Y D ε ℓ := by
  let θ := min ε (1 / 2)
  let A := 1 + |potentialDifferenceBaseGradientEnergyBound n Y D|
  let η := weakSplittingErrorTolerance (n + 1) A ℓ θ
  have hθ : θ ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_min hε (by norm_num), (min_le_right _ _).trans (by norm_num)⟩
  have hη : 0 < η := (weakSplittingErrorTolerance_spec (n + 1) A ℓ hθ).1
  exact lt_min hθ.1 (lt_min
    (potentialDifferenceSourceLargeBudgetThreshold_pos n Y D 2 (by norm_num))
    (lt_min (almostStaticFluctuationSelfsimilarThreshold_pos n Y D (sq_pos_of_pos hℓ))
      (lt_min (potentialDifferenceInnerThreshold_spec n Y D hθ.1 hη).1
        (potentialDifferenceSourceSmallBudgetThreshold_pos n Y D θ⁻¹ hθ.1 hη))))

theorem potentialSplittingDimensionOnlySelfsimilarThreshold_spec
    (n : ℕ) (Y D ε ℓ : ℝ) {δ : ℝ}
    (hδ : δ ≤ potentialSplittingDimensionOnlySelfsimilarThreshold n Y D ε ℓ) :
    let θ := min ε (1 / 2)
    let A := 1 + |potentialDifferenceBaseGradientEnergyBound n Y D|
    let η := weakSplittingErrorTolerance (n + 1) A ℓ θ
    δ ≤ θ ∧
      δ ≤ potentialDifferenceSourceLargeBudgetThreshold n Y D 1 2 ∧
      δ ≤ almostStaticFluctuationSelfsimilarThreshold n Y D (ℓ ^ 2) ∧
      δ ≤ potentialDifferenceInnerThreshold n Y D θ η ∧
      δ ≤ potentialDifferenceSourceSmallBudgetThreshold n Y D θ θ⁻¹ η := by
  simpa only [potentialSplittingDimensionOnlySelfsimilarThreshold, le_min_iff] using hδ

end RicciFlow.Bamler.Structure
