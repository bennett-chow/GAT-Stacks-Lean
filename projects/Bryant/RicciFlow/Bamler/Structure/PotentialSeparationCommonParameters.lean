/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialSeparationParameters
import RicciFlow.Bamler.Structure.PotentialDifferenceCommonInner

/-! # Potential separation thresholds for actual common-time transport

The common transport distance is D, so the historical weighted constants
are evaluated at D/2. Pairing estimates retain their positive transport parameter beta.
The covering application uses beta=1/2, and the original mixed-time
interface uses beta=1. No monotonicity of chosen thresholds is used.
-/

set_option autoImplicit false
noncomputable section

namespace RicciFlow.Bamler.Structure

/-- One threshold supplies weighted comparison, common-time pairing
fluctuation, and the scalar defects needed for the separation argument. -/
def potentialSeparationCommonThreshold (n : ℕ) (Y D β ρ : ℝ) : ℝ :=
  let Z := 2 * ((n : ℝ) + 1 + Real.log 8)
  let M := Real.exp Z * splittingWeightedComparisonBound n Y (D / 2) ρ (-1) 0
  let ξ := ρ ^ 2 / (128 * (1 + M))
  let ε := min (ρ / 2) (ρ / (32 * (1 + M)))
  min (splittingWeightedComparisonThreshold n Y (D / 2) ρ (2 * ρ) (-1) 0)
    (min (potentialDifferenceCommonInnerThreshold n Y D β (ρ / 2) ξ)
      (weightedScalarTraceSolitonThreshold n Y ε))

theorem potentialSeparationCommonThreshold_pos (n : ℕ) (Y D : ℝ)
    {β ρ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) : 0 < potentialSeparationCommonThreshold n Y D β ρ := by
  let Z := 2 * ((n : ℝ) + 1 + Real.log 8)
  let M := Real.exp Z * splittingWeightedComparisonBound n Y (D / 2) ρ (-1) 0
  let ξ := ρ ^ 2 / (128 * (1 + M))
  let ε := min (ρ / 2) (ρ / (32 * (1 + M)))
  have hM : 0 < M := mul_pos (Real.exp_pos _) (splittingWeightedComparisonBound_pos _ _ _ _ _ _)
  have hξ : 0 < ξ := by dsimp only [ξ]; positivity
  have hε : 0 < ε := by dsimp only [ε]; positivity
  exact lt_min (splittingWeightedComparisonThreshold_pos n Y (D / 2) (2 * ρ) (-1) 0 hρ)
    (lt_min (potentialDifferenceCommonInnerThreshold_spec n Y D
      hβ (by positivity) hξ).1 (weightedScalarTraceSolitonThreshold_pos n Y hε))

/-- The three component thresholds and the two numerical error budgets.
The scalar arithmetic is reused from the earlier separation parameters
at transport parameter D/2; no geometric hypothesis is transferred. -/
theorem potentialSeparationCommonThreshold_spec (n : ℕ) (Y D β : ℝ) {ρ δ : ℝ}
    (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1) (hδ : δ ≤ potentialSeparationCommonThreshold n Y D β ρ) :
    let Z := 2 * ((n : ℝ) + 1 + Real.log 8)
    let M := Real.exp Z * splittingWeightedComparisonBound n Y (D / 2) ρ (-1) 0
    let ξ := ρ ^ 2 / (128 * (1 + M))
    let ε := min (ρ / 2) (ρ / (32 * (1 + M)))
    0 < ξ ∧ ε ∈ Set.Ioo (0 : ℝ) 1 ∧ ε ≤ ρ / 2 ∧
      δ ≤ splittingWeightedComparisonThreshold n Y (D / 2) ρ (2 * ρ) (-1) 0 ∧
      δ ≤ potentialDifferenceCommonInnerThreshold n Y D β (ρ / 2) ξ ∧
      δ ≤ weightedScalarTraceSolitonThreshold n Y ε ∧
      (1 + M) * ε + (4 * M / ρ) * ξ ≤ ρ / 16 ∧ 4 * ξ ≤ ρ := by
  obtain ⟨hξ, hε, hερ, _, _, _, hb, hf⟩ :=
    potentialSeparationSelfsimilarThreshold_spec n Y (D / 2) hρ
      (potentialSeparationSelfsimilarThreshold_pos n Y (D / 2) hρ.1).le
  exact ⟨hξ, hε, hερ, hδ.trans (min_le_left _ _),
    (hδ.trans (min_le_right _ _)).trans (min_le_left _ _),
    (hδ.trans (min_le_right _ _)).trans (min_le_right _ _), hb, hf⟩

/-- The original mixed-time threshold suffices for the common-time
construction at beta=1 and distance 2D. This is a direct comparison
of the explicit minima, not an assumed monotonicity of chosen constants. -/
theorem potentialSeparationSelfsimilarThreshold_le_common (n : ℕ) (Y D ρ : ℝ) :
    potentialSeparationSelfsimilarThreshold n Y D ρ ≤
      potentialSeparationCommonThreshold n Y (2 * D) 1 ρ := by
  unfold potentialSeparationSelfsimilarThreshold potentialSeparationCommonThreshold
  rw [show 2 * D / 2 = D by ring]
  apply min_le_min le_rfl
  apply min_le_min _ le_rfl
  unfold potentialDifferenceInnerThreshold potentialDifferenceCommonInnerThreshold
    potentialDifferenceSourceLargeBudgetThreshold potentialDifferenceSourceSmallBudgetThreshold
  exact le_min ((min_le_left _ _).trans (min_le_right _ _))
    ((min_le_right _ _).trans (min_le_right _ _))

end RicciFlow.Bamler.Structure
