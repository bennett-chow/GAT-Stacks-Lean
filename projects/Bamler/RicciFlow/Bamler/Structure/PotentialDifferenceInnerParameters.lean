/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialDifferenceSourceLargeBudget
import RicciFlow.Bamler.Structure.PotentialDifferenceSourceSmallBudget
import RicciFlow.Bamler.Structure.GradientInnerAlmostConstantParameters

/-! # A uniform threshold for actual two-pole gradient pairings -/

set_option autoImplicit false
noncomputable section

namespace RicciFlow.Bamler.Structure

/-- All pole pairs use the same threshold, fixed before their geometric data.
The target band is the symmetric backward-time band with parameter theta. -/
def potentialDifferenceInnerThreshold (n : ℕ) (Y D θ ξ : ℝ) : ℝ :=
  let A := potentialDifferenceLargeBudgetBound n Y (2 * D) 1 θ θ⁻¹
  let ρ := gradientInnerAlmostConstantThreshold n Y θ A (θ * ξ)
  min (potentialDifferenceSourceLargeBudgetThreshold n Y D θ θ⁻¹)
    (potentialDifferenceSourceSmallBudgetThreshold n Y D θ θ⁻¹ ρ)

/-- The threshold is positive and allows the original selfsimilarity
parameter to be enlarged to the scalar lemma's test tolerance. -/
theorem potentialDifferenceInnerThreshold_spec (n : ℕ) (Y D : ℝ)
    {θ ξ : ℝ} (hθ : 0 < θ) (hξ : 0 < ξ) :
    let A := potentialDifferenceLargeBudgetBound n Y (2 * D) 1 θ θ⁻¹
    let ρ := gradientInnerAlmostConstantThreshold n Y θ A (θ * ξ)
    0 < potentialDifferenceInnerThreshold n Y D θ ξ ∧
      potentialDifferenceInnerThreshold n Y D θ ξ ≤ ρ := by
  dsimp only
  let A := potentialDifferenceLargeBudgetBound n Y (2 * D) 1 θ θ⁻¹
  let ρ := gradientInnerAlmostConstantThreshold n Y θ A (θ * ξ)
  have hρ : 0 < ρ := gradientInnerAlmostConstantThreshold_pos n Y A hθ (mul_pos hθ hξ)
  have hlarge := potentialDifferenceSourceLargeBudgetThreshold_pos n Y D θ⁻¹ hθ
  have hsmall := potentialDifferenceSourceSmallBudgetThreshold_pos n Y D θ⁻¹ hθ hρ
  refine ⟨lt_min hlarge hsmall, ?_⟩
  change min _ (potentialDifferenceSourceSmallBudgetThreshold n Y D θ θ⁻¹ ρ) ≤ ρ
  apply (min_le_right _ _).trans
  apply (min_le_right _ _).trans
  exact (potentialDifferenceSmallBudgetThreshold_spec n Y (2 * D) θ⁻¹
    (by norm_num) hθ hρ).2.1.trans (min_le_left _ _)

end RicciFlow.Bamler.Structure
