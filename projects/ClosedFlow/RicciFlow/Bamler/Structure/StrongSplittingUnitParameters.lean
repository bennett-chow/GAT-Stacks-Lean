/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingParameters

/-! # Uniform scalar budgets for the unit-scale strong-splitting construction -/

set_option autoImplicit false
noncomputable section

namespace RicciFlow.Bamler.Structure

/-- For the expanded analytic band of length 2/epsilon-epsilon, choose
the truncation scale and input tolerance using only the universal cutoff
constant and target tolerance. The second-moment budget is fixed before
the input error is chosen. -/
theorem exists_unit_strong_splitting_scale_and_budget {C ε : ℝ}
    (hC : 0 ≤ C) (hε : 0 < ε) (hεhalf : ε < 1 / 2) :
    let L := 2 / ε - ε
    let B := (4 / ε) * (L + 1) + L
    ∃ Z : ℝ, 1 ≤ Z ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ ε / 2 ∧ δ₀ ≤ 1 / 2 ∧
      ∀ δ : ℝ, δ ≤ δ₀ →
        let η := 4 * Z * δ + (4 * C + 2) * (δ + (4 / Z ^ 2) * B)
        δ + 2 * Real.sqrt η * Real.sqrt (L + δ) + η ≤ ε := by
  dsimp only
  let L := 2 / ε - ε
  let B := (4 / ε) * (L + 1) + L
  have hquot : 1 ≤ 2 / ε := (le_div_iff₀ hε).mpr (by linarith only [hεhalf])
  have hL : 0 < L := by dsimp only [L]; linarith only [hquot, hεhalf]
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨η, hη, δG, hδG, _, hG⟩ := exists_gram_perturbation_budgets L hε
  obtain ⟨Z, hZ, δH, hδH, _, hH⟩ := exists_truncation_scale_and_error_budget hC hB hη
  let δ₀ := min (ε / 2) (min (1 / 2) (min δG δH))
  have hδ₀ : 0 < δ₀ := lt_min (half_pos hε)
    (lt_min (by norm_num) (lt_min hδG hδH))
  refine ⟨Z, hZ, δ₀, hδ₀, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  intro δ hδ
  have hδG' : δ ≤ δG := hδ.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδH' : δ ≤ δH := hδ.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have happrox := hH δ hδH'
  have hroot := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt happrox) (by norm_num : (0 : ℝ) ≤ 2))
    (Real.sqrt_nonneg (L + δ))
  exact (add_le_add (add_le_add le_rfl hroot) happrox).trans (hG δ hδG')

end RicciFlow.Bamler.Structure
