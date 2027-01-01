/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Quantitative choices for strong-splitting existence

These elementary choices close the corrected truncation-energy route in
the working blueprint. They do not assert the source's obstructed
uniform-in-time coordinate-closeness conclusion.
-/

set_option autoImplicit false
noncomputable section

namespace RicciFlow.Bamler.Structure

/-- Choose the truncation scale before the input error. The choice is
uniform for all smaller errors and does not depend on the number of
coordinates. The square-moment budget is fixed before either choice. -/
theorem exists_truncation_scale_and_error_budget {C B γ : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hγ : 0 < γ) :
    ∃ Z : ℝ, 1 ≤ Z ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ : ℝ, δ ≤ δ₀ →
        4 * Z * δ + (4 * C + 2) * (δ + (4 / Z ^ 2) * B) ≤ γ := by
  let D := 4 * C + 2
  have hD : 0 < D := by dsimp only [D]; linarith only [hC]
  let R := 8 * D * B / γ
  have hR₀ : 0 ≤ R := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD.le) hB) hγ.le
  let Z := 1 + R
  have hZ₁ : 1 ≤ Z := by dsimp only [Z]; linarith only [hR₀]
  have hZ : 0 < Z := lt_of_lt_of_le zero_lt_one hZ₁
  have hden : 0 < 2 * (4 * Z + D) := by positivity
  refine ⟨Z, hZ₁, min 1 (γ / (2 * (4 * Z + D))),
    lt_min zero_lt_one (div_pos hγ hden), min_le_left _ _, ?_⟩
  intro δ hδ
  have hsmall := (le_div_iff₀ hden).mp (hδ.trans (min_le_right _ _))
  have hcoeff : (4 * Z + D) * δ ≤ γ / 2 := by nlinarith only [hsmall]
  have hR : γ * R = 8 * D * B := mul_div_cancel₀ _ hγ.ne'
  have hRZ : R ≤ Z := by dsimp only [Z]; linarith
  have hZsq : Z ≤ Z ^ 2 := by nlinarith only [mul_nonneg hZ.le (sub_nonneg.mpr hZ₁)]
  have htail0 : 8 * D * B ≤ γ * Z ^ 2 := by
    rw [← hR]
    exact mul_le_mul_of_nonneg_left (hRZ.trans hZsq) hγ.le
  have htail : (D * 4 * B) / Z ^ 2 ≤ γ / 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hZ)).mpr
    nlinarith only [htail0]
  change 4 * Z * δ + D * (δ + (4 / Z ^ 2) * B) ≤ γ
  calc
    _ = (4 * Z + D) * δ + (D * 4 * B) / Z ^ 2 := by ring
    _ ≤ γ := by linarith only [hcoeff, htail]

/-- A uniform gradient-approximation tolerance and original-error
tolerance make every perturbed Gram entry as small as prescribed.
The band length enters only through the original energy bound L+delta. -/
theorem exists_gram_perturbation_budgets (L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ : ℝ, δ ≤ δ₀ →
        δ + 2 * Real.sqrt η * Real.sqrt (L + δ) + η ≤ ε := by
  let a := Real.sqrt (L + 1)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hden : 0 < 4 * (a + 1) := by positivity
  let q := min 1 (ε / (4 * (a + 1)))
  have hq : 0 < q := lt_min zero_lt_one (div_pos hε hden)
  have hq₁ : q ≤ 1 := min_le_left _ _
  have hbudget : q * (4 * (a + 1)) ≤ ε :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  refine ⟨q ^ 2, sq_pos_of_pos hq, min 1 (ε / 2),
    lt_min zero_lt_one (half_pos hε), min_le_left _ _, ?_⟩
  intro δ hδ
  have hδ₁ : δ ≤ 1 := hδ.trans (min_le_left _ _)
  have hδ₂ : δ ≤ ε / 2 := hδ.trans (min_le_right _ _)
  have hroot : Real.sqrt (L + δ) ≤ a := Real.sqrt_le_sqrt (add_le_add_right hδ₁ L)
  rw [Real.sqrt_sq hq.le]
  have hprod := mul_le_mul_of_nonneg_left hroot
    (show 0 ≤ 2 * q from mul_nonneg (by norm_num) hq.le)
  have hq_sq : q ^ 2 ≤ q := by nlinarith only [mul_nonneg hq.le (sub_nonneg.mpr hq₁)]
  nlinarith only [hδ₂, hbudget, hprod, hq_sq]

end RicciFlow.Bamler.Structure
