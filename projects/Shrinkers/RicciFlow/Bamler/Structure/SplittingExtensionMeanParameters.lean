/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A uniform error tolerance for positive radial mean

The exact positive-average drift is 3(n-k)tau, not 2(n-k)tau.
This tolerance leaves enough room for that drift and the actual two errors.
-/

set_option autoImplicit false
noncomputable section
namespace RicciFlow.Bamler.Structure

/-- A positive error budget for the radial heat residual and negative part. -/
def splittingExtensionMeanErrorTolerance (n : ℕ) (ℓ ζ : ℝ) : ℝ :=
  min (ℓ ^ 2 / 32) (min ((ℓ / (96 * ((n : ℝ) + 1))) ^ 2) (ζ * ℓ ^ 4 / 4))

/-- The selected error budget bounds the actual residual coefficient by
ell²/16 and the energy-defect contribution by the complementary ell²/16. -/
theorem splittingExtensionMeanErrorTolerance_spec (n : ℕ) {ℓ ζ : ℝ}
    (hℓ : 0 < ℓ) (hζ : 0 < ζ) :
    let σ := splittingExtensionMeanErrorTolerance n ℓ ζ
    0 < σ ∧ σ + 3 * ((n : ℝ) + 1) * ℓ * Real.sqrt σ ≤ ℓ ^ 2 / 16 ∧
      σ ≤ ζ * ℓ ^ 4 / 4 := by
  let σ := splittingExtensionMeanErrorTolerance n ℓ ζ
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hσ : 0 < σ := by dsimp [σ, splittingExtensionMeanErrorTolerance]; positivity
  have hfirst : σ ≤ ℓ ^ 2 / 32 := min_le_left _ _
  have hroot : σ ≤ (ℓ / (96 * ((n : ℝ) + 1))) ^ 2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hquot : 0 ≤ ℓ / (96 * ((n : ℝ) + 1)) := div_nonneg hℓ.le (by positivity)
  have hsqrt : Real.sqrt σ ≤ ℓ / (96 * ((n : ℝ) + 1)) := by
    simpa only [Real.sqrt_sq hquot] using Real.sqrt_le_sqrt hroot
  have hh := mul_le_mul_of_nonneg_left hsqrt
    (show 0 ≤ 3 * ((n : ℝ) + 1) * ℓ by positivity)
  have he : 3 * ((n : ℝ) + 1) * ℓ * (ℓ / (96 * ((n : ℝ) + 1))) = ℓ ^ 2 / 32 := by
    field_simp
    ring
  rw [he] at hh
  refine ⟨hσ, ?_, (min_le_right _ _).trans (min_le_right _ _)⟩
  linarith only [hfirst, hh]

end RicciFlow.Bamler.Structure
