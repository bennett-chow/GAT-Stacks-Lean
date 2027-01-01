/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform coefficients for strong Gaussian moment errors

Numerical induction coefficients for the normalized recurrence in Bamler III,
`Prop_properties_splitting_map`, `eq_yi_2m_bound`. The geometric recurrence
is a separate dependency; these numerical facts do not assume its conclusion.
-/

set_option autoImplicit false
noncomputable section
namespace RicciFlow.Bamler.Structure

/-- Radius-normalized Gaussian error coefficients, chosen before the flow. -/
def strongSplittingGaussianErrorCoeff (ε : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 =>
    (4 * (2 * m + 1 : ℝ)) ^ (m + 1) +
      (Nat.factorial (2 * (m + 1)) : ℝ) / (Nat.factorial (m + 1) : ℝ) +
      ((2 * m + 2 : ℝ) * (2 * m + 1) / ε) *
        (strongSplittingGaussianErrorCoeff ε m + (4 * (4 * m + 1 : ℝ) / ε) ^ m)

theorem strongSplittingGaussianErrorCoeff_nonneg {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    0 ≤ strongSplittingGaussianErrorCoeff ε m := by
  induction m with
  | zero => exact le_rfl
  | succ m hm =>
    dsimp only [strongSplittingGaussianErrorCoeff]
    positivity

/-- One numerical recurrence step is bounded by a common eta-plus-square-root error. -/
theorem gaussian_error_step_coefficient_le {ε η : ℝ}
    (hε : 0 < ε) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (m : ℕ) :
    ((4 * (2 * m + 1 : ℝ)) ^ (m + 1) +
      (Nat.factorial (2 * (m + 1)) : ℝ) / (Nat.factorial (m + 1) : ℝ)) * η ^ (m + 1) +
      ((2 * m + 2 : ℝ) * (2 * m + 1) / ε) *
        (strongSplittingGaussianErrorCoeff ε m * (η + Real.sqrt η) +
          Real.sqrt η * (4 * (4 * m + 1 : ℝ) / ε) ^ m) ≤
      strongSplittingGaussianErrorCoeff ε (m + 1) * (η + Real.sqrt η) := by
  let T := (4 * (2 * m + 1 : ℝ)) ^ (m + 1) +
    (Nat.factorial (2 * (m + 1)) : ℝ) / (Nat.factorial (m + 1) : ℝ)
  let C := (2 * m + 2 : ℝ) * (2 * m + 1) / ε
  let P := (4 * (4 * m + 1 : ℝ) / ε) ^ m
  let A := strongSplittingGaussianErrorCoeff ε m
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hp : η ^ (m + 1) ≤ η := by
    rw [pow_succ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ hη0 hη1) hη0
  have hp' : η ^ (m + 1) ≤ η + Real.sqrt η :=
    hp.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have htail : A * (η + Real.sqrt η) + Real.sqrt η * P ≤
      (A + P) * (η + Real.sqrt η) := by
    nlinarith only [mul_nonneg hη0 hP]
  change T * η ^ (m + 1) + C * (A * (η + Real.sqrt η) + Real.sqrt η * P) ≤
    (T + C * (A + P)) * (η + Real.sqrt η)
  calc
    _ ≤ T * (η + Real.sqrt η) + C * ((A + P) * (η + Real.sqrt η)) :=
      add_le_add (mul_le_mul_of_nonneg_left hp' hT) (mul_le_mul_of_nonneg_left htail hC)
    _ = _ := by ring

end RicciFlow.Bamler.Structure
