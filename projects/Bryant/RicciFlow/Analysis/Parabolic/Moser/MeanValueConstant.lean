/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.Energy.TimeCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-! # Explicit standard-scale mean-value coefficient -/
noncomputable section
open DifferentialGeometry.Analysis.Parabolic.Energy
namespace RicciFlow.Analysis.Parabolic

/-- The scale-free coefficient of the checked standard-scale mean-value
producer. The exponent dimension `n` is independent of the geometric dimension
`d`; radius and actual ball volume occur only in the external denominator. -/
def standardMeanValueConstant (n d : ℕ) (Λ θ Q S H₀ : ℝ) : ℝ :=
  let A := max 1 ((Real.sqrt (Λ ^ d) * Λ) *
    (2 * (256 * Λ + 4 * timeCutoffDerivConstant / 3)) * Real.sqrt (Λ ^ d))
  let B := max 1 ((9 / 2 : ℝ) * S)
  let D := B ^ ((n : ℝ) / 4) * A ^ (((n : ℝ) + 2) / 4) *
    (16 : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 2) / 8)
  let F := (16 : ℝ) ^ (((n : ℝ) + 2) / 4)
  Real.exp (4 * (Q + θ) * H₀) * D ^ 2 * F ^ 2 * Real.sqrt (Λ ^ d)

/-- The displayed coefficient is nonnegative for every parameter value. -/
theorem standardMeanValueConstant_nonneg (n d : ℕ) (Λ θ Q S H₀ : ℝ) :
    0 ≤ standardMeanValueConstant n d Λ θ Q S H₀ := by
  unfold standardMeanValueConstant
  positivity

end RicciFlow.Analysis.Parabolic
