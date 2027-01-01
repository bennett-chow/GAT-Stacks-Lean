/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Moser.MeanValueConstant
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-! # Positivity of the standard-scale mean-value coefficient -/
noncomputable section
open DifferentialGeometry.Analysis.Parabolic.Energy
namespace RicciFlow.Analysis.Parabolic

/-- Strict positivity of the actual mean-value coefficient under positive
metric comparison. All other parameters may be arbitrary real numbers. -/
theorem standardMeanValueConstant_pos (n d : ℕ) {Λ : ℝ} (hΛ : 0 < Λ)
    (θ Q S H₀ : ℝ) : 0 < standardMeanValueConstant n d Λ θ Q S H₀ := by
  unfold standardMeanValueConstant
  positivity

end RicciFlow.Analysis.Parabolic
