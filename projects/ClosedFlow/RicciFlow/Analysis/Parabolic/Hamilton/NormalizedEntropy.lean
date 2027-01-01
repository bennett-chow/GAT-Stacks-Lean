/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Hamilton.EntropyEvolution
import RicciFlow.Analysis.Entropy.SlicePerelmanV

/-! # Cancellation of the logarithmic time factor in the Fisher bound -/
set_option autoImplicit false
noncomputable section
open DifferentialGeometry.PDE.RicciFlow.Entropy
namespace RicciFlow.Analysis.Parabolic

/-- The half-time amplitude normalization cancels the logarithmic time term
in the canonical entropy, leaving a time-independent coefficient. -/
theorem log_half_time_amplitude (n : ℕ) {P τ : ℝ} (hP : 0 < P) (hτ : 0 < τ) :
    Real.log (P * (τ / 2) ^ (-(n : ℝ) / 2)) +
      (n : ℝ) / 2 * Real.log (4 * Real.pi * τ) =
      Real.log P + (n : ℝ) / 2 * Real.log (8 * Real.pi) := by
  rw [Real.log_mul hP.ne' (Real.rpow_pos_of_pos (by positivity) _).ne',
    Real.log_rpow (by positivity : 0 < τ / 2)]
  have he : 4 * Real.pi * τ = (8 * Real.pi) * (τ / 2) := by ring
  rw [he, Real.log_mul (by positivity : 8 * Real.pi ≠ 0) (by positivity : τ / 2 ≠ 0)]
  ring

/-- The Hamilton entropy with a rough half-time amplitude is the canonical
Perelman entropy density plus a fixed multiple of the density. -/
theorem hamiltonEntropy_half_time_eq {M : Type*} (n : ℕ) {P τ : ℝ}
    (hP : 0 < P) (hτ : 0 < τ) (u : M → ℝ) (hpos : ∀ x, 0 < u x) (x : M) :
    hamiltonEntropy (P * (τ / 2) ^ (-(n : ℝ) / 2)) (u x) + u x =
      perelmanPotential n τ u x * u x +
        (Real.log P + (n : ℝ) / 2 * Real.log (8 * Real.pi) + 1) * u x := by
  rw [RicciFlow.Analysis.Entropy.perelmanPotential_eq_neg_log hτ hpos]
  dsimp only [hamiltonEntropy]
  have hh := log_half_time_amplitude n hP hτ
  nlinarith only [congrArg (fun z => z * u x) hh]

end RicciFlow.Analysis.Parabolic
