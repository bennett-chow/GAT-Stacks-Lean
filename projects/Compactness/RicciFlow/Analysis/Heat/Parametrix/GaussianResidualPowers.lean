/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Parametrix.GaussianProduct

/-!
# Exact real powers for the two residual Gaussian terms

This scalar identity retains the Gaussian normalization and the literal inverse
gap. The principal exponent is N-d/2, and the annular exponent is -1-d/2.
-/

set_option autoImplicit false
noncomputable section
namespace HeatParametrix

/-- Rewrite the exact two-term residual into the real-power form used by the
causal regularity engines, with its unchanged Gaussian normalization. -/
theorem gaussianPhase_mul_two_term_rpow (d S A B : ℝ) (N : ℕ) {h : ℝ} (hh : 0 < h) :
    gaussianPhase d h S * (h ^ N * A + h⁻¹ * B) =
      (4 * Real.pi) ^ (-d / 2) *
        (h ^ ((N : ℝ) - d / 2) * Real.exp (-(S / 4) / h) * A +
          h ^ (-1 - d / 2) * Real.exp (-(S / 4) / h) * B) := by
  have he : -S / (4 * h) = -(S / 4) / h := by ring
  have hp : (N : ℝ) - d / 2 = -d / 2 + N := by ring
  have ha : (-1 : ℝ) - d / 2 = -d / 2 + -1 := by ring
  rw [gaussianPhase, Real.mul_rpow (by positivity) hh.le, he, hp, ha,
    Real.rpow_add hh, Real.rpow_add hh, Real.rpow_natCast, Real.rpow_neg_one]
  ring

end HeatParametrix
