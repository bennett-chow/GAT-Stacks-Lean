/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.GradientPotentialFluctuation

/-! # Homogeneity of the potential-weighted gradient fluctuation bound -/

set_option autoImplicit false
noncomputable section

namespace RicciFlow.Bamler.Structure

/-- The already established fluctuation modulus has exactly the expected
radius-square homogeneity. The algebra also includes zero radius. -/
theorem gradientPotentialFluctuationBound_mul_sq (n : ℕ) (Y L A δ : ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    gradientPotentialFluctuationBound n Y (L * r ^ 2) A δ =
      r ^ 2 * gradientPotentialFluctuationBound n Y L A δ := by
  have h₁ : Real.sqrt (2 * (L * r ^ 2)) = r * Real.sqrt (2 * L) := by
    rw [show 2 * (L * r ^ 2) = r ^ 2 * (2 * L) by ring,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
  have h₂ : Real.sqrt ((L * r ^ 2) * (1 + A)) = r * Real.sqrt (L * (1 + A)) := by
    rw [show (L * r ^ 2) * (1 + A) = r ^ 2 * (L * (1 + A)) by ring,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
  have h₃ : Real.sqrt (((L * r ^ 2) * A +
      (L * r ^ 2) * selfsimilarPotentialMomentBound n Y 4) / 2) =
      r * Real.sqrt ((L * A + L * selfsimilarPotentialMomentBound n Y 4) / 2) := by
    rw [show ((L * r ^ 2) * A + (L * r ^ 2) * selfsimilarPotentialMomentBound n Y 4) / 2 =
      r ^ 2 * ((L * A + L * selfsimilarPotentialMomentBound n Y 4) / 2) by ring,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
  unfold gradientPotentialFluctuationBound
  rw [h₁, h₂, h₃,
    show 4 * (r * Real.sqrt (2 * L)) * Real.sqrt δ * (r * Real.sqrt (L * (1 + A))) =
      r ^ 2 * (4 * Real.sqrt (2 * L) * Real.sqrt δ * Real.sqrt (L * (1 + A))) by ring,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
  ring

end RicciFlow.Bamler.Structure
