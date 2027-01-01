/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingParameters

/-! # Parabolic scaling of the truncation and Gram budgets -/

set_option autoImplicit false
noncomputable section

namespace RicciFlow.Bamler.Structure

/-- The scalar weak-to-strong budget scales by radius squared when the
heat error scales by radius, the Gram error and band length by radius
squared, the spacetime square moment by radius to the fourth power,
and the truncation level by radius. No positivity of the raw error
expressions is needed for the square-root identity. -/
theorem truncation_gram_budget_scale {Z C B L δ ε r : ℝ}
    (hZ : Z ≠ 0) (hr : 0 < r)
    (hbudget : let η := 4 * Z * δ + (4 * C + 2) * (δ + (4 / Z ^ 2) * B)
      δ + 2 * Real.sqrt η * Real.sqrt (L + δ) + η ≤ ε) :
    let η := 4 * (Z * r) * (δ * r) +
      (4 * C + 2) * (δ * r ^ 2 + (4 / (Z * r) ^ 2) * (r ^ 4 * B))
    δ * r ^ 2 + 2 * Real.sqrt η * Real.sqrt (L * r ^ 2 + δ * r ^ 2) + η ≤
      ε * r ^ 2 := by
  let η := 4 * Z * δ + (4 * C + 2) * (δ + (4 / Z ^ 2) * B)
  have hid : 4 * (Z * r) * (δ * r) +
      (4 * C + 2) * (δ * r ^ 2 + (4 / (Z * r) ^ 2) * (r ^ 4 * B)) = η * r ^ 2 := by
    dsimp only [η]
    field_simp [hZ, hr.ne']
  dsimp only
  rw [hid, ← add_mul, Real.sqrt_mul' _ (sq_nonneg r),
    Real.sqrt_mul' _ (sq_nonneg r), Real.sqrt_sq hr.le]
  convert mul_le_mul_of_nonneg_right hbudget (sq_nonneg r) using 1
  ring

end RicciFlow.Bamler.Structure
