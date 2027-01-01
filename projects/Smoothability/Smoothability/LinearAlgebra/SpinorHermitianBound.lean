/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.SpinorEnergyComparison

/-! # Bounds for the original spinor Hermitian form in its existing Pi norm -/
public section
namespace Smoothability.PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ

/-- The literal four-coordinate pairing is bounded in the original supremum norm. -/
theorem norm_spinorHermitian_le_four_mul_norm (v w : S) :
    ‖spinorHermitian v w‖ ≤ 4 * ‖v‖ * ‖w‖ := by
  rw [spinorHermitian_apply]
  calc
    ‖∑ i : Fin 4, star (v i) * w i‖ ≤ ∑ i : Fin 4, ‖star (v i) * w i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, ‖v‖ * ‖w‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, norm_star]
      exact mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm w i)
        (norm_nonneg _) (norm_nonneg _)
    _ = 4 * ‖v‖ * ‖w‖ := by simp; ring

/-- Any real continuous endomorphism has a zeroth-order bound in the original
Hermitian energy. Complex linearity and a replacement inner-product norm are unnecessary. -/
theorem abs_re_spinorHermitian_endomorphism_le (A : S →L[ℝ] S) (v : S) :
    |(spinorHermitian v (A v)).re| ≤ 4 * ‖A‖ * (spinorHermitian v v).re := by
  calc
    |(spinorHermitian v (A v)).re| ≤ ‖spinorHermitian v (A v)‖ := Complex.abs_re_le_norm _
    _ ≤ 4 * ‖v‖ * ‖A v‖ := norm_spinorHermitian_le_four_mul_norm v (A v)
    _ ≤ 4 * ‖v‖ * (‖A‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (A.le_opNorm v) (by positivity)
    _ = 4 * ‖A‖ * ‖v‖ ^ 2 := by ring
    _ ≤ 4 * ‖A‖ * (spinorHermitian v v).re :=
      mul_le_mul_of_nonneg_left (norm_sq_le_spinorHermitian_self v) (by positivity)

end Smoothability.PositiveCliffordQuaternionic
