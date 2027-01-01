/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.TwoSidedAction

/-! # Quaternion coordinate swap as an explicit positive conjugacy -/

open scoped Quaternion

namespace Quaternion

/-- The unit `(i+j)/sqrt(2)` realizes the standard quaternion algebra swap. -/
noncomputable def swapUnit : unitary ℍ :=
  ⟨⟨0, Real.sqrt 2 / 2, Real.sqrt 2 / 2, 0⟩,
    IndexTheory.SphericalCotangentDefect.mem_unitary_of_normSq_eq_one (by
      rw [normSq_def']
      dsimp
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)])⟩

/-- The algebra swap is actual conjugation by the displayed unit quaternion. -/
theorem swapEquiv_eq_conj (q : ℍ) :
    QuaternionAlgebra.swapEquiv (-1) (-1) q = (swapUnit : ℍ) * q * star (swapUnit : ℍ) := by
  ext <;> simp [QuaternionAlgebra.swapEquiv, swapUnit] <;> ring_nf <;> norm_num <;> ring

end Quaternion

namespace IndexTheory.SphericalCotangentDefect

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- Right multiplication by the conjugate of `(i+j)/sqrt(2)` changes the quaternion frame. -/
noncomputable def quaternionSwapFrame : E4 ≃ₗᵢ[ℝ] E4 :=
  quaternionRightAction Quaternion.swapUnit

/-- The explicit quaternion frame change preserves the standard orientation. -/
theorem det_quaternionSwapFrame :
    LinearMap.det quaternionSwapFrame.toLinearEquiv.toLinearMap = 1 :=
  det_quaternionRightAction Quaternion.swapUnit

/-- The standard matrix of the explicit right frame is orthogonal. -/
theorem standardMatrix_quaternionSwapFrame_orthogonal :
    (standardMatrix quaternionSwapFrame.toLinearEquiv.toLinearMap).transpose *
      standardMatrix quaternionSwapFrame.toLinearEquiv.toLinearMap = 1 := by
  rw [quaternionSwapFrame, standardMatrix_quaternionRightAction]
  exact IndexTheory.SU2Character.rightConjMulMatrix_transpose_mul
    (normSq_eq_one_of_mem_unitary Quaternion.swapUnit.property)

/-- Right conjugation of the quaternion factor commutes with the actual frame change. -/
theorem quaternionTwoSidedAction_swap (u v w : unitary ℍ)
    (hw : (w : ℍ) = QuaternionAlgebra.swapEquiv (-1) (-1) (v : ℍ)) :
    quaternionTwoSidedAction (u, w) * quaternionSwapFrame =
      quaternionSwapFrame * quaternionTwoSidedAction (u, v) := by
  have hv : w = Quaternion.swapUnit * v * Quaternion.swapUnit⁻¹ := by
    apply Subtype.ext
    exact hw.trans (Quaternion.swapEquiv_eq_conj (v : ℍ))
  rw [hv, quaternionSwapFrame, ← quaternionTwoSidedAction_one_left]
  change quaternionTwoSidedAction (u, Quaternion.swapUnit * v * Quaternion.swapUnit⁻¹) *
      quaternionTwoSidedAction (1, Quaternion.swapUnit) =
    quaternionTwoSidedAction (1, Quaternion.swapUnit) * quaternionTwoSidedAction (u, v)
  rw [← map_mul, ← map_mul]
  congr 1
  ext <;> simp [mul_assoc]

end IndexTheory.SphericalCotangentDefect
