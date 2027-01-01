/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.Algebra.Quaternion.ComplexMatrix

/-! # Quaternion coordinates for the defining complex representation

Taking the first column of the standard quaternion matrix identifies the underlying real
space of the quaternions with complex two-space and intertwines left multiplication.
-/

public section
noncomputable section
open scoped Quaternion Matrix

namespace Smoothability

/-- Quaternion coordinates as the first column of the standard complex matrix representation. -/
@[expose] def quaternionComplexCoordinates : ℍ[ℝ] ≃ₗ[ℝ] (Fin 2 → ℂ) where
  toFun q := fun i => Quaternion.toComplexMatrix q i 0
  invFun z := ⟨(z 0).re, (z 0).im, -(z 1).re, (z 1).im⟩
  left_inv q := by
    ext <;> simp [Quaternion.toComplexMatrix_apply]
  right_inv z := by
    ext i
    fin_cases i <;> apply Complex.ext <;> simp [Quaternion.toComplexMatrix_apply]
  map_add' q r := by
    ext i
    simp only [map_add, Matrix.add_apply, Pi.add_apply]
  map_smul' r q := by
    ext i
    simp

/-- The coordinate map is exactly the first matrix column. -/
theorem quaternionComplexCoordinates_apply (q : ℍ[ℝ]) (i : Fin 2) :
    quaternionComplexCoordinates q i = Quaternion.toComplexMatrix q i 0 := rfl

/-- Left multiplication becomes the standard complex two-dimensional matrix action. -/
theorem quaternionComplexCoordinates_mul (p q : ℍ[ℝ]) :
    quaternionComplexCoordinates (p * q) =
      Quaternion.toComplexMatrix p *ᵥ quaternionComplexCoordinates q := by
  ext i
  simp only [quaternionComplexCoordinates_apply, map_mul, Matrix.mul_apply, Matrix.mulVec,
    dotProduct]

/-- The unit quaternion corresponding to an SU(2) matrix acts by that exact matrix. -/
theorem quaternionComplexCoordinates_specialUnitary_action
    (M : Matrix.specialUnitaryGroup (Fin 2) ℂ) (q : ℍ[ℝ]) :
    quaternionComplexCoordinates ((Quaternion.unitaryEquivSpecialUnitaryGroup.symm M : ℍ[ℝ]) * q) =
      (M : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ quaternionComplexCoordinates q := by
  rw [quaternionComplexCoordinates_mul, Quaternion.coe_unitaryEquivSpecialUnitaryGroup_symm_apply]

end Smoothability
