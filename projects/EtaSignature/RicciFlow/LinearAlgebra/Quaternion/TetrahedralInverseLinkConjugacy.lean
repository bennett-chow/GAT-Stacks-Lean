/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.TetrahedralInverseLinkAction

/-! # Explicit positive matrix conjugacy for inverse tetrahedral links -/

namespace IndexTheory.SphericalCotangentDefect

open BinaryTetrahedral.CubicInverseLink
open scoped Matrix

local notation "E4" => EuclideanSpace ℝ (Fin 4)

private theorem matrix_mul (A B : E4 ≃ₗᵢ[ℝ] E4) :
    standardMatrix (A * B).toLinearEquiv.toLinearMap =
      standardMatrix A.toLinearEquiv.toLinearMap * standardMatrix B.toLinearEquiv.toLinearMap :=
  LinearMap.toMatrix_mul _ _ _

/-- The actual inverse-linked matrices are positively conjugate to the normalized matrices. -/
theorem tetrahedralInverseLinkAction_matrix (m : ℕ) [NeZero m] (g : Effective m) :
    standardMatrix (tetrahedralInverseLinkAction m g).toLinearEquiv.toLinearMap =
      (standardMatrix quaternionSwapFrame.toLinearEquiv.toLinearMap)ᵀ *
        standardMatrix
          (tetrahedralCubicLinkAction m (effectiveEquiv m g)).toLinearEquiv.toLinearMap *
          standardMatrix quaternionSwapFrame.toLinearEquiv.toLinearMap := by
  let P := standardMatrix quaternionSwapFrame.toLinearEquiv.toLinearMap
  have hP : Pᵀ * P = 1 := standardMatrix_quaternionSwapFrame_orthogonal
  have h := congrArg (fun A : E4 ≃ₗᵢ[ℝ] E4 => standardMatrix A.toLinearEquiv.toLinearMap)
    (tetrahedralInverseLinkAction_intertwining m g)
  rw [matrix_mul, matrix_mul] at h
  change standardMatrix
    (tetrahedralCubicLinkAction m (effectiveEquiv m g)).toLinearEquiv.toLinearMap * P =
    P * standardMatrix (tetrahedralInverseLinkAction m g).toLinearEquiv.toLinearMap at h
  calc
    _ = Pᵀ * (P *
        standardMatrix (tetrahedralInverseLinkAction m g).toLinearEquiv.toLinearMap) := by
      rw [← Matrix.mul_assoc, hP, Matrix.one_mul]
    _ = _ := by rw [← h, ← Matrix.mul_assoc]

/-- Inverse transport recovers each normalized matrix using the inverse positive frame. -/
theorem tetrahedralInverseLinkAction_matrix_symm (m : ℕ) [NeZero m]
    (g : BinaryTetrahedral.CubicLink.Effective m) :
    standardMatrix (tetrahedralCubicLinkAction m g).toLinearEquiv.toLinearMap =
      standardMatrix quaternionSwapFrame.toLinearEquiv.toLinearMap *
        standardMatrix
          (tetrahedralInverseLinkAction m ((effectiveEquiv m).symm g)).toLinearEquiv.toLinearMap *
          (standardMatrix quaternionSwapFrame.toLinearEquiv.toLinearMap)ᵀ := by
  rw [tetrahedralInverseLinkAction_matrix, MulEquiv.apply_symm_apply]
  have hP := mul_eq_one_comm.mp standardMatrix_quaternionSwapFrame_orthogonal
  simp only [← Matrix.mul_assoc, hP, Matrix.one_mul]
  rw [Matrix.mul_assoc, hP, Matrix.mul_one]

end IndexTheory.SphericalCotangentDefect
