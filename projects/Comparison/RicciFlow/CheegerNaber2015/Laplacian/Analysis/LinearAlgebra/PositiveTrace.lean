/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Analysis.Matrix.Order

/-! Positive matrix trace pairings and actual replacement determinants. -/
noncomputable section
open scoped BigOperators MatrixOrder
namespace Matrix
variable {k : ℕ}

/-- The trace pairing of two positive semidefinite real matrices is nonnegative. -/
theorem trace_mul_nonneg_of_posSemidef {A B : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  let C := CFC.sqrt A
  have hC : C.conjTranspose = C := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hCA : C * C = A := by simpa only [C, pow_two] using CFC.sq_sqrt A hA.nonneg
  have h := (hB.conjTranspose_mul_mul_same C).trace_nonneg
  rw [hC, trace_mul_comm (C * B) C, ← Matrix.mul_assoc, hCA] at h
  exact h

/-- Sum of actual column replacement determinants is the adjugate trace pairing. -/
theorem sum_det_updateCol_eq_trace (A B : Matrix (Fin k) (Fin k) ℝ) :
    (∑ j, (A.updateCol j (fun i => B i j)).det) = (A.adjugate * B).trace := by
  simp only [trace, diag, mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [← cramer_apply, cramer_eq_adjugate_mulVec]
  rfl
/-- The adjugate of a positive definite real matrix is positive semidefinite. -/
theorem posSemidef_adjugate_of_posDef {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) : A.adjugate.PosSemidef := by
  have hdet : 0 < A.det := hA.det_pos
  have heq : A.det • A⁻¹ = A.adjugate := by
    rw [inv_def, Ring.inverse_eq_inv, smul_smul, mul_inv_cancel₀ hdet.ne', one_smul]
  rw [← heq]
  exact hA.posSemidef.inv.smul hdet.le
end Matrix

