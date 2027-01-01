/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Topology.Instances.Matrix

/-! # A frame from quotients of maximal minors

Use the rows of a nonsingular minor as a basis for all rows.
After cancellation the frame has an identity block, even where
the original minor vanishes.
-/

open scoped Matrix ComplexOrder

namespace Matrix

variable {d l : ℕ} {B : Matrix (Fin d) (Fin d) ℂ}
  {C R : Matrix (Fin l) (Fin d) ℂ} {m g : ℂ}

/-- Cramer's rule, cancelling the common monomial in the minors. -/
theorem fromRows_of_minors (hm : m ≠ 0) (hg : g ≠ 0) (hB : B.det = g * m)
    (hC : ∀ r i, (B.updateRow i (C r)).det = R r i * m) :
    fromRows B C = fromRows 1 (g⁻¹ • R) * B := by
  rw [fromRows_mul, one_mul]
  congr 1
  ext r j
  have hc : Bᵀ.cramer (C r) = m • R r := by
    ext i
    rw [cramer_transpose_apply, hC, mul_comm, Pi.smul_apply, smul_eq_mul]
  have eq := Bᵀ.mulVec_cramer (C r)
  rw [hc, det_transpose, hB, mulVec_transpose, smul_vecMul] at eq
  change C r j = ((g⁻¹ • R r) ᵥ* B) j
  rw [smul_vecMul, Pi.smul_apply, smul_eq_mul]
  have he := congrFun eq j
  simp only [Pi.smul_apply, smul_eq_mul] at he
  rw [mul_comm g m, mul_assoc] at he
  rw [mul_left_cancel₀ hm he, inv_mul_cancel_left₀ hg]

/-- Every graph has a positive definite metric induced from the ambient one. -/
theorem PosDef.graph_det_pos {H : Matrix (Fin d ⊕ Fin l) (Fin d ⊕ Fin l) ℂ}
    (hH : H.PosDef) (A : Matrix (Fin l) (Fin d) ℂ) :
    0 < ((fromRows (1 : Matrix (Fin d) (Fin d) ℂ) A)ᴴ * H * fromRows 1 A).det.re := by
  have hi : Function.Injective
      (fromRows (1 : Matrix (Fin d) (Fin d) ℂ) A).mulVec := by
    intro x y e
    rw [fromRows_mulVec, fromRows_mulVec, one_mulVec, one_mulVec] at e
    exact funext fun i => congrFun e (Sum.inl i)
  exact (Complex.lt_def.mp (hH.conjTranspose_mul_mul_same hi).det_pos).1

/-- Squared complex determinant in the volume transformation rule. -/
theorem gram_det_re (H : Matrix (Fin d ⊕ Fin l) (Fin d ⊕ Fin l) ℂ)
    (A : Matrix (Fin d ⊕ Fin l) (Fin d) ℂ) (B : Matrix (Fin d) (Fin d) ℂ) :
    ((A * B)ᴴ * H * (A * B)).det.re = (Aᴴ * H * A).det.re * ‖B.det‖ ^ 2 := by
  have h : (A * B)ᴴ * H * (A * B) = Bᴴ * (Aᴴ * H * A) * B := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [h, det_mul, det_mul, det_conjTranspose, Complex.star_def, mul_comm _ (B.det),
    ← mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul, mul_comm]

end Matrix
