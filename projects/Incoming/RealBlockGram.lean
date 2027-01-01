/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted work on the two moment estimates in the regular measure normalization.
-/
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-! # Real and complex Gram matrices -/

noncomputable section

namespace MMPCheck

variable {d : ℕ}

/-- Replace each complex entry by its real matrix of multiplication in the basis
`(1, I)`, keeping each real pair together. -/
def realBlock (G : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (d * 2)) (Fin (d * 2)) ℝ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.of fun i j : Fin d × Fin 2 =>
      (Algebra.leftMulMatrix Complex.basisOneI (G i.1 j.1)) i.2 j.2)

/-- The real determinant is the squared modulus of the complex determinant,
including when the Gram matrix is singular. -/
theorem real_block_det (G : Matrix (Fin d) (Fin d) ℂ) :
    (realBlock G).det = Complex.normSq G.det := by
  rw [realBlock, Matrix.det_reindex_self, ← Algebra.norm_complex_apply,
    Algebra.norm_eq_matrix_det Complex.basisOneI]
  exact (Matrix.det_det G (Algebra.leftMulMatrix Complex.basisOneI).toRingHom).symm

end MMPCheck

end
