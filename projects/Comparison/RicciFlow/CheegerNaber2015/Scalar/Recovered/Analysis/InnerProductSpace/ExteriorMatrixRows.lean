/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Actual exterior norms under row transformations and positive triangular prefixes. -/
noncomputable section
namespace exteriorPower
open Finset Matrix
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The exterior norm of the actual transformed vectors scales by the absolute
determinant, even for a singular matrix or a dependent frame. -/
theorem norm_ιMulti_matrix_rows {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → E) :
    ‖ιMulti ℝ n (fun i => ∑ a, A i a • u a)‖ = |A.det| * ‖ιMulti ℝ n u‖ := by
  have hg : Matrix.gram ℝ (fun i => ∑ a, A i a • u a) =
      A * Matrix.gram ℝ u * A.transpose := by
    ext i j
    simp only [Matrix.gram_apply, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, Matrix.mul_apply, Matrix.transpose_apply, sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring1
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp
  rw [← real_inner_self_eq_norm_sq, inner_ιMulti_self, hg,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_pow, sq_abs,
    ← real_inner_self_eq_norm_sq (ιMulti ℝ n u), inner_ιMulti_self]
  ring1

/-- Every actual prefix wedge of a positive lower triangular row transform
is multiplied by the positive product of the corresponding diagonal entries.
No independence or nonvanishing of the original wedge is required. -/
theorem norm_ιMulti_positive_lowerTriangular_prefix {l m : ℕ}
    (A : Matrix (Fin (l + m)) (Fin (l + m)) ℝ)
    (hA : A.IsLowerTriangular) (hpos : ∀ i, 0 < A i i) (u : Fin (l + m) → E) :
    0 < ∏ i : Fin l, A (Fin.castAdd m i) (Fin.castAdd m i) ∧
      ‖ιMulti ℝ l (fun i : Fin l => ∑ a, A (Fin.castAdd m i) a • u a)‖ =
        (∏ i : Fin l, A (Fin.castAdd m i) (Fin.castAdd m i)) *
          ‖ιMulti ℝ l (fun i => u (Fin.castAdd m i))‖ := by
  let T := A.submatrix (Fin.castAdd m) (Fin.castAdd m)
  have ht : T.IsLowerTriangular := by
    intro i j hij
    exact hA (show Fin.castAdd m i < Fin.castAdd m j from hij)
  have hp : 0 < ∏ i : Fin l, A (Fin.castAdd m i) (Fin.castAdd m i) :=
    Finset.prod_pos fun _ _ => hpos _
  have hrows : (fun i : Fin l => ∑ a, A (Fin.castAdd m i) a • u a) =
      (fun i : Fin l => ∑ a : Fin l, T i a • u (Fin.castAdd m a)) := by
    funext i
    apply Fin.sum_trunc
    intro j
    have hz : A (Fin.castAdd m i) (Fin.natAdd l j) = 0 := by
      apply hA
      change i.val < l + j.val
      omega
    rw [hz, zero_smul]
  refine ⟨hp, ?_⟩
  rw [hrows, norm_ιMulti_matrix_rows, Matrix.det_of_isLowerTriangular T ht]
  change |∏ i : Fin l, A (Fin.castAdd m i) (Fin.castAdd m i)| * _ = _
  rw [abs_of_pos hp]
end exteriorPower
