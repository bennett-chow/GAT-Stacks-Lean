/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.LinearAlgebra.Matrix.Block

/-! # Determinant congruence on a lower-triangular leading prefix

This is a polynomial identity over a commutative ring. The leading-block support
is derived from lower triangularity; no condition on the second matrix is needed.
-/

set_option autoImplicit false
open scoped BigOperators
universe u
namespace RicciFlow.Analysis.Matrix

private theorem sum_castLE_of_zero_outside {R : Type u} [AddCommMonoid R]
    {k ℓ : ℕ} (hℓ : ℓ ≤ k) (f : Fin k → R)
    (hz : ∀ p : Fin k, ℓ ≤ p.val → f p = 0) :
    ∑ p : Fin k, f p = ∑ p : Fin ℓ, f (Fin.castLE hℓ p) := by
  classical
  calc
    _ = ∑ p ∈ Finset.univ.image (Fin.castLE hℓ), f p := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro p _ hp
      apply hz p
      apply Nat.le_of_not_gt
      intro h
      apply hp
      exact Finset.mem_image.mpr
        ⟨⟨p.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩
    _ = _ := Finset.sum_image (by
      intro a _ b _ hab
      exact Fin.ext (congrArg (fun p : Fin k => p.val) hab))

private theorem prefix_row_zero {R : Type u} [Zero R] {k ℓ : ℕ}
    (hℓ : ℓ ≤ k) (A : Matrix (Fin k) (Fin k) R) (hA : A.IsLowerTriangular)
    (i : Fin ℓ) (p : Fin k) (hp : ℓ ≤ p.val) : A (Fin.castLE hℓ i) p = 0 := by
  apply hA
  exact Nat.lt_of_lt_of_le i.isLt hp

private theorem prefix_isLowerTriangular {R : Type u} [Zero R] {k ℓ : ℕ}
    (hℓ : ℓ ≤ k) (A : Matrix (Fin k) (Fin k) R) (hA : A.IsLowerTriangular) :
    (A.submatrix (Fin.castLE hℓ) (Fin.castLE hℓ)).IsLowerTriangular := by
  intro i j hij
  apply hA
  exact hij

private theorem prefix_congruence {R : Type u} [CommRing R] {k ℓ : ℕ}
    (hℓ : ℓ ≤ k) (A G : Matrix (Fin k) (Fin k) R) (hA : A.IsLowerTriangular) :
    (A * G * A.transpose).submatrix (Fin.castLE hℓ) (Fin.castLE hℓ) =
      A.submatrix (Fin.castLE hℓ) (Fin.castLE hℓ) *
        G.submatrix (Fin.castLE hℓ) (Fin.castLE hℓ) *
          (A.submatrix (Fin.castLE hℓ) (Fin.castLE hℓ)).transpose := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
  calc
    _ = ∑ q : Fin ℓ,
        (∑ p : Fin k, A (Fin.castLE hℓ i) p * G p (Fin.castLE hℓ q)) *
          A (Fin.castLE hℓ j) (Fin.castLE hℓ q) := by
      apply sum_castLE_of_zero_outside hℓ
      intro q hq
      rw [prefix_row_zero hℓ A hA j q hq, mul_zero]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q _
      congr 1
      apply sum_castLE_of_zero_outside hℓ
      intro p hp
      rw [prefix_row_zero hℓ A hA i p hp, zero_mul]

/-- A lower-triangular congruence restricts to every literal leading prefix.
The formula uses ordinary transpose and requires only a commutative ring. -/
theorem det_prefix_congruence_of_isLowerTriangular :
    ∀ {R : Type u} [CommRing R] {k ℓ : ℕ} (hℓ : ℓ ≤ k)
      (A G : Matrix (Fin k) (Fin k) R) (_hA : A.IsLowerTriangular),
      ((A * G * A.transpose).submatrix (Fin.castLE hℓ) (Fin.castLE hℓ)).det =
        (∏ i : Fin ℓ, A (Fin.castLE hℓ i) (Fin.castLE hℓ i)) ^ 2 *
          (G.submatrix (Fin.castLE hℓ) (Fin.castLE hℓ)).det := by
  intro R _ k ℓ hℓ A G hA
  rw [prefix_congruence hℓ A G hA, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_of_isLowerTriangular _ (prefix_isLowerTriangular hℓ A hA)]
  simp only [Matrix.submatrix_apply, pow_two, mul_comm, mul_left_comm]

end RicciFlow.Analysis.Matrix
