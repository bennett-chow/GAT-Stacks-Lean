/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

/-!
# Euclidean majorants of nondegenerate real symmetric forms

Sylvester coordinates replace each diagonal sign by +1. The resulting norm
majorizes the absolute quadratic value and its Gram determinant is the absolute
Gram determinant of the original form. The majorant need not be integral.
-/

public section

open Module
open scoped InnerProductSpace

namespace LinearMap.BilinForm

variable {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]

/-- A nondegenerate real symmetric form has a Euclidean majorant of the same absolute
Gram determinant. The comparison is valid in every basis of the original vector space. -/
theorem exists_euclidean_majorant (B : LinearMap.BilinForm ℝ M)
    (hB : B.IsSymm) (hN : B.Nondegenerate) :
    ∃ e : M ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ M)),
      (∀ x : M, |B x x| ≤ ‖e x‖ ^ 2) ∧
      ∀ b : Basis (Fin (finrank ℝ M)) ℝ M,
        (Matrix.gram ℝ (fun i => e (b i))).det = |(B.toMatrix b).det| := by
  classical
  have hQ : (QuadraticMap.associated (R := ℝ) B.toQuadraticMap).SeparatingLeft := by
    simpa only [QuadraticMap.associated_left_inverse ℝ hB.eq] using hN.1
  obtain ⟨w, hw, ⟨g⟩⟩ :=
    QuadraticForm.equivalent_one_neg_one_weighted_sum_squared B.toQuadraticMap hQ
  let D : LinearMap.BilinForm ℝ (Fin (finrank ℝ M) → ℝ) := (Matrix.diagonal w).toBilin'
  have hD (x y : Fin (finrank ℝ M) → ℝ) : D x y = ∑ i, w i * (x i * y i) := by
    simp only [D, Matrix.toBilin'_apply', Matrix.mulVec_diagonal, dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hDs : D.IsSymm := ⟨fun x y => by simp only [hD, mul_comm (x _) (y _)]⟩
  have hform : D.comp g.toLinearEquiv.toLinearMap g.toLinearEquiv.toLinearMap = B := by
    apply ext_of_isSymm ⟨fun x y => hDs.eq (g x) (g y)⟩ hB
    intro x
    simpa only [comp_apply, LinearEquiv.coe_coe, hD,
      QuadraticMap.IsometryEquiv.coe_toLinearEquiv,
      QuadraticMap.weightedSumSquares_apply, smul_eq_mul,
      LinearMap.BilinMap.toQuadraticMap_apply] using g.map_app x
  let e : M ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ M)) :=
    g.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (Fin (finrank ℝ M) → ℝ)).symm
  have he (x : M) : e x = WithLp.toLp 2 (g x) := by rfl
  refine ⟨e, ?_, ?_⟩
  · intro x
    have hnorm : ‖e x‖ ^ 2 = ∑ i, g x i * g x i := by
      rw [he, ← real_inner_self_eq_norm_sq]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hg : B x x = ∑ i, w i * (g x i * g x i) := by
      simpa only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul,
        LinearMap.BilinMap.toQuadraticMap_apply] using (g.map_app x).symm
    rw [hnorm, hg]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rcases hw i with hi | hi
    · rw [hi]
      simp
    · rw [hi]
      simp
  · intro b
    let A := LinearMap.toMatrix b (Pi.basisFun ℝ (Fin (finrank ℝ M))) g.toLinearEquiv.toLinearMap
    have hA (i j : Fin (finrank ℝ M)) : A i j = g (b j) i := by
      simp only [A, LinearMap.toMatrix_apply, Pi.basisFun_repr, LinearEquiv.coe_coe,
        QuadraticMap.IsometryEquiv.coe_toLinearEquiv]
    have hmat : B.toMatrix b = A.transpose * Matrix.diagonal w * A := by
      rw [← hform, toMatrix_comp (Pi.basisFun ℝ (Fin (finrank ℝ M))) b]
      simp only [D, toMatrix_basisFun, toMatrix'_toBilin']
      rfl
    have hgram : Matrix.gram ℝ (fun i => e (b i)) = A.transpose * A := by
      ext i j
      simp only [Matrix.gram_apply, he, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Matrix.mul_apply, Matrix.transpose_apply, hA]
      apply Finset.sum_congr rfl
      intro k _
      ring
    have hdetD : |(Matrix.diagonal w).det| = 1 := by
      rw [Matrix.det_diagonal, Finset.abs_prod]
      convert Finset.prod_const_one using 1
      apply Finset.prod_congr rfl
      intro i _
      rcases hw i with hi | hi <;> simp [hi]
    rw [hgram, hmat, Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul,
      Matrix.det_mul, Matrix.det_transpose, abs_mul, abs_mul, hdetD, mul_one]
    nlinarith [sq_abs A.det]

end LinearMap.BilinForm
