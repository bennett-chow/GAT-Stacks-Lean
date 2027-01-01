/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.InnerProductSpace.BoundedOrthonormalFamily
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order

/-! # Bounded orthonormal combinations for a semidefinite Gram form

A Gram realization permits quantitative selection even when the original
energy pairing has a nontrivial kernel. No positive-definiteness premise
or choice of representatives modulo that kernel is needed.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators MatrixOrder ComplexOrder

namespace Matrix

/-- Every finite positive semidefinite matrix is the Gram matrix of actual
Euclidean vectors, including singular matrices and empty index types. -/
theorem PosSemidef.exists_gram_realization {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    {G : Matrix ι ι 𝕜} (hG : G.PosSemidef) :
    ∃ v : ι → EuclideanSpace 𝕜 ι, gram 𝕜 v = G := by
  classical
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hG.nonneg
  refine ⟨fun i => WithLp.toLp 2 (fun j => B j i), ?_⟩
  rw [hB]
  ext i j
  simp only [gram_apply, EuclideanSpace.inner_toLp_toLp, dotProduct, Pi.star_apply,
    star_eq_conjTranspose, mul_apply, conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

/-- A sufficiently large bounded separated Gram family admits orthonormal
coefficient combinations. The conclusion is the exact Gram normalization
of those coefficients, not merely orthonormality of auxiliary vectors. -/
theorem PosSemidef.exists_bounded_orthonormal_combinations
    {ι : Type*} [Fintype ι] {G : Matrix ι ι ℝ} (hG : G.PosSemidef)
    {A ℓ : ℝ} (k : ℕ) (hA : 0 < A) (hℓ : 0 < ℓ)
    (hdiag : ∀ i, G i i ≤ A ^ 2)
    (hsep : Pairwise (fun i j => ℓ ^ 2 ≤ G i i + G j j - 2 * G i j))
    (hcard : Nat.ceil ((16 * A / ℓ + 1) ^ k) < Fintype.card ι) :
    ∃ a : Fin (k + 1) → ι → ℝ,
      (∀ l m, ∑ i, ∑ j, a l i * a m j * G i j = if l = m then 1 else 0) ∧
      ∀ l i, |a l i| ≤ InnerProductSpace.orthonormalCoefficientBound A ℓ (k + 1) := by
  classical
  obtain ⟨v, hv⟩ := hG.exists_gram_realization
  have hinner (i j : ι) : inner ℝ (v i) (v j) = G i j := congrFun (congrFun hv i) j
  have hnorm (i : ι) : ‖v i‖ ^ 2 = G i i := by
    rw [← real_inner_self_eq_norm_sq, hinner]
  have hbound (i : ι) : ‖v i‖ ≤ A := by
    nlinarith only [hnorm i, hdiag i, norm_nonneg (v i), hA]
  have hdist : Pairwise (fun i j => ℓ ≤ dist (v i) (v j)) := by
    intro i j hij
    have he : dist (v i) (v j) ^ 2 = G i i + G j j - 2 * G i j := by
      rw [dist_eq_norm, norm_sub_sq_real, hnorm, hnorm, hinner]
      ring
    nlinarith only [he, hsep hij, dist_nonneg (x := v i) (y := v j), hℓ]
  obtain ⟨a, ha, hab⟩ := InnerProductSpace.exists_orthonormal_combinations_of_card_lt
    k hA hℓ hbound hdist hcard
  refine ⟨a, ?_, hab⟩
  intro l m
  have he := (orthonormal_iff_ite.mp ha) l m
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial, hinner, Finset.mul_sum] at he
  rw [Finset.sum_comm] at he
  convert he using 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end Matrix
