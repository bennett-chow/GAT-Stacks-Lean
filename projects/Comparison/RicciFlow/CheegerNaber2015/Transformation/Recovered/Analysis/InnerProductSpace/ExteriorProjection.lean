/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.InnerProductSpace.ExteriorBounds
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Exterior-product volume and the canonical orthogonal residual, including degenerate bases. -/
noncomputable section
namespace exteriorPower
open Finset Matrix
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

/-- The volume of a parallelepiped is its base volume times the orthogonal
height, including linearly dependent bases. -/
theorem norm_ιMulti_cons_eq_norm_sub_starProjection_mul (u : Fin n → E) (w : E) :
    ‖ιMulti ℝ (n + 1) (Fin.cons w u)‖ =
      ‖w - (Submodule.span ℝ (Set.range u)).starProjection w‖ * ‖ιMulti ℝ n u‖ := by
  classical
  let S := Submodule.span ℝ (Set.range u)
  let p := S.starProjection w
  let r := w - p
  have hp : p ∈ S := S.starProjection_apply_mem w
  have hz : ιMulti ℝ (n + 1) (Fin.cons p u) = 0 := by
    apply AlternatingMap.map_linearDependent
    intro h
    exact (linearIndependent_finCons.mp h).2 hp
  have heq : ιMulti ℝ (n + 1) (Fin.cons w u) = ιMulti ℝ (n + 1) (Fin.cons r u) := by
    have hh := (ιMulti ℝ (n + 1)).map_vecCons_add u r p
    change ιMulti ℝ (n + 1) (Fin.cons (r + p) u) =
      ιMulti ℝ (n + 1) (Fin.cons r u) + ιMulti ℝ (n + 1) (Fin.cons p u) at hh
    have hr : r + p = w := sub_add_cancel w p
    rw [hr, hz, add_zero] at hh
    exact hh
  have horth (j : Fin n) : inner ℝ r (u j) = 0 :=
    S.starProjection_inner_eq_zero w (u j) (Submodule.subset_span ⟨j, rfl⟩)
  let G := Matrix.gram ℝ (Fin.cons r u)
  have hrow (j : Fin n) : G 0 j.succ = 0 := by
    simpa only [G, Matrix.gram_apply, Fin.cons_zero, Fin.cons_succ] using horth j
  have hminor : G.submatrix Fin.succ (0 : Fin (n + 1)).succAbove = Matrix.gram ℝ u := by
    ext i j
    simp [G, Matrix.gram_apply, Matrix.submatrix_apply]
  have hdet : G.det = ‖r‖ ^ 2 * (Matrix.gram ℝ u).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, hminor, hrow, mul_zero, zero_mul,
      sum_const_zero, add_zero]
    congr 1
    exact real_inner_self_eq_norm_sq r
  rw [heq]
  change ‖ιMulti ℝ (n + 1) (Fin.cons r u)‖ = ‖r‖ * ‖ιMulti ℝ n u‖
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [← real_inner_self_eq_norm_sq, inner_ιMulti_self, hdet, mul_pow,
    ← real_inner_self_eq_norm_sq (ιMulti ℝ n u), inner_ιMulti_self]

/-- Both exterior-volume errors control the residual-length error without
any division by a possibly zero base volume. -/
theorem abs_norm_sub_starProjection_sub_one_le_exterior_errors
    (u : Fin n → E) (w : E) :
    |‖w - (Submodule.span ℝ (Set.range u)).starProjection w‖ - 1| ≤
      |‖ιMulti ℝ (n + 1) (Fin.cons w u)‖ - 1| +
        ‖w‖ * |‖ιMulti ℝ n u‖ - 1| := by
  let S := Submodule.span ℝ (Set.range u)
  let r := ‖w - S.starProjection w‖
  let b := ‖ιMulti ℝ n u‖
  have hr : 0 ≤ r := norm_nonneg _
  have hle : r ≤ ‖w‖ := by
    change ‖w - S.starProjection w‖ ≤ ‖w‖
    rw [← S.starProjection_orthogonal_val w]
    exact Sᗮ.norm_starProjection_apply_le w
  rw [norm_ιMulti_cons_eq_norm_sub_starProjection_mul]
  change |r - 1| ≤ |r * b - 1| + ‖w‖ * |b - 1|
  have hid : r - 1 = (r * b - 1) - r * (b - 1) := by ring
  calc
    |r - 1| ≤ |r * b - 1| + |r * (b - 1)| := by
      rw [hid]
      exact abs_sub _ _
    _ = |r * b - 1| + r * |b - 1| := by rw [abs_mul, abs_of_nonneg hr]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hle (abs_nonneg _))

end exteriorPower

