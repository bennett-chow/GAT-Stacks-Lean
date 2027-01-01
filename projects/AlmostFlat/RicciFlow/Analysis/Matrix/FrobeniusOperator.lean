/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Matrix.FrobeniusColumns
import RicciFlow.Geometry.LieGroup.Orthogonal.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Explicit operator-to-Frobenius conversion

The square root of the dimension is the only loss. This converts actual
parallel-transport operator estimates to the chord metric used for clusters.
-/

noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Frobenius norm is at most square-root dimension times the Euclidean
operator norm, including dimension zero. -/
theorem frobeniusNorm_le_sqrt_card_mul_l2_opNorm (A : Matrix n n ℝ) :
    frobeniusNorm A ≤ Real.sqrt (Fintype.card n) * ‖A‖ := by
  have hc (i : n) : ‖toEuclideanCLM (𝕜 := ℝ) A (EuclideanSpace.single i 1)‖ ≤ ‖A‖ := by
    have h := (toEuclideanCLM (𝕜 := ℝ) A).le_opNorm (EuclideanSpace.single i 1)
    simpa only [PiLp.norm_single, norm_one, mul_one, ← cstar_norm_def] using h
  have hs : frobeniusNorm A ^ 2 ≤ (Fintype.card n : ℝ) * ‖A‖^2 := by
    rw [frobeniusNorm_sq_eq_sum_norm_columns]
    calc
      _ ≤ ∑ _i : n, ‖A‖^2 := Finset.sum_le_sum (fun i _ => by gcongr; exact hc i)
      _ = _ := by simp
  have hroot := Real.sq_sqrt (Nat.cast_nonneg (Fintype.card n) : (0 : ℝ) ≤ _)
  have hp : 0 ≤ Real.sqrt (Fintype.card n) * ‖A‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  nlinarith [frobeniusNorm_nonneg A]

/-- The same bound for the actual matrix of a continuous linear operator. -/
theorem frobeniusNorm_matrix_le_sqrt_card_mul_opNorm
    (L : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) :
    frobeniusNorm (euclideanCLMEquiv.symm L) ≤ Real.sqrt (Fintype.card n) * ‖L‖ := by
  have h := frobeniusNorm_le_sqrt_card_mul_l2_opNorm (euclideanCLMEquiv.symm L)
  rw [cstar_norm_def] at h
  change frobeniusNorm (euclideanCLMEquiv.symm L) ≤
    Real.sqrt (Fintype.card n) * ‖euclideanCLMEquiv (euclideanCLMEquiv.symm L)‖ at h
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h

/-- A model operator displacement bound gives the exact matrix chord bound. -/
theorem frobeniusNorm_matrix_sub_one_le
    (L : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) {c : ℝ}
    (h : ‖L - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n)‖ ≤ c) :
    frobeniusNorm (euclideanCLMEquiv.symm L - 1) ≤ Real.sqrt (Fintype.card n) * c := by
  have hid : euclideanCLMEquiv.symm (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n)) = 1 := by
    apply euclideanCLMEquiv.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (map_one (toEuclideanCLM (n := n) (𝕜 := ℝ))).symm
  have hh := frobeniusNorm_matrix_le_sqrt_card_mul_opNorm
    (L - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n))
  rw [map_sub, hid] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))

/-- The same chord bound in any isometric Euclidean coordinates, in particular
the coordinates of any orthonormal basis. No dimension-dependent change of
norm is hidden in the coordinate map. -/
theorem frobeniusNorm_conjugate_matrix_sub_one_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) (L : E →L[ℝ] E) {c : ℝ}
    (h : ‖L - ContinuousLinearMap.id ℝ E‖ ≤ c) :
    frobeniusNorm (euclideanCLMEquiv.symm (e.conjStarAlgEquiv L) - 1) ≤
      Real.sqrt (Fintype.card n) * c := by
  apply frobeniusNorm_matrix_sub_one_le
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans h)
  intro x
  change ‖e (L (e.symm x)) - x‖ ≤ c * ‖x‖
  calc
    _ = ‖L (e.symm x) - e.symm x‖ := by
      rw [← e.norm_map (L (e.symm x) - e.symm x), map_sub, e.apply_symm_apply]
    _ ≤ c * ‖e.symm x‖ :=
      ((L - ContinuousLinearMap.id ℝ E).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    _ = _ := by rw [e.symm.norm_map]

end Matrix
