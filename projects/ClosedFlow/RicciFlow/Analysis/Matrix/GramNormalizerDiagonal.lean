/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Matrix.LowerTriangularGramNormalizer

/-! Sharp diagonal lower bound for a positive lower Gram normalizer. -/

namespace RicciFlow.Analysis.Matrix

/-- Each diagonal entry of an actual positive lower Gram normalizer is at least
its Gram diagonal's reciprocal square root, in every finite size. The inverse
row-square identity makes the Gram diagonal strictly positive at every index.
This is the finite-matrix estimate in Bamler III, arXiv:2009.03243v2,
`RF-30-arxiv-2.tex`, proof of `Prop_Transformation_Theorem` after `eq_ONB_y`.
The inverse is lower triangular; its transpose is upper triangular. -/
theorem positiveLowerGramNormalizer_diagonal_lower_bound
    {k : ℕ} {G A : _root_.Matrix (Fin k) (Fin k) ℝ}
    (hA : IsPositiveLowerGramNormalizer G A) (i : Fin k) :
    (Real.sqrt (G i i))⁻¹ ≤ A i i := by
  classical
  let := invertibleOfRightInverse A (G * A.transpose)
    (by simpa only [_root_.Matrix.mul_assoc] using hA.2.2)
  have hl : (A⁻¹).IsLowerTriangular :=
    _root_.Matrix.blockTriangular_inv_of_blockTriangular hA.1
  have hd : (A⁻¹) i i = (A i i)⁻¹ := by
    have he := congrArg (fun M : _root_.Matrix (Fin k) (Fin k) ℝ => M i i)
      (_root_.Matrix.mul_inv_of_invertible A)
    have hm : (A * A⁻¹) i i = A i i * (A⁻¹) i i := by
      change ∑ j, A i j * (A⁻¹) j i = _
      apply Finset.sum_eq_single i
      · intro j _ hji
        rcases lt_or_gt_of_ne hji with h | h
        · rw [hl h, mul_zero]
        · rw [hA.1 h, zero_mul]
      · simp
    rw [hm, _root_.Matrix.one_apply_eq] at he
    exact ((mul_eq_one_iff_inv_eq₀ (ne_of_gt (hA.2.1 i))).mp he).symm
  have hg : G = A⁻¹ * (A⁻¹).transpose := by
    have he := congrArg
      (fun M : _root_.Matrix (Fin k) (Fin k) ℝ => A⁻¹ * M * A.transpose⁻¹) hA.2.2
    simpa only [_root_.Matrix.mul_assoc,
      _root_.Matrix.inv_mul_cancel_left_of_invertible,
      _root_.Matrix.mul_inv_cancel_right_of_invertible,
      _root_.Matrix.mul_inv_of_invertible, _root_.Matrix.one_mul,
      _root_.Matrix.mul_one, _root_.Matrix.transpose_nonsing_inv] using he
  have hs : ((A⁻¹) i i) ^ 2 ≤ G i i := by
    rw [hg]
    change ((A⁻¹) i i) ^ 2 ≤ ∑ j, (A⁻¹) i j * (A⁻¹) i j
    simpa only [pow_two] using
      (Finset.single_le_sum (fun j _ => mul_self_nonneg ((A⁻¹) i j))
        (Finset.mem_univ i))
  have hp : 0 < (A⁻¹) i i := by rw [hd]; exact inv_pos.mpr (hA.2.1 i)
  have hG : 0 < G i i := (sq_pos_of_pos hp).trans_le hs
  have hr : (A i i)⁻¹ ≤ Real.sqrt (G i i) := by
    rw [← hd]
    exact Real.le_sqrt_of_sq_le hs
  exact (inv_le_comm₀ (Real.sqrt_pos.mpr hG) (hA.2.1 i)).mpr hr

end RicciFlow.Analysis.Matrix
