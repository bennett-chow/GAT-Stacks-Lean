/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.Orthogonal.SmallPower
import RicciFlow.Analysis.Matrix.PolarBounds

/-! # A common small-power bound in arbitrary isometric Euclidean coordinates -/

noncomputable section
open scoped Matrix.Norms.L2Operator
namespace LinearIsometryEquiv
universe u

/-- The positive exponent bound is chosen before the model inner-product space,
the isometric coordinates, and the orthogonal operator. -/
theorem exists_uniform_positive_pow_opNorm_lt (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
      (E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) → ∀ A : E ≃ₗᵢ[ℝ] E,
        ∃ k : ℕ, 0 < k ∧ k ≤ N ∧
          ‖(A ^ k).toContinuousLinearEquiv.toContinuousLinearMap -
            ContinuousLinearMap.id ℝ E‖ < ε := by
  obtain ⟨N, hN, hreturn⟩ := Matrix.exists_uniform_positive_pow_frobenius_lt n hε
  refine ⟨N, hN, ?_⟩
  intro E _ _ e A
  let T : (E ≃ₗᵢ[ℝ] E) →*
      (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :=
    { toFun L := (e.symm.trans L).trans e
      map_one' := by ext x; simp
      map_mul' L K := by ext x; simp }
  let B := Matrix.orthogonalLinearIsometryEquiv.symm (T A)
  obtain ⟨k, hk, hkN, hBk⟩ := hreturn B
  have hTk : Matrix.orthogonalLinearIsometryEquiv (B ^ k) = T (A ^ k) := by
    rw [map_pow, map_pow]
    exact congrArg (fun L => L ^ k)
      (Matrix.orthogonalLinearIsometryEquiv.apply_symm_apply (T A))
  have hmatrix : ‖(T (A ^ k)).toContinuousLinearEquiv.toContinuousLinearMap -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ < ε := by
    rw [← hTk, Matrix.orthogonalLinearIsometryEquiv_toCLM]
    have hb := (Matrix.l2_opNorm_le_frobeniusNorm
      (((B ^ k : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) - 1)).trans_lt hBk
    rw [Matrix.cstar_norm_def, _root_.map_sub, _root_.map_one] at hb
    exact hb
  refine ⟨k, hk, hkN, lt_of_le_of_lt ?_ hmatrix⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have hh := ((T (A ^ k)).toContinuousLinearEquiv.toContinuousLinearMap -
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).le_opNorm (e v)
  change ‖e ((A ^ k) (e.symm (e v))) - e v‖ ≤ _ at hh
  rw [e.symm_apply_apply, ← map_sub, e.norm_map, e.norm_map] at hh
  exact hh

end LinearIsometryEquiv
