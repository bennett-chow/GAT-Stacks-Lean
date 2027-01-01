/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.LinearAlgebra.PositiveTrace
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.InnerProductSpace.ExteriorBounds

/-! Actual exterior action lower bounds, including dependent vector families. -/
noncomputable section
open scoped BigOperators
namespace exteriorPower
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {k : ℕ}

omit [FiniteDimensional ℝ E] in
/-- The matrix of a positive symmetric operator on any finite family is positive semidefinite. -/
theorem posSemidef_inner_operator_matrix (v : Fin k → E) (T : E →ₗ[ℝ] E)
    (hTs : T.IsSymmetric) (hT : ∀ x, 0 ≤ inner ℝ (T x) x) :
    (Matrix.of fun i j => inner ℝ (T (v j)) (v i)).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    rw [hTs, real_inner_comm]
  · intro x
    have hh := hT (∑ j, x j • v j)
    simpa only [map_sum, map_smul, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, dotProduct, Matrix.mulVec,
      Matrix.of_apply, Pi.star_apply, star_trivial, Finset.mul_sum,
      mul_assoc, mul_comm, mul_left_comm] using hh

/-- A positive symmetric operator has a nonnegative actual decomposable exterior contraction. -/
theorem inner_sum_ιMulti_update_nonneg (v : Fin k → E) (T : E →ₗ[ℝ] E)
    (hTs : T.IsSymmetric) (hT : ∀ x, 0 ≤ inner ℝ (T x) x) :
    0 ≤ inner ℝ (∑ j, ιMulti ℝ k (Function.update v j (T (v j)))) (ιMulti ℝ k v) := by
  classical
  by_cases hv : LinearIndependent ℝ v
  · let G := Matrix.gram ℝ v
    let B := Matrix.of fun i j => inner ℝ (T (v j)) (v i)
    have hG : G.PosDef := Matrix.posDef_gram_of_linearIndependent hv
    have hB : B.PosSemidef := posSemidef_inner_operator_matrix v T hTs hT
    have heq (j : Fin k) :
        (Matrix.of fun i l => inner ℝ (Function.update v j (T (v j)) l) (v i)) =
        G.updateCol j (fun i => B i j) := by
      ext i l
      by_cases hl : l = j
      · subst l
        simp [B]
      · simp [Matrix.updateCol, hl, G, Matrix.gram_apply, real_inner_comm]
    rw [sum_inner]
    simp_rw [inner_ιMulti_ιMulti, heq]
    rw [Matrix.sum_det_updateCol_eq_trace]
    exact Matrix.trace_mul_nonneg_of_posSemidef
      (Matrix.posSemidef_adjugate_of_posDef hG) hB
  · simp [(ιMulti ℝ k).map_linearDependent v hv]
/-- A symmetric quadratic lower bound induces the sharp decomposable exterior lower bound. -/
theorem inner_sum_ιMulti_update_ge (v : Fin k → E) (T : E →ₗ[ℝ] E)
    (hTs : T.IsSymmetric) {κ : ℝ} (hT : ∀ x, -κ * ‖x‖ ^ 2 ≤ inner ℝ (T x) x) :
    -(k : ℝ) * κ * ‖ιMulti ℝ k v‖ ^ 2 ≤
      inner ℝ (∑ j, ιMulti ℝ k (Function.update v j (T (v j)))) (ιMulti ℝ k v) := by
  classical
  let S : E →ₗ[ℝ] E := T + κ • LinearMap.id
  have hSs : S.IsSymmetric := hTs.add (LinearMap.IsSymmetric.smul (by simp) .id)
  have hS : ∀ x, 0 ≤ inner ℝ (S x) x := by
    intro x
    have hh := hT x
    simp only [S, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith
  have hh := inner_sum_ιMulti_update_nonneg v S hSs hS
  have heq (j : Fin k) : ιMulti ℝ k (Function.update v j (S (v j))) =
      ιMulti ℝ k (Function.update v j (T (v j))) + κ • ιMulti ℝ k v := by
    simp only [S, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [(ιMulti ℝ k).map_update_add, (ιMulti ℝ k).map_update_smul,
      Function.update_eq_self]
  simp_rw [heq] at hh
  rw [sum_inner] at hh ⊢
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hh
  linarith
/-- Pairing the actual exterior action with the normalized wedge retains the
Ricci lower bound, with normalization zero on dependent families. -/
theorem inner_sum_ιMulti_update_normalized_ge (v : Fin k → E) (T : E →ₗ[ℝ] E)
    (hTs : T.IsSymmetric) {κ : ℝ} (hT : ∀ x, -κ * ‖x‖ ^ 2 ≤ inner ℝ (T x) x) :
    -(k : ℝ) * κ * ‖ιMulti ℝ k v‖ ≤
      inner ℝ (∑ j, ιMulti ℝ k (Function.update v j (T (v j))))
        (‖ιMulti ℝ k v‖⁻¹ • ιMulti ℝ k v) := by
  by_cases hv : ιMulti ℝ k v = 0
  · simp [hv]
  have hq : 0 < ‖ιMulti ℝ k v‖ := norm_pos_iff.mpr hv
  rw [real_inner_smul_right, ← div_eq_inv_mul]
  apply (le_div_iff₀ hq).mpr
  have hh := inner_sum_ιMulti_update_ge v T hTs hT
  nlinarith
end exteriorPower
