/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.Orthogonal.FiniteHomStability
import RicciFlow.Analysis.Matrix.FrobeniusOperator

/-! # Uniform correction in the original operator norm

Isometric coordinates transport the matrix stability theorem to any real
inner-product model. The threshold is chosen before that model and before the
finite group. The Frobenius conversion is explicit and dimension-dependent;
the conclusion uses the original model operator norm.
-/

noncomputable section
open scoped Matrix.Norms.L2Operator
namespace LinearIsometryEquiv
universe u v

private def isometryMatrixCoordinates {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (E ≃ₗᵢ[ℝ] E) ≃* Matrix.orthogonalGroup (Fin n) ℝ :=
  MulEquiv.trans
    { toFun := fun U => (e.symm.trans U).trans e
      invFun := fun U => (e.trans U).trans e.symm
      left_inv := by intro U; ext x; simp
      right_inv := by intro U; ext x; simp
      map_mul' := by intro U V; ext x; simp }
    Matrix.orthogonalLinearIsometryEquiv.symm

private theorem isometryMatrixCoordinates_norm_sub {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (U V : E ≃ₗᵢ[ℝ] E) :
    ‖(isometryMatrixCoordinates e U : Matrix (Fin n) (Fin n) ℝ) -
      (isometryMatrixCoordinates e V : Matrix (Fin n) (Fin n) ℝ)‖ =
      ‖U.toContinuousLinearEquiv.toContinuousLinearMap -
        V.toContinuousLinearEquiv.toContinuousLinearMap‖ := by
  let A := e.toContinuousLinearEquiv.conjContinuousAlgEquiv
  have hnorm (L : E →L[ℝ] E) : ‖A L‖ = ‖L‖ := by
    change ‖(e : E →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
      (L.comp (e.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] E))‖ = ‖L‖
    simp only [ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
      ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
  have hcoords (L : E ≃ₗᵢ[ℝ] E) :
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (isometryMatrixCoordinates e L : Matrix (Fin n) (Fin n) ℝ) =
        A L.toContinuousLinearEquiv.toContinuousLinearMap := by
    rw [← Matrix.orthogonalLinearIsometryEquiv_toCLM]
    change (Matrix.orthogonalLinearIsometryEquiv
      (Matrix.orthogonalLinearIsometryEquiv.symm ((e.symm.trans L).trans e))
        ).toContinuousLinearEquiv.toContinuousLinearMap = _
    rw [Matrix.orthogonalLinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [Matrix.cstar_norm_def, _root_.map_sub, hcoords, hcoords, ← _root_.map_sub A, hnorm]

private theorem isometryMatrixCoordinates_frobenius_sub_le
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (U V : E ≃ₗᵢ[ℝ] E) :
    Matrix.frobeniusNorm ((isometryMatrixCoordinates e U : Matrix (Fin n) (Fin n) ℝ) -
      (isometryMatrixCoordinates e V : Matrix (Fin n) (Fin n) ℝ)) ≤
      max 1 (Real.sqrt n) * ‖U.toContinuousLinearEquiv.toContinuousLinearMap -
        V.toContinuousLinearEquiv.toContinuousLinearMap‖ := by
  have hh := Matrix.frobeniusNorm_le_sqrt_card_mul_l2_opNorm
    ((isometryMatrixCoordinates e U : Matrix (Fin n) (Fin n) ℝ) -
      (isometryMatrixCoordinates e V : Matrix (Fin n) (Fin n) ℝ))
  rw [isometryMatrixCoordinates_norm_sub] at hh
  simp only [Fintype.card_fin] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right 1 (Real.sqrt n)) (norm_nonneg _))

/-- Dimension- and order-uniform correction of separated finite almost
representations, with both the defect and the accuracy in the original
operator norm. Isometric coordinates introduce no hidden norm changes. -/
theorem exists_uniform_near_isometryHom (n N : ℕ) {δ σ : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) :
    ∃ ε > 0, ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
      (E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) →
      ∀ (G : Type v) [Group G] [Finite G], Nat.card G ≤ N →
      ∀ f : G → E ≃ₗᵢ[ℝ] E,
        (∀ a b, a ≠ b → σ ≤
          ‖(f a).toContinuousLinearEquiv.toContinuousLinearMap -
            (f b).toContinuousLinearEquiv.toContinuousLinearMap‖) →
        (∀ a b, ‖(f (a * b)).toContinuousLinearEquiv.toContinuousLinearMap -
          (f a * f b).toContinuousLinearEquiv.toContinuousLinearMap‖ < ε) →
        ∃ j : G →* (E ≃ₗᵢ[ℝ] E), Function.Injective j ∧ ∀ a,
          ‖(f a).toContinuousLinearEquiv.toContinuousLinearMap -
            (j a).toContinuousLinearEquiv.toContinuousLinearMap‖ < δ := by
  let C : ℝ := max 1 (Real.sqrt n)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨ε, hε, hspec⟩ := Matrix.exists_uniform_near_orthogonalHom.{v} n N hδ hσ
  refine ⟨ε / C, div_pos hε hC, ?_⟩
  intro E _ _ e G _ _ hcard f hsep hdef
  let F := isometryMatrixCoordinates e
  let fM := fun a => F (f a)
  have hsepM : ∀ a b, a ≠ b → σ ≤ Matrix.frobeniusNorm
      ((fM a : Matrix (Fin n) (Fin n) ℝ) - (fM b : Matrix (Fin n) (Fin n) ℝ)) := by
    intro a b hab
    have hh := Matrix.l2_opNorm_le_frobeniusNorm
      ((fM a : Matrix (Fin n) (Fin n) ℝ) - (fM b : Matrix (Fin n) (Fin n) ℝ))
    rw [isometryMatrixCoordinates_norm_sub] at hh
    exact (hsep a b hab).trans hh
  have hdefM : ∀ a b, Matrix.frobeniusNorm
      ((fM (a * b) : Matrix (Fin n) (Fin n) ℝ) -
        (fM a : Matrix (Fin n) (Fin n) ℝ) * (fM b : Matrix (Fin n) (Fin n) ℝ)) < ε := by
    intro a b
    have hh := isometryMatrixCoordinates_frobenius_sub_le e (f (a * b)) (f a * f b)
    have hprod : (fM a : Matrix (Fin n) (Fin n) ℝ) *
        (fM b : Matrix (Fin n) (Fin n) ℝ) =
        (F (f a * f b) : Matrix (Fin n) (Fin n) ℝ) := by
      rw [map_mul]
      rfl
    rw [← hprod] at hh
    have hh' := mul_lt_mul_of_pos_left (hdef a b) hC
    have hcε : C * (ε / C) = ε := mul_div_cancel₀ ε hC.ne'
    rw [hcε] at hh'
    exact hh.trans_lt hh'
  obtain ⟨jM, hinj, hj⟩ := hspec G hcard fM hsepM hdefM
  let j : G →* (E ≃ₗᵢ[ℝ] E) := F.symm.toMonoidHom.comp jM
  refine ⟨j, F.symm.injective.comp hinj, ?_⟩
  intro a
  have hh := (Matrix.l2_opNorm_le_frobeniusNorm
    ((fM a : Matrix (Fin n) (Fin n) ℝ) - (jM a : Matrix (Fin n) (Fin n) ℝ))).trans_lt (hj a)
  have hjcoord : F (j a) = jM a := F.apply_symm_apply _
  rw [← hjcoord, isometryMatrixCoordinates_norm_sub] at hh
  exact hh

end LinearIsometryEquiv
