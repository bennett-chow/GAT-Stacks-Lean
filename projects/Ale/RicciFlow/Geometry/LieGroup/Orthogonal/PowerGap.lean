/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.InnerProductSpace.UnipotentIsometry
import RicciFlow.Analysis.Matrix.OrthogonalCompact
import RicciFlow.Geometry.LieGroup.Orthogonal.Matrix
import Mathlib.Topology.Order.Compact

/-! # A uniform positive lower bound for powers of an orthogonal defect

Compactness gives the constant before the orthogonal matrix is selected.
The norm is the existing Euclidean operator norm. Empty constrained sets,
including dimension zero, require no exceptional assumptions.
-/

noncomputable section
open Set
open scoped Matrix.Norms.L2Operator
namespace Matrix

private theorem orthogonal_eq_one_of_one_sub_pow_eq_zero {n : ℕ}
    (U : orthogonalGroup (Fin n) ℝ) {d : ℕ}
    (h : (1 - (U : Matrix (Fin n) (Fin n) ℝ)) ^ d = 0) : U = 1 := by
  have hh : orthogonalLinearIsometryEquiv U = 1 := by
    apply LinearIsometryEquiv.eq_one_of_one_sub_pow_eq_zero (d := d)
    have hm := congrArg (toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) h
    simpa only [map_pow, map_sub, map_one, map_zero,
      ← orthogonalLinearIsometryEquiv_toCLM, ContinuousLinearMap.one_def] using hm
  exact orthogonalLinearIsometryEquiv.injective (by simpa only [map_one] using hh)

private theorem exists_one_sub_pow_lower_bound (n d : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ c : ℝ, 0 < c ∧ ∀ U : orthogonalGroup (Fin n) ℝ,
      θ ≤ ‖(U : Matrix (Fin n) (Fin n) ℝ) - 1‖ →
        c ≤ ‖(1 - (U : Matrix (Fin n) (Fin n) ℝ)) ^ d‖ := by
  let S : Set (orthogonalGroup (Fin n) ℝ) := {U | θ ≤ ‖(U : Matrix (Fin n) (Fin n) ℝ) - 1‖}
  have hS : IsCompact S := (isClosed_le continuous_const
    (continuous_subtype_val.sub continuous_const).norm).isCompact
  have hp (U : orthogonalGroup (Fin n) ℝ) (hU : U ∈ S) :
      0 < ‖(1 - (U : Matrix (Fin n) (Fin n) ℝ)) ^ d‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have he := orthogonal_eq_one_of_one_sub_pow_eq_zero U hz
    subst U
    change θ ≤ ‖(1 : Matrix (Fin n) (Fin n) ℝ) - 1‖ at hU
    simp only [sub_self, norm_zero] at hU
    exact hθ.not_ge hU
  by_cases hne : S.Nonempty
  · obtain ⟨U, hU, hmin⟩ := hS.exists_isMinOn hne
      (show ContinuousOn (fun V : orthogonalGroup (Fin n) ℝ =>
        ‖(1 - (V : Matrix (Fin n) (Fin n) ℝ)) ^ d‖) S from by fun_prop)
    exact ⟨_, hp U hU, fun V hV => hmin hV⟩
  · exact ⟨1, zero_lt_one, fun U hU => False.elim (hne ⟨U, hU⟩)⟩

/-- Uniform positive lower bound for every positive defect power through D.
The constant depends only on n, D and the positive separation theta. -/
theorem exists_uniform_one_sub_pow_lower_bound (n D : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ c : ℝ, 0 < c ∧ ∀ U : orthogonalGroup (Fin n) ℝ,
      θ ≤ ‖(U : Matrix (Fin n) (Fin n) ℝ) - 1‖ →
      ∀ d : ℕ, 1 ≤ d → d ≤ D →
        c ≤ ‖(1 - (U : Matrix (Fin n) (Fin n) ℝ)) ^ d‖ := by
  induction D with
  | zero => exact ⟨1, zero_lt_one, fun _ _ _ hd hdD => False.elim (by omega)⟩
  | succ D ih =>
    obtain ⟨c, hc, hbound⟩ := ih
    obtain ⟨b, hb, hlast⟩ := exists_one_sub_pow_lower_bound n (D + 1) hθ
    refine ⟨min c b, lt_min hc hb, ?_⟩
    intro U hU d hd hdD
    by_cases hsmall : d ≤ D
    · exact (min_le_left _ _).trans (hbound U hU d hd hsmall)
    · have he : d = D + 1 := by omega
      subst d
      exact (min_le_right _ _).trans (hlast U hU)

end Matrix

namespace LinearIsometryEquiv
universe u

/-- A common positive lower bound is selected before the model space,
isometric coordinates and orthogonal operator. All norms are the original
operator norms, and powers mean composition of the identity defect. -/
theorem exists_uniform_one_sub_pow_opNorm_lower_bound (n D : ℕ)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
      (E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) → ∀ U : E ≃ₗᵢ[ℝ] E,
        θ ≤ ‖U.toContinuousLinearEquiv.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ →
        ∀ d : ℕ, 1 ≤ d → d ≤ D →
          c ≤ ‖(ContinuousLinearMap.id ℝ E -
            U.toContinuousLinearEquiv.toContinuousLinearMap) ^ d‖ := by
  obtain ⟨c, hc, hbound⟩ := Matrix.exists_uniform_one_sub_pow_lower_bound n D hθ
  refine ⟨c, hc, ?_⟩
  intro E _ _ e U hU d hd hdD
  let T := (e.symm.trans U).trans e
  let B := Matrix.orthogonalLinearIsometryEquiv.symm T
  let A := e.toContinuousLinearEquiv.conjContinuousAlgEquiv
  have hnorm (V : E →L[ℝ] E) : ‖A V‖ = ‖V‖ := by
    change ‖(e : E →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
      (V.comp (e.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] E))‖ = ‖V‖
    simp only [ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
      ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
  have hB : Matrix.toEuclideanCLM (𝕜 := ℝ) (B : Matrix (Fin n) (Fin n) ℝ) =
      A U.toContinuousLinearEquiv.toContinuousLinearMap := by
    rw [← Matrix.orthogonalLinearIsometryEquiv_toCLM]
    change (Matrix.orthogonalLinearIsometryEquiv
      (Matrix.orthogonalLinearIsometryEquiv.symm T)).toContinuousLinearEquiv.toContinuousLinearMap =
        _
    rw [Matrix.orthogonalLinearIsometryEquiv.apply_symm_apply]
    rfl
  have hsep : ‖(B : Matrix (Fin n) (Fin n) ℝ) - 1‖ =
      ‖U.toContinuousLinearEquiv.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ := by
    rw [Matrix.cstar_norm_def, _root_.map_sub, _root_.map_one, hB,
      ← _root_.map_one A, ← _root_.map_sub A, hnorm, ContinuousLinearMap.one_def]
  have hpow : ‖(1 - (B : Matrix (Fin n) (Fin n) ℝ)) ^ d‖ =
      ‖(ContinuousLinearMap.id ℝ E - U.toContinuousLinearEquiv.toContinuousLinearMap) ^ d‖ := by
    rw [Matrix.cstar_norm_def, _root_.map_pow, _root_.map_sub, _root_.map_one, hB,
      ← _root_.map_one A, ← _root_.map_sub A, ← _root_.map_pow A, hnorm,
      ContinuousLinearMap.one_def]
  rw [← hpow]
  exact hbound B (hsep ▸ hU) d hd hdD

end LinearIsometryEquiv
