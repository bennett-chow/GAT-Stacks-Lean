/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Covariance and Gram pairings under isometric changes of source and
target fibers. The identities apply pointwise to a bundle kernel and do
not require a global frame or a trivialization of the endpoint bundle. -/

noncomputable section
open scoped RealInnerProductSpace InnerProductSpace

namespace RicciFlow.Analysis

variable {V W V' W' : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [CompleteSpace W']

/-- Changing both fiber identifications by isometries conjugates P P* by
only the terminal isometry. The initial-fiber identification cancels. -/
theorem covariance_isometric_change (P : V →L[ℝ] W)
    (U : V ≃ₗᵢ[ℝ] V') (Z : W ≃ₗᵢ[ℝ] W') :
    let Q := (Z : W →L[ℝ] W').comp (P.comp (U.symm : V' →L[ℝ] V))
    Q.comp Q.adjoint = (Z : W →L[ℝ] W').comp
      ((P.comp P.adjoint).comp (Z.symm : W' →L[ℝ] W)) := by
  dsimp only
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm,
    LinearIsometryEquiv.symm_symm, ContinuousLinearMap.comp_apply]
  change Z (P (U.symm (U (P.adjoint (Z.symm v))))) = Z (P (P.adjoint (Z.symm v)))
  rw [U.symm_apply_apply]

/-- The adjoint Gram pairing is unchanged after corresponding source
vectors are identified by the terminal isometry. This is the pointwise
metric invariance underlying a bundle-kernel energy tensor. -/
theorem adjoint_gram_isometric_change (P : V →L[ℝ] W)
    (U : V ≃ₗᵢ[ℝ] V') (Z : W ≃ₗᵢ[ℝ] W') (a b : W) :
    let Q := (Z : W →L[ℝ] W').comp (P.comp (U.symm : V' →L[ℝ] V))
    ⟪Q.adjoint (Z a), Q.adjoint (Z b)⟫_ℝ = ⟪P.adjoint a, P.adjoint b⟫_ℝ := by
  dsimp only
  simp only [ContinuousLinearMap.adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm,
    LinearIsometryEquiv.symm_symm, ContinuousLinearMap.comp_apply]
  change ⟪U (P.adjoint (Z.symm (Z a))), U (P.adjoint (Z.symm (Z b)))⟫_ℝ = _
  rw [Z.symm_apply_apply, Z.symm_apply_apply, U.inner_map_map]

end RicciFlow.Analysis
