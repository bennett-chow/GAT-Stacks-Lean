/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.InnerProductSpace.LinearMap
import DifferentialGeometry.Topology.Manifold.OpenSubtype

/-! # Fixed linear isometries as actual open-ball diffeomorphisms

The derivative is the original continuous linear map, and the maps commute
with nested-ball inclusions. No manifold or joint action on the isometry group
is asserted. Nonpositive radii are allowed and give empty carriers.
-/

noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry
namespace LinearIsometryEquiv
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A fixed linear isometry equivalence restricts to a genuine smooth
self-diffeomorphism of every open ball about the origin. -/
def ballDiffeomorph (L : E ≃ₗᵢ[ℝ] E) (R : ℝ) :
    let U : TopologicalSpace.Opens E := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    U ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ U := by
  let U : TopologicalSpace.Opens E := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  let e : U ≃ U :=
    { toFun := fun x => ⟨L (x : E), by
        have h := x.property
        change dist (x : E) 0 < R at h
        change dist (L (x : E)) 0 < R
        simpa only [dist_zero_right, L.norm_map] using h⟩
      invFun := fun x => ⟨L.symm (x : E), by
        have h := x.property
        change dist (x : E) 0 < R at h
        change dist (L.symm (x : E)) 0 < R
        simpa only [dist_zero_right, L.symm.norm_map] using h⟩
      left_inv := fun x => Subtype.ext (L.symm_apply_apply (x : E))
      right_inv := fun x => Subtype.ext (L.apply_symm_apply (x : E)) }
  refine ⟨e, ?_, ?_⟩
  · apply (ContMDiff.subtypeVal_comp_iff U e).mp
    exact L.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_subtype_val
  · apply (ContMDiff.subtypeVal_comp_iff U e.symm).mp
    exact L.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_subtype_val

theorem ballDiffeomorph_apply (L : E ≃ₗᵢ[ℝ] E) (R : ℝ)
    (x : (⟨Metric.ball (0 : E) R, Metric.isOpen_ball⟩ : TopologicalSpace.Opens E)) :
    ((L.ballDiffeomorph R) x : E) = L (x : E) := rfl

/-- The identity linear isometry restricts to the identity diffeomorphism. -/
theorem ballDiffeomorph_refl (R : ℝ) :
    (LinearIsometryEquiv.refl ℝ E).ballDiffeomorph R = Diffeomorph.refl 𝓘(ℝ, E)
      (⟨Metric.ball (0 : E) R, Metric.isOpen_ball⟩ : TopologicalSpace.Opens E) ∞ := by
  ext x
  rfl

/-- Inversion of the restricted diffeomorphism is restriction of the inverse. -/
theorem ballDiffeomorph_symm (L : E ≃ₗᵢ[ℝ] E) (R : ℝ) :
    (L.ballDiffeomorph R).symm = L.symm.ballDiffeomorph R := by
  ext x
  rfl

/-- Composition is preserved by the actual restriction, including empty balls. -/
theorem ballDiffeomorph_trans (L K : E ≃ₗᵢ[ℝ] E) (R : ℝ) :
    (L.trans K).ballDiffeomorph R = (L.ballDiffeomorph R).trans (K.ballDiffeomorph R) := by
  ext x
  rfl

/-- The actual manifold derivative is the original continuous linear map
under the canonical self-model tangent identifications. -/
theorem mfderiv_ballDiffeomorph (L : E ≃ₗᵢ[ℝ] E) (R : ℝ)
    (x : (⟨Metric.ball (0 : E) R, Metric.isOpen_ball⟩ : TopologicalSpace.Opens E)) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (L.ballDiffeomorph R) x =
      L.toContinuousLinearEquiv.toContinuousLinearMap := by
  rw [← mfderiv_subtypeVal_comp]
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
    (fun y : (⟨Metric.ball (0 : E) R, Metric.isOpen_ball⟩ : TopologicalSpace.Opens E) =>
      L (y : E)) x = _
  rw [mfderiv_restrict_open, mfderiv_eq_fderiv]
  exact L.toContinuousLinearEquiv.toContinuousLinearMap.fderiv

/-- Restricting a fixed rotation commutes with the actual inclusion of a
smaller open ball into a larger one. -/
theorem ballDiffeomorph_inclusion (L : E ≃ₗᵢ[ℝ] E) {r R : ℝ} (h : r ≤ R) :
    let U : TopologicalSpace.Opens E := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    let V : TopologicalSpace.Opens E := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
    let incl : V → U := TopologicalSpace.Opens.inclusion (Metric.ball_subset_ball h)
    ∀ x : V, incl (L.ballDiffeomorph r x) = L.ballDiffeomorph R (incl x) := by
  intro U V incl x
  apply Subtype.ext
  rfl

end LinearIsometryEquiv
