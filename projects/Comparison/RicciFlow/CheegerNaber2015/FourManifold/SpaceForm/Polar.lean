/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.SpaceForm.FiniteModels
import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.PositiveDefinite.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! # Orthogonal conjugacy of linearly equivalent orthogonal representations -/

noncomputable section
open Matrix
open scoped MatrixOrder RealInnerProductSpace
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Analysis.Parabolic.Euclidean
variable {ι Γ : Type*} [Fintype ι] [Group Γ]
local notation "V" => EuclideanSpace ℝ ι

/-- The polar part of a real-linear intertwiner conjugates the two actions by a genuine
orthogonal transformation. The group can be infinite at this step. -/
theorem exists_orthogonal_intertwiner_of_linear (ρ σ : Γ →* V ≃ₗᵢ[ℝ] V) (A : V ≃L[ℝ] V)
    (hA : ∀ γ v, A (ρ γ v) = σ γ (A v)) :
    ∃ O : V ≃ₗᵢ[ℝ] V, ∀ γ v, O (ρ γ v) = σ γ (O v) := by
  classical
  let Φ := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
  let a := Φ.symm A.toContinuousLinearMap
  let G := star a * a
  have ha : IsUnit a := (ContinuousLinearMap.isUnit_iff_bijective.mpr A.bijective).map Φ.symm
  have hg : G.PosDef := (star_mul_self_nonneg a).posSemidef.posDef_iff_isUnit.mpr
    (ha.star.mul ha)
  let S := spdSqrtEquiv G hg
  have hgram (v w : V) : inner ℝ v (Φ G w) = inner ℝ (A v) (A w) := by
    simp only [G,map_mul,map_star,a,Φ.apply_symm_apply,mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
    rfl
  have hS (v : V) : ‖S v‖ = ‖A v‖ := by
    have h := spdSqrt_norm_sq G hg v
    change ‖S v‖ ^ 2 = inner ℝ v (Φ G v) at h
    rw [hgram,real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (S v),norm_nonneg (A v)]
  let B := S.symm.trans A
  let O : V ≃ₗᵢ[ℝ] V := ⟨B.toLinearEquiv,fun v => by
    change ‖A (S.symm v)‖ = ‖v‖
    rw [← hS,S.apply_symm_apply]⟩
  refine ⟨O,?_⟩
  intro γ v
  let R := Φ.symm (ρ γ).toContinuousLinearEquiv.toContinuousLinearMap
  have hcomm : Commute G R := by
    change G*R = R*G
    have he : Φ G * Φ R = Φ R * Φ G := by
      rw [show Φ R = _ from Φ.apply_symm_apply _]
      apply ContinuousLinearMap.ext
      intro x
      apply ext_inner_left ℝ
      intro y
      obtain ⟨w,rfl⟩ := (ρ γ).surjective y
      change inner ℝ (ρ γ w) (Φ G (ρ γ x)) = inner ℝ (ρ γ w) (ρ γ (Φ G x))
      rw [hgram,hA,hA,(σ γ).inner_map_map,(ρ γ).inner_map_map,hgram]
    exact Φ.injective ((map_mul Φ G R).trans (he.trans (map_mul Φ R G).symm))
  have hroot : Commute (CFC.sqrt G) R := by
    rw [CFC.sqrt_eq_cfc]
    exact hcomm.cfc_nnreal _
  have hSv (w : V) : S (ρ γ w) = ρ γ (S w) := by
    have h := congrArg (fun T => Φ T w) hroot.eq
    simp only [map_mul,mul_apply_eq_comp,R,Φ.apply_symm_apply] at h
    change Φ (CFC.sqrt G) (ρ γ w) = ρ γ (Φ (CFC.sqrt G) w)
    exact h
  have hinv (w : V) : S.symm (ρ γ w) = ρ γ (S.symm w) := by
    apply S.injective
    rw [S.apply_symm_apply,hSv,S.apply_symm_apply]
  change A (S.symm (ρ γ v)) = σ γ (A (S.symm v))
  rw [hinv,hA]

end DifferentialGeometry.FourManifold
