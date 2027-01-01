/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

/-! # Local rigidity of finite orthogonal actions in the annulus models of Section 8 -/

noncomputable section
open Finset Function
namespace DifferentialGeometry.FourManifold

variable {E Γ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group Γ] [Finite Γ]

/-- Two nearby orthogonal actions admit an invertible real-linear intertwiner.
Averaging the pullbacks of the identity over the *entire* finite group gives an
intertwiner with uniformly positive lower norm. -/
theorem exists_linear_intertwiner_of_close (ρ σ : Γ →* E ≃ₗᵢ[ℝ] E)
    (h : ∀ γ, ‖(ρ γ).toContinuousLinearEquiv.toContinuousLinearMap -
      (σ γ).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 / 2) :
    ∃ A : E ≃L[ℝ] E, ∀ γ v, A (ρ γ v) = σ γ (A v) := by
  classical
  let : Fintype Γ := Fintype.ofFinite Γ
  let L (γ : Γ) := (σ γ).symm.toLinearEquiv.toLinearMap.comp (ρ γ).toLinearEquiv.toLinearMap
  let A : E →ₗ[ℝ] E := ∑ γ, L γ
  have hL (γ : Γ) (v : E) : ‖L γ v - v‖ ≤ (1/2:ℝ)*‖v‖ := by
    rw [← (σ γ).norm_map (L γ v - v),map_sub]
    change ‖σ γ ((σ γ).symm (ρ γ v)) - σ γ v‖ ≤ _
    rw [(σ γ).apply_symm_apply]
    let D := (ρ γ).toContinuousLinearEquiv.toContinuousLinearMap -
      (σ γ).toContinuousLinearEquiv.toContinuousLinearMap
    exact (D.le_opNorm v).trans (mul_le_mul_of_nonneg_right (h γ) (norm_nonneg _))
  have hn : 0 < (Fintype.card Γ : ℝ) := by exact_mod_cast Fintype.card_pos
  have hinj : Injective A := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra hv'
    have heq : ∑ γ, (L γ v - v) = -((Fintype.card Γ : ℝ) • v) := by
      rw [sum_sub_distrib,show ∑ γ, L γ v = A v by simp [A,LinearMap.sum_apply],hv,
        zero_sub,sum_const,card_univ]
      norm_cast
    have hh := (norm_sum_le (univ : Finset Γ) (fun γ => L γ v - v)).trans
      (sum_le_sum (fun γ _ => hL γ v))
    rw [heq,norm_neg,norm_smul,Real.norm_of_nonneg hn.le,sum_const,card_univ,nsmul_eq_mul] at hh
    nlinarith [mul_pos hn (norm_pos_iff.mpr hv')]
  refine ⟨(LinearEquiv.ofInjectiveEndo A hinj).toContinuousLinearEquiv,?_⟩
  intro γ v
  change A (ρ γ v) = σ γ (A v)
  simp only [A,LinearMap.sum_apply,map_sum]
  calc
    _ = ∑ d, σ γ (L (d*γ) v) := by
      apply sum_congr rfl
      intro d _
      change (σ d).symm (ρ d (ρ γ v)) = σ γ ((σ (d*γ)).symm (ρ (d*γ) v))
      rw [map_mul,map_mul]
      exact ((σ γ).apply_symm_apply _).symm
    _ = _ := Equiv.sum_comp (Equiv.mulRight γ) (fun d => σ γ (L d v))

end DifferentialGeometry.FourManifold
