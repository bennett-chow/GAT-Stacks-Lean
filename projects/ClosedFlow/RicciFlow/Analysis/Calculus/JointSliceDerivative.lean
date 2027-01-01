/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-! # Iterated derivatives of a slice of a jointly smooth function

For `H : ℝ × V × V × V → Z`, smooth on an open set `S`, the spatial slice
`z ↦ H (σ, z, v, w)` has `m`-th derivative at `x` of norm at most that of the joint
`m`-th derivative of `H` at `(σ, x, v, w)`: the slice is `H` composed with the affine map
`z ↦ (σ, z, v, w)`, whose linear part `z ↦ (0, z, 0, 0)` has norm at most one.
-/

set_option autoImplicit false

namespace RicciFlow.Analysis.Calculus

open Set
open scoped ContDiff

variable {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z]

/-- The spatial inclusion `z ↦ (0, z, 0, 0)`. -/
noncomputable def jointSpaceInclusion : V →L[ℝ] ℝ × V × V × V :=
  (ContinuousLinearMap.inr ℝ ℝ (V × V × V)).comp (ContinuousLinearMap.inl ℝ V (V × V))

@[simp] theorem jointSpaceInclusion_apply (z : V) :
    (jointSpaceInclusion z : ℝ × V × V × V) = (0, z, 0, 0) := rfl

theorem norm_jointSpaceInclusion_le : ‖(jointSpaceInclusion : V →L[ℝ] ℝ × V × V × V)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    simp [Prod.norm_def]

/-- **Slices of a jointly smooth function.** The `m`-th derivative of the spatial slice
`z ↦ H (σ, z, v, w)` at `x` is bounded by the joint `m`-th derivative at `(σ, x, v, w)`. -/
theorem norm_iteratedFDeriv_slice_le {S : Set (ℝ × V × V × V)} (hS : IsOpen S)
    {H : ℝ × V × V × V → Z} (hH : ContDiffOn ℝ ∞ H S) (σ : ℝ) (v w x : V)
    (hx : ((σ, x, v, w) : ℝ × V × V × V) ∈ S) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun z => H (σ, z, v, w)) x‖ ≤
      ‖iteratedFDeriv ℝ m H (σ, x, v, w)‖ := by
  set c : ℝ × V × V × V := (σ, 0, v, w)
  set pr : V →L[ℝ] ℝ × V × V × V := jointSpaceInclusion
  set H' : ℝ × V × V × V → Z := fun q => H (q + c)
  set S' : Set (ℝ × V × V × V) := (fun q => q + c) ⁻¹' S
  have hS' : IsOpen S' := hS.preimage (continuous_id.add continuous_const)
  have hH' : ContDiffOn ℝ ∞ H' S' :=
    hH.comp (contDiff_id.add contDiff_const).contDiffOn fun q hq => hq
  have hpc : ∀ z : V, pr z + c = (σ, z, v, w) := fun z => by
    simp [pr, c]
  have he : (fun z => H (σ, z, v, w)) = H' ∘ pr := by
    funext z
    simp only [Function.comp_apply, H', hpc]
  have hxS' : pr x ∈ S' := by
    change pr x + c ∈ S
    rw [hpc]
    exact hx
  have hW : IsOpen (pr ⁻¹' S') := hS'.preimage pr.continuous
  rw [he, ← iteratedFDerivWithin_of_isOpen m hW hxS',
    pr.iteratedFDerivWithin_comp_right hH' hS'.uniqueDiffOn hW.uniqueDiffOn hxS'
      (by exact_mod_cast le_top),
    iteratedFDerivWithin_of_isOpen m hS' hxS']
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hshift : iteratedFDeriv ℝ m H' (pr x) = iteratedFDeriv ℝ m H (σ, x, v, w) := by
    rw [← hpc x]
    exact iteratedFDeriv_comp_add_right m c (pr x)
  rw [hshift]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact pow_le_one₀ (norm_nonneg _) norm_jointSpaceInclusion_le

end RicciFlow.Analysis.Calculus
