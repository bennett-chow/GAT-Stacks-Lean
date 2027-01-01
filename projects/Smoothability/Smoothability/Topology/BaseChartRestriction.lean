/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Constructions.SumProd
/-! # Restricting a genuine product chart to a subset of its base. -/
public section
noncomputable section
namespace Smoothability
variable {X B F : Type*} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
  (p : X → B) (hp : Continuous p) {W : Set B}
  (e : {x : X // p x ∈ W} ≃ₜ W × F)
  (he : ∀ x, (e x).1.val = p x.val) (U : Set B) (hU : U ⊆ W)

/-- Restrict an actual base-preserving product chart to any smaller base subset. -/
@[expose] def baseChartRestrictionHomeomorph : {x : X // p x ∈ U} ≃ₜ U × F where
  toFun x := (⟨p x.val, x.property⟩, (e ⟨x.val, hU x.property⟩).2)
  invFun u := ⟨(e.symm (⟨u.1.val, hU u.1.property⟩, u.2)).val, by
    have h := he (e.symm (⟨u.1.val, hU u.1.property⟩, u.2))
    rw [e.apply_symm_apply] at h
    exact h ▸ u.1.property⟩
  left_inv x := by
    apply Subtype.ext
    have h : (⟨p x.val, hU x.property⟩, (e ⟨x.val, hU x.property⟩).2) =
        e ⟨x.val, hU x.property⟩ := by
      apply Prod.ext
      · exact Subtype.ext (he ⟨x.val, hU x.property⟩).symm
      · rfl
    dsimp
    rw [h, e.symm_apply_apply]
  right_inv u := by
    apply Prod.ext
    · apply Subtype.ext
      exact (he (e.symm (⟨u.1.val, hU u.1.property⟩, u.2))).symm.trans
        (congrArg (fun q : W × F => q.1.val) (e.apply_symm_apply _))
    · change (e (e.symm (⟨u.1.val, hU u.1.property⟩, u.2))).2 = u.2
      exact congrArg (fun q : W × F => q.2) (e.apply_symm_apply _)
  continuous_toFun := by
    exact ((hp.comp continuous_subtype_val).subtype_mk _).prodMk
      (e.continuous.comp (continuous_subtype_val.subtype_mk _)).snd
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (e.symm.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).subtype_mk _ |>.prodMk continuous_snd))

/-- The restricted chart retains the original base point and fibre coordinate. -/
theorem baseChartRestrictionHomeomorph_apply (x : {x : X // p x ∈ U}) :
    baseChartRestrictionHomeomorph p hp e he U hU x =
      (⟨p x.val, x.property⟩, (e ⟨x.val, hU x.property⟩).2) := rfl

/-- A restriction of a product over its first factor is the product of the restriction. -/
@[expose] def prodPreimageHomeomorph :
    {q : X × F // p q.1 ∈ U} ≃ₜ {x : X // p x ∈ U} × F where
  toFun q := (⟨q.val.1, q.property⟩, q.val.2)
  invFun q := ⟨(q.1.val, q.2), q.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
end Smoothability
