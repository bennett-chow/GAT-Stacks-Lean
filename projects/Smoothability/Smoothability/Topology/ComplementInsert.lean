/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas

/-! # Subspace identifications for successive point deletions -/

public section

open Set

namespace Smoothability

variable {X : Type*} [TopologicalSpace X]

/-- Deleting the empty set changes only the subtype wrapper. -/
@[expose] def emptyComplementHomeomorph (X : Type*) [TopologicalSpace X] :
    ↥((∅ : Set X)ᶜ) ≃ₜ X where
  toFun := Subtype.val
  invFun y := ⟨y, not_false⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

/-- Deleting one additional point agrees with deleting it inside the original complement. -/
@[expose] def complementInsertHomeomorph (s : Set X) (p : X) (hp : p ∉ s) :
    ↥((insert p s)ᶜ) ≃ₜ ({(⟨p, hp⟩ : ↥(sᶜ))}ᶜ : Set ↥(sᶜ)) where
  toFun z := ⟨⟨z, fun hz => z.2 (Or.inr hz)⟩,
    fun hz => z.2 (Or.inl (congrArg Subtype.val hz))⟩
  invFun z := ⟨z.1, fun h => h.elim (fun he => z.2 (Subtype.ext he)) z.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end Smoothability
