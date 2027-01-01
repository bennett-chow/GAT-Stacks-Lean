/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas

/-! # Subspace identifications for successive deletions -/

@[expose] public section

open Set

namespace Smoothability

variable {X : Type*} [TopologicalSpace X]

/-- Deleting a union agrees with successive deletions, with both maps retaining their
ambient values. -/
def complementUnionHomeomorph (K A : Set X) :
    ↥((K ∪ A)ᶜ) ≃ₜ ↥(((Subtype.val : ↥(Kᶜ) → X) ⁻¹' A)ᶜ) where
  toFun x := ⟨⟨x, fun h => x.2 (Or.inl h)⟩, fun h => x.2 (Or.inr h)⟩
  invFun x := ⟨x.1, fun h => h.elim x.1.2 x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end Smoothability
