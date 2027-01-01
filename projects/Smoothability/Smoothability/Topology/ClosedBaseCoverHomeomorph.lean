/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Topology.ClosedCoverHomeomorph
/-! # Pasting maps over an unchanged base from closed local bundle comparisons. -/
public section
noncomputable section
open Set
namespace Smoothability
variable {X P Q : Type*} [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace Q]
  (p : C(P, X)) (q : C(Q, X)) (A B : Set X)
  (e : (p ⁻¹' A) ≃ₜ (q ⁻¹' A)) (f : (p ⁻¹' B) ≃ₜ (q ⁻¹' B))
  (he : ∀ x, q (e x).val = p x.val) (hf : ∀ x, q (f x).val = p x.val)
  (h : ∀ x (hx : p x ∈ A ∩ B), (e ⟨x, hx.1⟩).val = (f ⟨x, hx.2⟩).val)

include he h in
/-- Agreement of maps over the same base forces agreement of their local inverses. -/
theorem closedBaseCover_inverse_agree (y : Q) (hy : q y ∈ A ∩ B) :
    (e.symm ⟨y, hy.1⟩).val = (f.symm ⟨y, hy.2⟩).val := by
  let x := e.symm ⟨y, hy.1⟩
  have hx : p x.val = q y := by
    rw [← he x]
    exact congrArg (fun z : q ⁻¹' A => q z.val) (e.apply_symm_apply ⟨y, hy.1⟩)
  have hxB : p x.val ∈ B := hx ▸ hy.2
  have hxy : f ⟨x.val, hxB⟩ = ⟨y, hy.2⟩ := by
    apply Subtype.ext
    rw [← h x.val ⟨x.property, hxB⟩]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy.1⟩)
  exact congrArg Subtype.val ((f.symm_apply_apply ⟨x.val, hxB⟩).symm.trans
    (congrArg f.symm hxy))

variable (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = univ)

/-- Glue local homeomorphisms that retain the original base and agree on its closed overlap. -/
@[expose] def homeomorphOfClosedBaseCover : P ≃ₜ Q :=
  Homeomorph.glueClosedCover (hA.preimage p.continuous) (hB.preimage p.continuous)
    (by rw [← preimage_union, hcover, preimage_univ])
    (hA.preimage q.continuous) (hB.preimage q.continuous)
    (by rw [← preimage_union, hcover, preimage_univ]) e f h
    (closedBaseCover_inverse_agree p q A B e f he h)

/-- The global comparison retains the first specified local map. -/
theorem homeomorphOfClosedBaseCover_apply_left (x : p ⁻¹' A) :
    homeomorphOfClosedBaseCover p q A B e f he h hA hB hcover x = (e x).val :=
  Homeomorph.glueClosedCover_apply_left _ _ _ _ _ _ _ _ _ _ x

/-- The global comparison retains the second specified local map. -/
theorem homeomorphOfClosedBaseCover_apply_right (x : p ⁻¹' B) :
    homeomorphOfClosedBaseCover p q A B e f he h hA hB hcover x = (f x).val :=
  Homeomorph.glueClosedCover_apply_right _ _ _ _ _ _ _ _ _ _ x

include hf in
/-- The pasted comparison is a homeomorphism over the original unchanged base. -/
theorem homeomorphOfClosedBaseCover_proj (x : P) :
    q (homeomorphOfClosedBaseCover p q A B e f he h hA hB hcover x) = p x := by
  have hx : p x ∈ A ∪ B := hcover.symm ▸ mem_univ (p x)
  rcases hx with hx | hx
  · rw [homeomorphOfClosedBaseCover_apply_left p q A B e f he h hA hB hcover ⟨x, hx⟩]
    exact he _
  · rw [homeomorphOfClosedBaseCover_apply_right p q A B e f he h hA hB hcover ⟨x, hx⟩]
    exact hf _

end Smoothability
