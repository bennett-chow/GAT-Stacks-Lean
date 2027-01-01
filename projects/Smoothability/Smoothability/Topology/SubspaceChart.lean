/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! # Charts on subspaces containing the entire chart source -/

public section

noncomputable section

open Set Topology

namespace Smoothability

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A chart whose source is contained in a subspace is still an open chart of that
subspace, even when the subspace itself is not open. -/
@[expose] def chartOnSubspace (φ : OpenPartialHomeomorph X Y) {S : Set X}
    (hS : φ.source ⊆ S) (p : S) : OpenPartialHomeomorph S Y := by
  classical
  refine
    { toFun := fun x => φ x
      invFun := fun y => if hy : y ∈ φ.target then ⟨φ.symm y, hS (φ.map_target hy)⟩ else p
      source := Subtype.val ⁻¹' φ.source
      target := φ.target
      map_source' := fun x hx => φ.map_source hx
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      continuousOn_toFun := φ.continuousOn.comp continuous_subtype_val.continuousOn
        (fun x hx => hx)
      continuousOn_invFun := ?_
      open_source := φ.open_source.preimage continuous_subtype_val
      open_target := φ.open_target }
  · intro y hy
    simpa only [dite_eq_left hy, mem_preimage] using φ.map_target hy
  · intro x hx
    apply Subtype.ext
    simp only [dite_eq_left (φ.map_source hx), φ.left_inv hx]
  · intro y hy
    simp only [dite_eq_left hy, φ.right_inv hy]
  · apply IsInducing.subtypeVal.continuousOn_iff.mpr
    exact φ.continuousOn_symm.congr fun y hy => by simp only [Function.comp_apply, dite_eq_left hy]

@[simp]
theorem chartOnSubspace_apply (φ : OpenPartialHomeomorph X Y) {S : Set X}
    (hS : φ.source ⊆ S) (p x : S) : chartOnSubspace φ hS p x = φ x := rfl

@[simp]
theorem chartOnSubspace_target (φ : OpenPartialHomeomorph X Y) {S : Set X}
    (hS : φ.source ⊆ S) (p : S) : (chartOnSubspace φ hS p).target = φ.target := rfl

/-- On the chart target, the inverse chart retains its ambient value. -/
theorem chartOnSubspace_symm_apply (φ : OpenPartialHomeomorph X Y) {S : Set X}
    (hS : φ.source ⊆ S) (p : S) {y : Y} (hy : y ∈ φ.target) :
    ((chartOnSubspace φ hS p).symm y : X) = φ.symm y := by
  apply φ.injOn ((chartOnSubspace φ hS p).map_target hy) (φ.map_target hy)
  exact ((chartOnSubspace φ hS p).right_inv hy).trans (φ.right_inv hy).symm

end Smoothability
