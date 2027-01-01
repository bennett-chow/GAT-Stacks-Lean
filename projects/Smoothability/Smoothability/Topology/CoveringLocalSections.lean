/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Mathlib.Topology.Covering.Basic
/-! # Actual local sections and local lifts for a surjective covering map. -/
public section
open Set TopologicalSpace
noncomputable section
namespace Smoothability
variable {E Y Z : Type*} [TopologicalSpace E] [TopologicalSpace Y] [TopologicalSpace Z]
  (f : E → Y) (hf : IsCoveringMap f) (hs : Function.Surjective f)

include hf hs

/-- A surjective covering has an actual continuous section over an open neighborhood
of every target point. -/
theorem exists_covering_local_section (y : Y) :
    ∃ U : Opens Y, y ∈ U ∧ ∃ s : C(U, E), ∀ u : U, f (s u) = u.val := by
  obtain ⟨e, he⟩ := hs y
  obtain ⟨_, U, hy, hU, _, H, hH⟩ := hf y
  refine ⟨⟨U, hU⟩, hy, ⟨fun u => (H.symm (u, ⟨e, he⟩)).val, by fun_prop⟩, ?_⟩
  intro u
  exact (hH (H.symm (u, ⟨e, he⟩))).symm.trans
    (congrArg (fun q : U × (f ⁻¹' {y}) => q.1.val) (H.apply_symm_apply _))

/-- Every continuous map lifts locally through the original surjective covering. -/
theorem exists_covering_local_lift (g : C(Z, Y)) (z : Z) :
    ∃ U : Opens Z, z ∈ U ∧ ∃ l : C(U, E), ∀ u : U, f (l u) = g u.val := by
  obtain ⟨V, hz, s, hsV⟩ := exists_covering_local_section f hf hs (g z)
  let U : Opens Z := ⟨g ⁻¹' V, V.isOpen.preimage g.continuous⟩
  let q : C(U, V) := ⟨fun u => ⟨g u.val, u.property⟩, by fun_prop⟩
  exact ⟨U, hz, s.comp q, fun u => hsV (q u)⟩
/-- A lift of a map on an original open subset can be chosen on an ambient open
neighborhood, with its inclusion in the original domain recorded explicitly. -/
theorem exists_covering_local_lift_on_open (U : Opens Z) (g : C(U, Y))
    (z : Z) (hz : z ∈ U) :
    ∃ W : Opens Z, z ∈ W ∧ ∃ hWU : W ≤ U, ∃ l : C(W, E),
      ∀ w : W, f (l w) = g ⟨w.val, hWU w.property⟩ := by
  obtain ⟨V, hzV, l, hl⟩ := exists_covering_local_lift f hf hs g ⟨z, hz⟩
  let W : Opens Z := ⟨Subtype.val '' (V : Set U),
    U.isOpen.isOpenMap_subtype_val _ V.isOpen⟩
  have hWU : W ≤ U := by
    rintro w ⟨u, _, rfl⟩
    exact u.property
  let q : C(W, V) := ⟨fun w => ⟨⟨w.val, hWU w.property⟩, by
    obtain ⟨u, hu, he⟩ := w.property
    have heq : u = ⟨w.val, hWU w.property⟩ := Subtype.ext he
    exact heq ▸ hu⟩, by fun_prop⟩
  exact ⟨W, ⟨⟨z, hz⟩, hzV, rfl⟩, hWU, l.comp q, fun w => hl (q w)⟩

end Smoothability
