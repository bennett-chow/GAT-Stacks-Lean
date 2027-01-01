/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! # Products of local homeomorphisms -/

public section

namespace Smoothability

open Topology

/-- The product of two local homeomorphisms has the product of their local charts. -/
theorem isLocalHomeomorph_prodMap {X Y X' Y' : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    {f : X → X'} {g : Y → Y'} (hf : IsLocalHomeomorph f) (hg : IsLocalHomeomorph g) :
    IsLocalHomeomorph (Prod.map f g) := by
  rintro ⟨x, y⟩
  obtain ⟨e, hx, he⟩ := hf x
  obtain ⟨d, hy, hd⟩ := hg y
  exact ⟨e.prod d, ⟨hx, hy⟩, by rw [he, hd]; rfl⟩

end Smoothability
