/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.Constructions

/-! Relative open sets lying in the ambient interior are ambient open. -/

open Set

/-- A relatively open set whose image lies in the interior of its ambient set
has an open image under the canonical subtype inclusion. -/
theorem isOpen_subtype_image_of_subset_interior
    {X : Type*} [TopologicalSpace X] {C : Set X} {U : Set C}
    (hU : IsOpen U) (hsub : Subtype.val '' U ⊆ interior C) :
    IsOpen (Subtype.val '' U : Set X) := by
  obtain ⟨V, hV, hUV⟩ := isOpen_induced_iff.mp hU
  have heq : Subtype.val '' U = V ∩ interior C := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨?_, hsub ⟨y, hy, rfl⟩⟩
      rw [← hUV] at hy
      exact hy
    · rintro ⟨hxV, hxC⟩
      refine ⟨⟨x, interior_subset hxC⟩, ?_, rfl⟩
      rw [← hUV]
      exact hxV
  rw [heq]
  exact hV.inter isOpen_interior
