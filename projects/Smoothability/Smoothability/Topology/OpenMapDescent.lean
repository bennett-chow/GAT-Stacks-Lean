/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Topology.Constructions

/-! # Openness descends through a continuous surjection -/

public section

open Set

namespace Smoothability

/-- A factor of an open map is open when the first map is a continuous surjection. -/
theorem isOpenMap_of_continuous_surjective_comp {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {p : X → Y} {f : Y → Z} (hp : Continuous p) (hs : Function.Surjective p)
    (hf : IsOpenMap (f ∘ p)) : IsOpenMap f := by
  intro S hS
  have h := hf (p ⁻¹' S) (hS.preimage hp)
  rwa [image_comp, hs.image_preimage] at h

end Smoothability
