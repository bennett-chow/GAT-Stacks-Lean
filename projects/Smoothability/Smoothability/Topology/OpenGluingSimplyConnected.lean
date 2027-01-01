/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.OpenGluing
public import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic

/-! # Simple connectivity of gluing along a path-connected open overlap -/

public section
noncomputable section

open Set Topology TopologicalSpace

namespace Smoothability.OpenGluing

universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {U : Opens X} {V : Opens Y} (e : U ≃ₜ V)

/-- Gluing two simply connected spaces along a nonempty path-connected open
overlap yields a simply connected actual glued space. -/
instance simplyConnectedSpace [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    [PathConnectedSpace U] : SimplyConnectedSpace (OpenGluing e) := by
  let : SimplyConnectedSpace (range (left e)) :=
    (leftHomeomorph e).symm.toHomotopyEquiv.simplyConnectedSpace
  let : SimplyConnectedSpace (range (right e)) :=
    (rightHomeomorph e).symm.toHomotopyEquiv.simplyConnectedSpace
  let : PathConnectedSpace ↥(range (left e) ∩ range (right e)) :=
    (overlapHomeomorph e).surjective.pathConnectedSpace (overlapHomeomorph e).continuous
  apply TauCeti.simplyConnectedSpace_of_interior_union
    (A := range (left e)) (B := range (right e))
  · simpa only [(isOpenEmbedding_left e).isOpen_range.interior_eq,
      (isOpenEmbedding_right e).isOpen_range.interior_eq] using range_left_union_range_right e
  · exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

end Smoothability.OpenGluing
