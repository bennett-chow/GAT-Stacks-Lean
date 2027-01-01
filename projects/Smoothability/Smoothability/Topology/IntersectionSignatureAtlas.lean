/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.IntersectionInvariants

/-! # The original intersection signature is independent of the chosen atlas

The original topology, integral singular classes and integral pairing are fixed.
Two topological four-manifold atlases can enter the construction of the rational
intersection lattice, but the identity isometry of the original integral form
identifies the resulting signatures.
-/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability

/-- Changing only the four-manifold atlas preserves the signature of the same
original integral singular intersection form and the same fundamental class. -/
theorem intersectionSignature_eq_of_chartedSpace
    {M : Type} [t : TopologicalSpace M] [hT : T2Space M] [hC : CompactSpace M]
    [hSC : SimplyConnectedSpace M]
    (cs₁ cs₂ : ChartedSpace Model4 M)
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u) :
    @intersectionSignature M t hT hC cs₁ hSC u hu =
      @intersectionSignature M t hT hC cs₂ hSC u hu := by
  exact @intersectionSignature_eq_of_isometry M t hT hC cs₁ hSC
    M t hT hC cs₂ hSC u hu u hu
    (LinearMap.BilinForm.IsometryEquiv.refl (intersectionForm u))

end Smoothability
