/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import IndexTheory.Donaldson.IntersectionForm
public import IndexTheory.Donaldson.Model4
public import Smoothability.Topology.Smoothable
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The external Donaldson contract on the actual integral intersection pairing

The proposition records the permitted external Donaldson statement. Its application to a
smoothable space uses the smooth atlas supplied by the smoothing of the fixed topology.
-/

@[expose] public section

open DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Manifold ContDiff

namespace Smoothability

/-- The external Donaldson diagonalization statement for actual smooth four-manifolds. -/
def DonaldsonDiagonalization : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace Model4 M] [IsManifold 𝓘(ℝ, Model4) ∞ M] [SimplyConnectedSpace M],
    ∀ u : integralSingularHomology 4 M,
      IsFundamentalClass4 u → IsDefinite (intersectionForm u) →
        IsSignedStandard (intersectionForm u)

/-- A smoothing permits application of the external Donaldson statement to the original pairing. -/
theorem DonaldsonDiagonalization.isSignedStandard_of_smoothable
    (hD : DonaldsonDiagonalization)
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [SimplyConnectedSpace M]
    (hSmooth : Smoothable (𝓡 4) M) (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) (hdef : IsDefinite (intersectionForm u)) :
    IsSignedStandard (intersectionForm u) := by
  obtain ⟨cs, hcs⟩ := hSmooth
  let : ChartedSpace Model4 M := cs
  let : IsManifold (𝓡 4) ∞ M := hcs
  exact hD M u hu hdef

end Smoothability
