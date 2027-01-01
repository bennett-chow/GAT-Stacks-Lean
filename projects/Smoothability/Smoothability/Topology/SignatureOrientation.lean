/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.UnorientedInvariants

/-! # Nonzero signature fixes orientation under every self-homeomorphism -/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace Model4 X] [SimplyConnectedSpace X]

/-- On a connected closed four-manifold with nonzero signature, every self-homeomorphism
preserves each actual local-generator fundamental class. -/
theorem homeomorph_preserves_fundamentalClass_of_signature_ne_zero (e : X ≃ₜ X)
    (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u)
    (hs : intersectionSignature u hu ≠ 0) :
    integralSingularHomologyMap 4 (ContinuousMap.ofClass e) u = u := by
  rcases fundamentalClass4_eq_or_eq_neg u
      (integralSingularHomologyMap 4 (ContinuousMap.ofClass e) u) hu
      (isFundamentalClass4_map_homeomorph e u hu) with h | h
  · exact h
  · have hn := intersectionSignature_homeomorph e u hu
    have hn' : intersectionSignature (-u) (isFundamentalClass4_neg u hu) =
        intersectionSignature u hu := by simpa only [h] using hn
    rw [intersectionSignature_neg u hu] at hn'
    exact False.elim (hs (by omega))

/-- Specifying the sign of a nonzero signature selects exactly one actual orientation. -/
theorem fundamentalClass_eq_of_signature_eq (u v : integralSingularHomology 4 X)
    (hu : IsFundamentalClass4 u) (hv : IsFundamentalClass4 v)
    (hs : intersectionSignature u hu ≠ 0)
    (he : intersectionSignature v hv = intersectionSignature u hu) : v = u := by
  rcases fundamentalClass4_eq_or_eq_neg u v hu hv with h | rfl
  · exact h
  · rw [intersectionSignature_neg u hu] at he
    exact False.elim (hs (by omega))

end Smoothability
