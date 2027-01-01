/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModTwoNaturality

/-! # The cohomological Wu class is an unoriented homeomorphism invariant -/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability

variable {X Y : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace Model4 X] [SimplyConnectedSpace X]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace Model4 Y] [SimplyConnectedSpace Y]

/-- Reversing the original fundamental class does not change the actual Wu class. -/
theorem cohomologicalWuTwo_neg (u : integralSingularHomology 4 X)
    (hu : IsFundamentalClass4 u) :
    cohomologicalWuTwo (-u) (isFundamentalClass4_neg u hu) = cohomologicalWuTwo u hu := by
  symm
  apply (cohomologicalWuTwo_eq_iff (-u) (isFundamentalClass4_neg u hu) _).mpr
  intro a
  rw [modTwoIntersection_neg]
  exact cohomologicalWuTwo_pairing u hu a

/-- The actual Wu class is independent of every choice of integral fundamental class. -/
theorem cohomologicalWuTwo_orientation_independent (u v : integralSingularHomology 4 X)
    (hu : IsFundamentalClass4 u) (hv : IsFundamentalClass4 v) :
    cohomologicalWuTwo v hv = cohomologicalWuTwo u hu := by
  rcases fundamentalClass4_eq_or_eq_neg u v hu hv with rfl | rfl
  · rfl
  · exact cohomologicalWuTwo_neg u hu

/-- For a homeomorphism, actual pullback preserves the Wu class with the pushed orientation. -/
theorem cohomologicalWuTwo_homeomorph_pushforward (e : X ≃ₜ Y)
    (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u) :
    singularModuleCohomologyMap (ZMod 2) 2 (ContinuousMap.ofClass e)
      (cohomologicalWuTwo (integralSingularHomologyMap 4 (ContinuousMap.ofClass e) u)
        (isFundamentalClass4_map_homeomorph e u hu)) = cohomologicalWuTwo u hu := by
  apply (cohomologicalWuTwo_eq_iff u hu _).mpr
  intro a
  obtain ⟨b, rfl⟩ := singularModuleCohomologyMap_homeomorph_surjective (ZMod 2) 2 e a
  rw [modTwoIntersection_naturality, cohomologicalWuTwo_pairing, modTwoIntersection_naturality]

/-- Actual homeomorphism invariance requires no compatibility between the two orientations. -/
theorem cohomologicalWuTwo_homeomorph (e : X ≃ₜ Y)
    (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u)
    (v : integralSingularHomology 4 Y) (hv : IsFundamentalClass4 v) :
    singularModuleCohomologyMap (ZMod 2) 2 (ContinuousMap.ofClass e)
      (cohomologicalWuTwo v hv) = cohomologicalWuTwo u hu := by
  rw [cohomologicalWuTwo_orientation_independent
    (integralSingularHomologyMap 4 (ContinuousMap.ofClass e) u) v
    (isFundamentalClass4_map_homeomorph e u hu) hv]
  exact cohomologicalWuTwo_homeomorph_pushforward e u hu

end Smoothability
