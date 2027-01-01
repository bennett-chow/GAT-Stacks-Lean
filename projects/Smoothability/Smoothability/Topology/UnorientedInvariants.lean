/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.OrientationIndependence

/-! # Actual intersection invariants without a supplied orientation -/

public section

noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability

variable (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [SimplyConnectedSpace M]

/-- An actual local-generator fundamental class chosen from the topological existence theorem. -/
@[expose]
def chosenFundamentalClass4 : integralSingularHomology 4 M :=
  Classical.choose (exists_fundamentalClass4 M)

theorem chosenFundamentalClass4_isFundamental :
    IsFundamentalClass4 (chosenFundamentalClass4 M) :=
  Classical.choose_spec (exists_fundamentalClass4 M)

/-- Finite generation of actual integral H² requires no supplied orientation. -/
theorem integralH2_finite_of_closed_simplyConnected : Module.Finite ℤ (IntegralH2 M) :=
  integralH2_finite _ (chosenFundamentalClass4_isFundamental M)

/-- Freeness of actual integral H² requires no supplied orientation. -/
theorem integralH2_free_of_closed_simplyConnected : Module.Free ℤ (IntegralH2 M) :=
  integralH2_free _ (chosenFundamentalClass4_isFundamental M)

/-- The actual symmetric perfect integral intersection form exists on the singular H² module. -/
theorem exists_perfect_intersectionForm :
    ∃ u : integralSingularHomology 4 M, IsFundamentalClass4 u ∧
      (intersectionForm u).IsSymm ∧ (intersectionForm u).IsPerfPair :=
  ⟨chosenFundamentalClass4 M, chosenFundamentalClass4_isFundamental M,
    intersectionForm_isSymm _, intersectionForm_isPerfPair _
      (chosenFundamentalClass4_isFundamental M)⟩

/-- Absolute signature of the actual pairing, independent of orientation by the theorem below. -/
@[expose]
def absoluteIntersectionSignature : ℕ :=
  (intersectionSignature (chosenFundamentalClass4 M)
    (chosenFundamentalClass4_isFundamental M)).natAbs

variable {M}

/-- Every actual fundamental class computes the same orientation-free absolute signature. -/
theorem absoluteIntersectionSignature_eq (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) :
    absoluteIntersectionSignature M = (intersectionSignature u hu).natAbs := by
  have h := abs_intersectionSignature_eq u (chosenFundamentalClass4 M) hu
    (chosenFundamentalClass4_isFundamental M)
  simpa only [absoluteIntersectionSignature, Int.natAbs_abs] using congrArg Int.natAbs h

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace Model4 N] [SimplyConnectedSpace N]

/-- The orientation-free absolute signature is a homeomorphism invariant. -/
theorem absoluteIntersectionSignature_homeomorph (e : M ≃ₜ N) :
    absoluteIntersectionSignature N = absoluteIntersectionSignature M := by
  let u := chosenFundamentalClass4 M
  have hu := chosenFundamentalClass4_isFundamental M
  rw [absoluteIntersectionSignature_eq
    (integralSingularHomologyMap 4 ⟨e, e.continuous⟩ u)
    (isFundamentalClass4_map_homeomorph e u hu), intersectionSignature_homeomorph]
  rfl

end Smoothability
