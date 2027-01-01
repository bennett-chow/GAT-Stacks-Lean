/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.IntersectionInvariants

/-! # Numerical detection of indefiniteness for actual intersection forms -/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson TauCeti.IntegralLattice

namespace Smoothability

variable {M N : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [SimplyConnectedSpace M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace Model4 N] [SimplyConnectedSpace N]

/-- The actual form is indefinite exactly when absolute signature is strictly below rank.
The zero-rank case is included: both sides are false. -/
theorem intersection_indefinite_iff_abs_signature_lt_rank
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u) :
    ¬IsDefinite (intersectionForm u) ↔
      |intersectionSignature u hu| < (Module.finrank ℤ (IntegralH2 M) : ℤ) := by
  rw [← intersectionLattice_isIndefinite_iff u hu, isIndefinite_iff_sigPos_pos_and_sigNeg_pos,
    abs_lt]
  have hr := integralH2_finrank_eq_inertia_sum u hu
  change 0 < (intersectionLattice u hu).sigPos ∧ 0 < (intersectionLattice u hu).sigNeg ↔
    -(Module.finrank ℤ (IntegralH2 M) : ℤ) <
      (intersectionLattice u hu).sigPos - (intersectionLattice u hu).sigNeg ∧
    (intersectionLattice u hu).sigPos - (intersectionLattice u hu).sigNeg <
      (Module.finrank ℤ (IntegralH2 M) : ℤ)
  omega

/-- Equal rank and signed signature preserve indefiniteness, before any integral
classification or claimed pairing isometry. -/
theorem intersection_indefinite_iff_of_rank_signature
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (v : integralSingularHomology 4 N) (hv : IsFundamentalClass4 v)
    (hr : Module.finrank ℤ (IntegralH2 M) = Module.finrank ℤ (IntegralH2 N))
    (hs : intersectionSignature u hu = intersectionSignature v hv) :
    ¬IsDefinite (intersectionForm u) ↔ ¬IsDefinite (intersectionForm v) := by
  rw [intersection_indefinite_iff_abs_signature_lt_rank u hu,
    intersection_indefinite_iff_abs_signature_lt_rank v hv, hr, hs]

end Smoothability
