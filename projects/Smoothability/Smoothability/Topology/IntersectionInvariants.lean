/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.IntersectionTransport
public import Smoothability.LinearAlgebra.IntegralLattice.DefiniteComparison
public import Smoothability.LinearAlgebra.BilinearForm.PredicateTransport
public import Smoothability.Arithmetic.ElevenEighths

/-! # Rank, integer signature, and definiteness of the actual singular intersection pairing -/

public section

noncomputable section

open IndexTheory.Donaldson DifferentialGeometry.Topology
open TauCeti.IntegralLattice

namespace Smoothability

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [SimplyConnectedSpace M]

/-- The integer signature of the rational extension of the actual integral intersection pairing. -/
@[expose]
def intersectionSignature (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u) : ℤ :=
  (intersectionLattice u hu).signatureNumber

/-- Nondegeneracy follows from the proved unimodularity of the actual pairing. -/
theorem intersectionLattice_nondegenerate (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) : (intersectionLattice u hu).form.Nondegenerate :=
  (isUnimodular_intersectionLattice u hu).nondegenerate

/-- The actual integral cohomology rank equals the sum of its two inertia indices. -/
theorem integralH2_finrank_eq_inertia_sum (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) :
    Module.finrank ℤ (IntegralH2 M) =
      (intersectionLattice u hu).sigPos + (intersectionLattice u hu).sigNeg := by
  let : (intersectionLattice u hu).IsNondegenerate :=
    ⟨intersectionLattice_nondegenerate u hu⟩
  rw [← intersectionLattice_finrank u hu]
  exact (intersectionLattice u hu).finrank_eq_sigPos_add_sigNeg

/-- Rank/signature parity is proved from the actual pairing, without a manifold-record premise. -/
theorem integralH2_finrank_modEq_intersectionSignature (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) :
    (Module.finrank ℤ (IntegralH2 M) : ℤ) ≡ intersectionSignature u hu [ZMOD 2] := by
  let : (intersectionLattice u hu).IsNondegenerate :=
    ⟨intersectionLattice_nondegenerate u hu⟩
  rw [← intersectionLattice_finrank u hu]
  exact (intersectionLattice u hu).finrank_modEq_signatureNumber

/-- Positivity of the actual pairing agrees with positivity of its rational lattice. -/
theorem intersectionLattice_isPosDef_iff (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) :
    (intersectionLattice u hu).IsPosDef ↔ PositiveDefinite (intersectionForm u) := by
  rw [(intersectionLattice u hu).isPosDef_iff_integral_positiveDefinite]
  exact (positiveDefinite_iff_of_isometry (intersectionLatticeIsometry u hu)).symm

/-- Negativity of the actual pairing agrees with negativity of its rational lattice. -/
theorem intersectionLattice_isNegDef_iff (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) :
    (intersectionLattice u hu).IsNegDef ↔ PositiveDefinite (-intersectionForm u) := by
  rw [(intersectionLattice u hu).isNegDef_iff_integral_negativeDefinite]
  exact (positiveDefinite_iff_of_isometry (intersectionLatticeIsometry u hu).neg).symm

/-- The indefinite branch is exactly the failure of the producer's definite predicate. -/
theorem intersectionLattice_isIndefinite_iff (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) :
    (intersectionLattice u hu).IsIndefinite ↔ ¬IsDefinite (intersectionForm u) := by
  let : (intersectionLattice u hu).IsNondegenerate :=
    ⟨intersectionLattice_nondegenerate u hu⟩
  rw [← (intersectionLattice u hu).not_integral_isDefinite_iff_isIndefinite,
    ← isDefinite_iff_of_isometry (intersectionLatticeIsometry u hu)]

/-- A nonzero actual intersection module with zero signature is indefinite. -/
theorem not_isDefinite_of_intersectionSignature_eq_zero
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (hr : 0 < Module.finrank ℤ (IntegralH2 M)) (hs : intersectionSignature u hu = 0) :
    ¬IsDefinite (intersectionForm u) := by
  apply (intersectionLattice_isIndefinite_iff u hu).mp
  rw [TauCeti.IntegralLattice.isIndefinite_iff_sigPos_pos_and_sigNeg_pos]
  have h := integralH2_finrank_eq_inertia_sum u hu
  change ((intersectionLattice u hu).sigPos : ℤ) - (intersectionLattice u hu).sigNeg = 0 at hs
  omega

/-- Once signature divisibility has been supplied by the separate KS theorem,
the numerical witness counts follow for the actual intersection invariants. -/
theorem intersection_eleven_eighths_iff_exists_counts (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) (hs : (16 : ℤ) ∣ intersectionSignature u hu) :
    11 * |intersectionSignature u hu| ≤ 8 * (Module.finrank ℤ (IntegralH2 M) : ℤ) ↔
      ∃ n r : ℕ, (intersectionSignature u hu).natAbs = 16 * n ∧
        Module.finrank ℤ (IntegralH2 M) = 22 * n + 2 * r :=
  Arithmetic.eleven_eighths_iff_exists_counts _ _ hs
    (integralH2_finrank_modEq_intersectionSignature u hu)

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace Model4 N] [SimplyConnectedSpace N]

/-- An isometry on actual singular classes extends to the same rationalized lattices. -/
def intersectionLatticeIsometryOfFormIsometry
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (v : integralSingularHomology 4 N) (hv : IsFundamentalClass4 v)
    (e : (intersectionForm u).IsometryEquiv (intersectionForm v)) :
    Isometry (intersectionLattice u hu) (intersectionLattice v hv) :=
  let f := ((intersectionLatticeIsometry u hu).symm.trans e).trans
    (intersectionLatticeIsometry v hv)
  Isometry.ofCarrierEquiv f.toLinearEquiv (fun x y => f.map_app y x)

/-- An integral isometry of actual singular intersection forms preserves signature. -/
theorem intersectionSignature_eq_of_isometry
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (v : integralSingularHomology 4 N) (hv : IsFundamentalClass4 v)
    (e : (intersectionForm u).IsometryEquiv (intersectionForm v)) :
    intersectionSignature u hu = intersectionSignature v hv :=
  (intersectionLatticeIsometryOfFormIsometry u hu v hv e).signatureNumber_eq

/-- The integer signature is preserved by actual homeomorphism and pushed orientation. -/
theorem intersectionSignature_homeomorph (e : M ≃ₜ N)
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u) :
    intersectionSignature (integralSingularHomologyMap 4 ⟨e, e.continuous⟩ u)
      (isFundamentalClass4_map_homeomorph e u hu) = intersectionSignature u hu :=
  (intersectionLatticeHomeomorphIsometry e u hu).signatureNumber_eq

end Smoothability
