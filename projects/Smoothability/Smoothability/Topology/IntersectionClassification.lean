/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.OddIntersectionClassification
public import Smoothability.LinearAlgebra.IntegralLattice.IndefiniteClassification

/-!
# Integral classification of the actual indefinite intersection pairing

These results concern the actual singular cohomology forms with supplied local-generator
fundamental classes. They construct integral isometries; no homeomorphism or smoothing
is claimed by this module.
-/

public section

noncomputable section

open IndexTheory.Donaldson DifferentialGeometry.Topology
open LinearMap.BilinForm
open TauCeti.IntegralLattice

namespace Smoothability

variable {M N : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [SimplyConnectedSpace M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace Model4 N] [SimplyConnectedSpace N]

/-- Return from the rationalized lattice to the original integral singular classes. -/
def intersectionFormIsometryOfLatticeIsometry
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (v : integralSingularHomology 4 N) (hv : IsFundamentalClass4 v)
    (e : Isometry (intersectionLattice u hu) (intersectionLattice v hv)) :
    (intersectionForm u).IsometryEquiv (intersectionForm v) :=
  ((intersectionLatticeIsometry u hu).trans e.integralFormIsometryEquiv).trans
    (intersectionLatticeIsometry v hv).symm

/-- Actual indefinite intersection pairings are integrally isometric exactly when
rank, integer signature, and parity agree. Neither smoothness nor an algebraic
model of singular cohomology is supplied as a premise. -/
theorem intersectionForm_isometry_iff_of_indefinite
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (v : integralSingularHomology 4 N) (hv : IsFundamentalClass4 v)
    (hMI : ¬IsDefinite (intersectionForm u)) (hNI : ¬IsDefinite (intersectionForm v)) :
    Nonempty ((intersectionForm u).IsometryEquiv (intersectionForm v)) ↔
      Module.finrank ℤ (IntegralH2 M) = Module.finrank ℤ (IntegralH2 N) ∧
      intersectionSignature u hu = intersectionSignature v hv ∧
      ((∀ a : IntegralH2 M, Even (intersectionForm u a a)) ↔
        ∀ b : IntegralH2 N, Even (intersectionForm v b b)) := by
  have h := (intersectionLattice u hu).nonempty_isometry_iff_of_indefinite_unimodular
    (intersectionLattice v hv) (isUnimodular_intersectionLattice u hu)
    ((intersectionLattice_isIndefinite_iff u hu).mpr hMI)
    (isUnimodular_intersectionLattice v hv)
    ((intersectionLattice_isIndefinite_iff v hv).mpr hNI)
  rw [intersectionLattice_finrank, intersectionLattice_finrank,
    intersectionLattice_isEven_iff, intersectionLattice_isEven_iff] at h
  unfold intersectionSignature
  rw [← h]
  constructor
  · rintro ⟨e⟩
    exact ⟨intersectionLatticeIsometryOfFormIsometry u hu v hv e⟩
  · rintro ⟨e⟩
    exact ⟨intersectionFormIsometryOfLatticeIsometry u hu v hv e⟩


end Smoothability
