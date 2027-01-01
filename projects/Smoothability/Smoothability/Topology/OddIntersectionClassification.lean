/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.IntersectionInvariants
public import Smoothability.LinearAlgebra.IntegralLattice.OddIndefiniteNormalForm

/-! # Odd actual intersection pairing classification independent of the even theory -/

public section
noncomputable section

open IndexTheory.Donaldson DifferentialGeometry.Topology
open LinearMap.BilinForm TauCeti.IntegralLattice

namespace Smoothability

variable {M N : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [SimplyConnectedSpace M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace Model4 N] [SimplyConnectedSpace N]

/-- Odd indefinite actual intersection pairings of equal rank and signature are
integrally isometric. This adapter depends only on the odd classification. -/
theorem intersectionForm_isometry_of_odd_indefinite
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (v : integralSingularHomology 4 N) (hv : IsFundamentalClass4 v)
    (hMI : ¬IsDefinite (intersectionForm u)) (hNI : ¬IsDefinite (intersectionForm v))
    (hMO : ¬∀ a : IntegralH2 M, Even (intersectionForm u a a))
    (hNO : ¬∀ a : IntegralH2 N, Even (intersectionForm v a a))
    (hr : Module.finrank ℤ (IntegralH2 M) = Module.finrank ℤ (IntegralH2 N))
    (hs : intersectionSignature u hu = intersectionSignature v hv) :
    Nonempty ((intersectionForm u).IsometryEquiv (intersectionForm v)) := by
  obtain ⟨e⟩ := (intersectionLattice u hu).nonempty_isometry_of_odd_indefinite_rank_signatureNumber
    (intersectionLattice v hv) (isUnimodular_intersectionLattice u hu)
    ((intersectionLattice_isIndefinite_iff u hu).mpr hMI)
    (fun h => hMO ((intersectionLattice_isEven_iff u hu).mp h))
    (isUnimodular_intersectionLattice v hv)
    ((intersectionLattice_isIndefinite_iff v hv).mpr hNI)
    (fun h => hNO ((intersectionLattice_isEven_iff v hv).mp h))
    (by simpa only [intersectionLattice_finrank] using hr) hs
  let e' : (intersectionLattice u hu).integralForm.IsometryEquiv
      (intersectionLattice v hv).integralForm := {
    toLinearEquiv := e.carrierEquiv
    map_app' := fun x y => e.carrierEquiv_map_integralForm x y }
  exact ⟨((intersectionLatticeIsometry u hu).trans e').trans
    (intersectionLatticeIsometry v hv).symm⟩

/-- An odd indefinite actual singular intersection pairing has an integral
signed-diagonal basis, with block sizes equal to its actual inertia indices. -/
theorem intersectionForm_signedDiagonal_of_odd_indefinite
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (hI : ¬IsDefinite (intersectionForm u))
    (hodd : ¬∀ a : IntegralH2 M, Even (intersectionForm u a a)) :
    Nonempty ((integralSignedDiagonal (intersectionLattice u hu).sigPos
      (intersectionLattice u hu).sigNeg).IsometryEquiv (intersectionForm u)) := by
  obtain ⟨e⟩ := (intersectionLattice u hu).nonempty_signedDiagonal_isometry_of_odd_indefinite
    (isUnimodular_intersectionLattice u hu) ((intersectionLattice_isIndefinite_iff u hu).mpr hI)
    (fun h => hodd ((intersectionLattice_isEven_iff u hu).mp h))
  exact ⟨e.trans (intersectionLatticeIsometry u hu).symm⟩


end Smoothability
