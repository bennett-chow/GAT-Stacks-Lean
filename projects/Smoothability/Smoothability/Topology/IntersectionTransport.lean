/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.IntersectionLattice
public import Smoothability.Topology.IntersectionNaturality
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Basic

/-!
# Homeomorphism transport of the actual intersection lattice

The rational lattice isometry extends the original cohomology pullback. Its
unit-tensor equation records that it uses the same singular classes.
-/

public section

noncomputable section

open IndexTheory.Donaldson DifferentialGeometry.Topology
open scoped TensorProduct

namespace Smoothability

variable {X Y : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace Model4 X] [SimplyConnectedSpace X]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace Model4 Y] [SimplyConnectedSpace Y]

/-- Pullback induces an integral isometry of the actual intersection lattices. -/
def intersectionLatticeHomeomorphIsometry (e : X ≃ₜ Y)
    (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u) :
    TauCeti.IntegralLattice.Isometry
      (intersectionLattice (integralSingularHomologyMap 4 ⟨e, e.continuous⟩ u)
        (isFundamentalClass4_map_homeomorph e u hu))
      (intersectionLattice u hu) := by
  let F := ((intersectionLatticeIsometry _
      (isFundamentalClass4_map_homeomorph e u hu)).symm.trans
    (intersectionFormHomeomorphIsometry e u)).trans (intersectionLatticeIsometry u hu)
  exact TauCeti.IntegralLattice.Isometry.ofCarrierEquiv F.toLinearEquiv
    (fun a b => F.map_app b a)

/-- On actual classes the rational lattice isometry is exactly the original pullback. -/
theorem intersectionLatticeHomeomorphIsometry_unitTmul (e : X ≃ₜ Y)
    (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u) (a : IntegralH2 Y) :
    intersectionLatticeHomeomorphIsometry e u hu (1 ⊗ₜ[ℤ] a) =
      1 ⊗ₜ[ℤ] integralSingularCohomologyMap 2 ⟨e, e.continuous⟩ a := by
  let v := integralSingularHomologyMap 4 ⟨e, e.continuous⟩ u
  let hv := isFundamentalClass4_map_homeomorph e u hu
  let E := intersectionLatticeIsometry v hv
  rw [← intersectionLatticeIsometry_apply_coe v hv a]
  rw [← TauCeti.IntegralLattice.Isometry.coe_carrierEquiv_apply]
  change ((intersectionLatticeHomeomorphIsometry e u hu).carrierEquiv (E a) :
    ℚ ⊗[ℤ] IntegralH2 X) = _
  simp only [intersectionLatticeHomeomorphIsometry,
    TauCeti.IntegralLattice.Isometry.carrierEquiv_ofCarrierEquiv]
  change ((intersectionLatticeIsometry u hu)
    (intersectionFormHomeomorphIsometry e u (E.symm (E a))) : ℚ ⊗[ℤ] IntegralH2 X) = _
  rw [show E.symm (E a) = a from E.toLinearEquiv.symm_apply_apply a,
    intersectionLatticeIsometry_apply_coe, intersectionFormHomeomorphIsometry_apply]

/-- All three inertia indices of the actual intersection lattice are preserved. -/
theorem intersectionLattice_signature_homeomorph (e : X ≃ₜ Y)
    (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u) :
    (intersectionLattice (integralSingularHomologyMap 4 ⟨e, e.continuous⟩ u)
      (isFundamentalClass4_map_homeomorph e u hu)).signature =
      (intersectionLattice u hu).signature :=
  (intersectionLatticeHomeomorphIsometry e u hu).signature_eq

end Smoothability
