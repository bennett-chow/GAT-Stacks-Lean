/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CohomologicalWuNaturality
public import TauCeti.LinearAlgebra.IntegralLattice.Characteristic.Unimodular

/-! # Integral lifts of the actual degree-two Wu class

The characteristic condition is tested on the entire original integral singular cohomology.
It is equivalent to lifting the canonical cohomological Wu class, and it agrees with the
existing characteristic-vector predicate under the canonical integral intersection isometry.
-/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability

variable {X : Type} [TopologicalSpace X]

/-- An actual integral class is characteristic if its pairings give every self-intersection
modulo two. -/
@[expose] def IsCharacteristicIntegralClass (u : integralSingularHomology 4 X)
    (c : IntegralH2 X) : Prop :=
  ∀ a : IntegralH2 X, intersectionForm u c a ≡ intersectionForm u a a [ZMOD 2]

variable [T2Space X] [CompactSpace X] [ChartedSpace Model4 X] [SimplyConnectedSpace X]
variable (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u)
include hu

/-- Characteristic integral classes are precisely the actual integral lifts of the Wu class. -/
theorem characteristicIntegralClass_iff_reduce_wu (c : IntegralH2 X) :
    IsCharacteristicIntegralClass u c ↔
      integralCohomologyModTwoMap X 2 c = cohomologicalWuTwo u hu := by
  rw [cohomologicalWuTwo_eq_iff]
  constructor
  · intro hc a
    obtain ⟨a, rfl⟩ := integralCohomologyModTwoMap_two_surjective X u hu a
    rw [integralCohomologyModTwoMap_intersection, integralCohomologyModTwoMap_intersection]
    exact (ZMod.intCast_eq_intCast_iff _ _ 2).mpr (hc a)
  · intro hc a
    apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
    have h := hc (integralCohomologyModTwoMap X 2 a)
    rw [integralCohomologyModTwoMap_intersection, integralCohomologyModTwoMap_intersection] at h
    exact h

/-- The actual integral cohomology contains a characteristic class. -/
theorem exists_characteristicIntegralClass :
    ∃ c : IntegralH2 X, IsCharacteristicIntegralClass u c :=
  let ⟨c, hc⟩ := integralCohomologyModTwoMap_two_surjective X u hu (cohomologicalWuTwo u hu)
  ⟨c, (characteristicIntegralClass_iff_reduce_wu u hu c).mpr hc⟩

/-- Any two actual characteristic integral classes differ by twice an integral class. -/
theorem characteristicIntegralClass_sub_eq_two_smul {c d : IntegralH2 X}
    (hc : IsCharacteristicIntegralClass u c) (hd : IsCharacteristicIntegralClass u d) :
    ∃ a : IntegralH2 X, c - d = (2 : ℤ) • a := by
  apply (integralCohomologyModTwoMap_two_eq_zero_iff X (c - d)).mp
  rw [map_sub, (characteristicIntegralClass_iff_reduce_wu u hu c).mp hc,
    (characteristicIntegralClass_iff_reduce_wu u hu d).mp hd, sub_self]

/-- The characteristic condition is preserved by the canonical isometry with the actual
intersection lattice, without replacing the integral carrier by a finite-index submodule. -/
theorem characteristicIntegralClass_iff_lattice (c : IntegralH2 X) :
    IsCharacteristicIntegralClass u c ↔
      (intersectionLattice u hu).IsCharacteristicVector (intersectionLatticeIsometry u hu c) := by
  rw [TauCeti.IntegralLattice.isCharacteristicVector_iff]
  constructor
  · intro hc x
    obtain ⟨a, rfl⟩ := (intersectionLatticeIsometry u hu).toLinearEquiv.surjective x
    erw [TauCeti.IntegralLattice.integralNorm_apply,
      (intersectionLatticeIsometry u hu).map_app a c,
      (intersectionLatticeIsometry u hu).map_app a a]
    exact hc a
  · intro hc a
    have h := hc (intersectionLatticeIsometry u hu a)
    erw [TauCeti.IntegralLattice.integralNorm_apply,
      (intersectionLatticeIsometry u hu).map_app a c,
      (intersectionLatticeIsometry u hu).map_app a a] at h
    exact h

end Smoothability
