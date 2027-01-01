/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CharacteristicIntegralClass
public import TauCeti.LinearAlgebra.IntegralLattice.Characteristic.VanDerBlij

/-! # Characteristic-class square and actual signature modulo eight

The lattice congruence is transported through the proved integral intersection isometry.
The even special case is Proposition `prop 1.35 11032024` in Chow--Kotschwar--Munteanu,
`MSM293/tex/Chapter-01.tex`; its cited source is Milnor--Husemoller, Chapter II, Theorem 5.1.
No tangent characteristic-class identification is used.
-/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace Model4 X] [SimplyConnectedSpace X]
variable (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u)

/-- The signature of the actual integral intersection form is the square of any actual
characteristic integral class modulo eight. -/
theorem intersectionSignature_modEight_characteristic {c : IntegralH2 X}
    (hc : IsCharacteristicIntegralClass u c) :
    intersectionSignature u hu ≡ intersectionForm u c c [ZMOD 8] := by
  let : (intersectionLattice u hu).IsNondegenerate :=
    ⟨intersectionLattice_nondegenerate u hu⟩
  have h := (intersectionLattice u hu).vanDerBlij (isUnimodular_intersectionLattice u hu)
    ((characteristicIntegralClass_iff_lattice u hu c).mp hc)
  rw [TauCeti.IntegralLattice.integralNorm_apply,
    (intersectionLatticeIsometry u hu).map_app c c] at h
  exact h

/-- Every integral lift of the actual cohomological Wu class has square congruent to the
actual signature modulo eight. -/
theorem intersectionSignature_modEight_wu_lift (c : IntegralH2 X)
    (hc : integralCohomologyModTwoMap X 2 c = cohomologicalWuTwo u hu) :
    intersectionSignature u hu ≡ intersectionForm u c c [ZMOD 8] :=
  intersectionSignature_modEight_characteristic u hu
    ((characteristicIntegralClass_iff_reduce_wu u hu c).mpr hc)

/-- An even actual integral intersection form has signature divisible by eight. -/
theorem eight_dvd_intersectionSignature_of_even
    (hE : ∀ a : IntegralH2 X, Even (intersectionForm u a a)) :
    (8 : ℤ) ∣ intersectionSignature u hu := by
  have hw := (integralIntersection_even_iff_cohomologicalWuTwo_zero u hu).mp hE
  have h := intersectionSignature_modEight_wu_lift u hu 0 (by rw [map_zero, hw])
  rw [map_zero] at h
  exact Int.modEq_zero_iff_dvd.mp h

end Smoothability
