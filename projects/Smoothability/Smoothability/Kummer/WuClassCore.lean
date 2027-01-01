/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.Signature
public import Smoothability.Topology.CharacteristicSignature

/-! # The intrinsic cohomological Wu class of the actual Kummer surface

The actual cohomological Wu class is invariant under the geometric half-period translations
and pairs trivially with all sixteen exceptional classes. This module proves the parity
reduction independently of integral lattice classification. The later `SpinWuComparison`
module proves vanishing using the actual Spin-frame Thom map.
-/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability.Kummer

/-- The actual degree-two mod-two cohomological Wu class of the resolved surface. -/
@[expose] def surfaceWuTwo : singularModuleCohomology (ZMod 2) 2 Surface :=
  cohomologicalWuTwo negativeExceptionalFundamentalClass
    negativeExceptionalFundamentalClass_isFundamental

/-- The coefficient image of the original global integral exceptional class. -/
@[expose] def exceptionalModTwoClass (i : TorusFixedIndex) :
    singularModuleCohomology (ZMod 2) 2 Surface :=
  singularCohomologyIntegerCast (ZMod 2) Surface 2 (exceptionalIntegralClass i)

/-- Each original exceptional class has zero square modulo two. -/
theorem exceptionalModTwoClass_square (i : TorusFixedIndex) :
    modTwoIntersection negativeExceptionalFundamentalClass
      (exceptionalModTwoClass i) (exceptionalModTwoClass i) = 0 := by
  change singularModuleIntersection (ZMod 2)
    (singularHomologyIntegerCast (ZMod 2) Surface 4
      (integralSingularHomologyModuleEquiv 4 Surface negativeExceptionalFundamentalClass))
    (singularCohomologyIntegerCast (ZMod 2) Surface 2 (exceptionalIntegralClass i))
    (singularCohomologyIntegerCast (ZMod 2) Surface 2 (exceptionalIntegralClass i)) = 0
  rw [singularIntegerCast_intersection, negativeExceptionalFundamentalClass_square]
  decide

/-- The actual Wu class pairs trivially with every original exceptional class. -/
theorem surfaceWuTwo_exceptional_pairing (i : TorusFixedIndex) :
    modTwoIntersection negativeExceptionalFundamentalClass surfaceWuTwo
      (exceptionalModTwoClass i) = 0 := by
  rw [surfaceWuTwo, cohomologicalWuTwo_pairing, exceptionalModTwoClass_square]

/-- Every original half-period translation preserves the actual Wu class. -/
theorem surfaceWuTwo_halfTranslation (a : Torus) (ha : -a = a) :
    singularModuleCohomologyMap (ZMod 2) 2 (ContinuousMap.ofClass (surfaceHalfTranslation a ha))
      surfaceWuTwo = surfaceWuTwo :=
  cohomologicalWuTwo_homeomorph (surfaceHalfTranslation a ha)
    negativeExceptionalFundamentalClass negativeExceptionalFundamentalClass_isFundamental
    negativeExceptionalFundamentalClass negativeExceptionalFundamentalClass_isFundamental

/-- Every integral lift of the actual Wu class has square divisible by eight. -/
theorem surfaceWuTwo_lift_square_eight_dvd (c : IntegralH2 Surface)
    (hc : integralCohomologyModTwoMap Surface 2 c = surfaceWuTwo) :
    (8 : ℤ) ∣ intersectionForm negativeExceptionalFundamentalClass c c := by
  have h := intersectionSignature_modEight_wu_lift negativeExceptionalFundamentalClass
    negativeExceptionalFundamentalClass_isFundamental c hc
  rw [surface_negativeExceptional_signature] at h
  exact Int.modEq_zero_iff_dvd.mp (h.symm.trans (by decide : (-16 : ℤ) ≡ 0 [ZMOD 8]))

/-- Vanishing of the actual Wu class is equivalent to whole-lattice evenness. -/
theorem surface_lattice_even_iff_wu_zero :
    (intersectionLattice negativeExceptionalFundamentalClass
      negativeExceptionalFundamentalClass_isFundamental).IsEven ↔ surfaceWuTwo = 0 :=
  intersectionLattice_isEven_iff_cohomologicalWuTwo_zero _ _

end Smoothability.Kummer
