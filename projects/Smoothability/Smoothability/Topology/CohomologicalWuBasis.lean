/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModTwoCohomologyBasis

/-! # Finite basis criteria for the actual cohomological Wu class -/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace Model4 X] [SimplyConnectedSpace X]
variable (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u)

/-- A genuine mod-two basis detects the entire Wu class through its diagonal cup values. -/
theorem cohomologicalWuTwo_eq_zero_iff_basis {ι : Type*}
    (b : Module.Basis ι (ZMod 2) (singularModuleCohomology (ZMod 2) 2 X)) :
    cohomologicalWuTwo u hu = 0 ↔ ∀ i, modTwoIntersection u (b i) (b i) = 0 := by
  rw [cohomologicalWuTwo_eq_zero_iff]
  constructor
  · exact fun h i => h (b i)
  · intro h
    have hf : modTwoDiagonalFunctional (modTwoIntersection u)
        (modTwoIntersection_isSymm u hu) = 0 := by
      apply b.ext
      exact h
    intro a
    exact LinearMap.congr_fun hf a

/-- On any actual integral basis, Wu vanishing is exactly evenness of every diagonal entry. -/
theorem cohomologicalWuTwo_eq_zero_iff_integralBasis {ι : Type*}
    (b : Module.Basis ι ℤ (IntegralH2 X)) :
    cohomologicalWuTwo u hu = 0 ↔ ∀ i, Even (intersectionForm u (b i) (b i)) := by
  rw [cohomologicalWuTwo_eq_zero_iff_basis u hu (integralBasisModTwo u hu b)]
  simp only [integralBasisModTwo_pairing, ZMod.intCast_eq_zero_iff_even]

/-- The basis criterion applies to a true basis of the whole lattice. -/
theorem intersectionLattice_even_iff_integralBasis {ι : Type*}
    (b : Module.Basis ι ℤ (IntegralH2 X)) :
    (intersectionLattice u hu).IsEven ↔ ∀ i, Even (intersectionForm u (b i) (b i)) := by
  rw [intersectionLattice_isEven_iff_cohomologicalWuTwo_zero,
    cohomologicalWuTwo_eq_zero_iff_integralBasis u hu b]

end Smoothability
