/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.ModTwoQuotient
public import Smoothability.Topology.CohomologicalWuTwo

/-! # Genuine bases and dimension of actual mod-two middle cohomology -/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace Model4 X] [SimplyConnectedSpace X]
variable (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u)

/-- Actual mod-two cohomology is the entire original integral cohomology modulo two. -/
@[expose] def integralModTwoCohomologyEquiv :
    ModN (IntegralH2 X) 2 ≃ₗ[ZMod 2] singularModuleCohomology (ZMod 2) 2 X :=
  modTwoQuotientEquiv (integralCohomologyModTwoMap X 2)
    (integralCohomologyModTwoMap_two_surjective X u hu)
    (integralCohomologyModTwoMap_two_eq_zero_iff X)

/-- This quotient identification is the original change-of-coefficients map. -/
theorem integralModTwoCohomologyEquiv_mkQ (a : IntegralH2 X) :
    integralModTwoCohomologyEquiv u hu (ModN.mkQ 2 a) =
      integralCohomologyModTwoMap X 2 a := rfl

/-- A genuine basis of the original integral group gives a basis of actual mod-two cohomology. -/
@[expose] def integralBasisModTwo {ι : Type*} (b : Module.Basis ι ℤ (IntegralH2 X)) :
    Module.Basis ι (ZMod 2) (singularModuleCohomology (ZMod 2) 2 X) :=
  modTwoReductionBasis b (integralCohomologyModTwoMap X 2)
    (integralCohomologyModTwoMap_two_surjective X u hu)
    (integralCohomologyModTwoMap_two_eq_zero_iff X)

/-- The new basis consists of the coefficient images of the original basis. -/
theorem integralBasisModTwo_apply {ι : Type*} (b : Module.Basis ι ℤ (IntegralH2 X)) (i : ι) :
    integralBasisModTwo u hu b i = integralCohomologyModTwoMap X 2 (b i) :=
  modTwoReductionBasis_apply b _ _ _ i

include u hu

/-- Actual middle mod-two cohomology is finite dimensional. -/
theorem modTwoCohomology_finite :
    Module.Finite (ZMod 2) (singularModuleCohomology (ZMod 2) 2 X) := by
  let := integralH2_finite u hu
  let := modTwoQuotient_finite (G := IntegralH2 X)
  exact Module.Finite.equiv (integralModTwoCohomologyEquiv u hu)

/-- Its dimension is exactly the rank of the entire original integral lattice. -/
theorem modTwoCohomology_finrank :
    Module.finrank (ZMod 2) (singularModuleCohomology (ZMod 2) 2 X) =
      Module.finrank ℤ (IntegralH2 X) := by
  let := integralH2_free u hu
  let b := Module.Free.chooseBasis ℤ (IntegralH2 X)
  rw [Module.finrank_eq_nat_card_basis (integralBasisModTwo u hu b),
    Module.finrank_eq_nat_card_basis b]

/-- Its cardinality counts the actual mod-two classes, not elements of an auxiliary model. -/
theorem modTwoCohomology_natCard :
    Nat.card (singularModuleCohomology (ZMod 2) 2 X) =
      2 ^ Module.finrank ℤ (IntegralH2 X) := by
  let := integralH2_finite u hu
  let := integralH2_free u hu
  rw [← Nat.card_congr (integralModTwoCohomologyEquiv u hu).toEquiv,
    modTwoQuotient_natCard]

/-- The actual reduced Gram entries are the reductions of the integral Gram entries. -/
theorem integralBasisModTwo_pairing {ι : Type*} (b : Module.Basis ι ℤ (IntegralH2 X))
    (i j : ι) :
    modTwoIntersection u (integralBasisModTwo u hu b i) (integralBasisModTwo u hu b j) =
      (intersectionForm u (b i) (b j) : ZMod 2) := by
  rw [integralBasisModTwo_apply, integralBasisModTwo_apply,
    integralCohomologyModTwoMap_intersection]

end Smoothability
