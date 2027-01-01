/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.IntegralFirstCohomology
public import Smoothability.Topology.IntegralCoefficientEvaluation
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! # First singular cohomology of simply connected and empty spaces -/

public section
noncomputable section
open CategoryTheory Limits AlgebraicTopology TauCeti.HurewiczOne

namespace Smoothability
variable (k : Type) [CommRing k] (X : Type) [TopologicalSpace X]

/-- Ordinary first cohomology of a simply connected space vanishes with any commutative ring
of coefficients. The proof uses actual Hurewicz and universal coefficient comparisons. -/
theorem isZero_singularModuleCohomology_one_of_simplyConnected [SimplyConnectedSpace X] :
    IsZero (singularModuleCohomology k 1 X) := by
  have := singularHomologyZero_projective (TopCat.of X) (ModuleCat.of ℤ ℤ)
  let x := Classical.arbitrary X
  have : Subsingleton (Abelianization (FundamentalGroup X x)) := by
    unfold Abelianization
    exact (QuotientGroup.mk'_surjective _).subsingleton
  have : Subsingleton (singularModuleHomology ℤ 1 X) :=
    (hurewiczHomologyAddEquiv (X := TopCat.of X) x).surjective.subsingleton
  have : Subsingleton (singularModuleCohomology k 1 X) :=
    (integralCoefficientEvaluation_bijective k X 0).injective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- First cohomology also vanishes on an empty domain, without choosing a base point. -/
theorem isZero_singularModuleCohomology_one_of_isEmpty [IsEmpty X] :
    IsZero (singularModuleCohomology k 1 X) := by
  have := singularHomologyZero_projective (TopCat.of X) (ModuleCat.of ℤ ℤ)
  have hz : IsZero (singularModuleHomology ℤ 1 X) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat ℤ) 1
      (ModuleCat.of ℤ ℤ) (TopCat.of X) (by decide)
  have : Subsingleton (singularModuleHomology ℤ 1 X) := ModuleCat.subsingleton_of_isZero hz
  have : Subsingleton (singularModuleCohomology k 1 X) :=
    (integralCoefficientEvaluation_bijective k X 0).injective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

end Smoothability
