/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModTwoFourManifoldCohomology
public import Smoothability.Topology.PuncturedTopHomology
public import Smoothability.Topology.ModuleFirstCohomology
public import Smoothability.Topology.ModuleManifoldCohomology

/-! # Vanishing degrees of actual cohomology on simply connected closed four-manifolds -/

public section
noncomputable section
open CategoryTheory Limits IndexTheory.Donaldson DifferentialGeometry.Topology
namespace Smoothability

/-- Actual degree-three singular cohomology vanishes with every commutative coefficient ring.
The proof uses the original integral cap duality and coefficient evaluation, not assigned Betti
numbers or a substituted cohomology theory. -/
theorem isZero_singularModuleCohomology_three_of_fourManifold (k : Type) [CommRing k]
    (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace Model4 X] [SimplyConnectedSpace X] :
    IsZero (singularModuleCohomology k 3 X) := by
  obtain ⟨u, hu⟩ := exists_fundamentalClass4 X
  have := singularModuleHomologyTwo_projective X u hu
  have : Projective (singularModuleHomology ℤ 2 X) :=
    ModuleCat.projective_of_categoryTheory_projective _
  have := integralHomologyThree_subsingleton (M := X)
  have : Subsingleton (singularModuleHomology ℤ 3 X) :=
    (integralSingularHomologyModuleEquiv 3 X).surjective.subsingleton
  have : Subsingleton (singularModuleCohomology k 3 X) :=
    (integralCoefficientEvaluation_bijective k X 2).injective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

end Smoothability
