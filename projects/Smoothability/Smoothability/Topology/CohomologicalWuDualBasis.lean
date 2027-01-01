/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CohomologicalWuCup
public import Mathlib.LinearAlgebra.BilinearForm.Properties
/-! # Genuine cup-dual basis expressions for the original degree-two Wu class. -/
public section
open DifferentialGeometry.Topology IndexTheory.Donaldson
noncomputable section
namespace Smoothability
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace Model4 X] [SimplyConnectedSpace X]
  (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u)
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem cohomologicalWuTwo_dualBasis_sum
    (b : Module.Basis ι (ZMod 2) (singularModuleCohomology (ZMod 2) 2 X)) :
    (∑ i, modTwoIntersection u (b i) (b i) •
      (modTwoIntersection u).dualBasis (modTwoIntersection_isPerfPair u hu).nondegenerate b i) =
      cohomologicalWuTwo u hu := by
  simpa only [LinearMap.BilinForm.dualBasis_repr_apply, cohomologicalWuTwo_pairing] using
    ((modTwoIntersection u).dualBasis (modTwoIntersection_isPerfPair u hu).nondegenerate b).sum_repr
      (cohomologicalWuTwo u hu)

theorem cohomologicalWuTwo_basis_sum
    (b : Module.Basis ι (ZMod 2) (singularModuleCohomology (ZMod 2) 2 X)) :
    (∑ i, modTwoIntersection u
      ((modTwoIntersection u).dualBasis (modTwoIntersection_isPerfPair u hu).nondegenerate b i)
      ((modTwoIntersection u).dualBasis (modTwoIntersection_isPerfPair u hu).nondegenerate b i) •
        b i) = cohomologicalWuTwo u hu := by
  simpa only [LinearMap.BilinForm.dualBasis_dualBasis
    (modTwoIntersection_isPerfPair u hu).nondegenerate (modTwoIntersection_isSymm u hu)] using
    cohomologicalWuTwo_dualBasis_sum u hu
      ((modTwoIntersection u).dualBasis (modTwoIntersection_isPerfPair u hu).nondegenerate b)
end Smoothability
