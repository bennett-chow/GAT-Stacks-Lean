/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModTwoDiagonalDualBasis
public import Smoothability.Topology.ModTwoCartanCross
public import Smoothability.Topology.CohomologicalWuDualBasis
public import Smoothability.Topology.ModuleCrossUnit
/-! # The actual square of the canonical diagonal and the original cohomological Wu class. -/
public section
open CategoryTheory DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Manifold ContDiff
noncomputable section
namespace Smoothability

theorem singularSqTwoFour_eq_zero_of_fourManifold
    (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Model4 X]
    (a : singularModuleCohomology (ZMod 2) 4 X) : singularSqTwoFour X a = 0 := by
  have : Subsingleton (singularModuleCohomology (ZMod 2) 6 X) := ModuleCat.subsingleton_of_isZero
    (isZero_singularModuleCohomology_of_finrank_lt (ZMod 2) X Model4
      (by simp [Model4]))
  exact Subsingleton.elim _ _

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace Model4 X] [SimplyConnectedSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

theorem singularSqTwoFour_diagonal_wu_formula (hE : Module.finrank ℝ E = 4)
    (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u) :
    singularSqTwoFour (X × X) (hE ▸ modTwoDiagonalClass I X) =
      singularModuleCross (ZMod 2) 4 2 6 rfl (modTwoTopClass X u hu) (cohomologicalWuTwo u hu) +
      singularModuleCross (ZMod 2) 2 4 6 rfl (cohomologicalWuTwo u hu) (modTwoTopClass X u hu) := by
  let := modTwoCohomology_finite u hu
  let b := Module.finBasis (ZMod 2) (singularModuleCohomology (ZMod 2) 2 X)
  let d := (modTwoIntersection u).dualBasis (modTwoIntersection_isPerfPair u hu).nondegenerate b
  let T := modTwoTopClass X u hu
  have h04 : singularSqTwoFour (X × X)
      (singularModuleCross (ZMod 2) 0 4 4 rfl (singularModuleOne (ZMod 2) X) T) = 0 := by
    rw [singularModuleCross_one_left, singularSqTwoFour_natural,
      singularSqTwoFour_eq_zero_of_fourManifold, map_zero]
  have h40 : singularSqTwoFour (X × X)
      (singularModuleCross (ZMod 2) 4 0 4 rfl T (singularModuleOne (ZMod 2) X)) = 0 := by
    rw [singularModuleCross_one_right, singularSqTwoFour_natural,
      singularSqTwoFour_eq_zero_of_fourManifold, map_zero]
  have h42 : (∑ i, singularModuleCross (ZMod 2) 4 2 6 rfl
      (singularModuleCup (ZMod 2) 2 2 4 rfl (b i) (b i)) (d i)) =
      singularModuleCross (ZMod 2) 4 2 6 rfl T (cohomologicalWuTwo u hu) := by
    rw [← cohomologicalWuTwo_dualBasis_sum u hu b]
    simp only [modTwoCup_eq_intersection_smul_top u hu, map_sum, map_smul, LinearMap.smul_apply]
    rfl
  have h24 : (∑ i, singularModuleCross (ZMod 2) 2 4 6 rfl (b i)
      (singularModuleCup (ZMod 2) 2 2 4 rfl (d i) (d i))) =
      singularModuleCross (ZMod 2) 2 4 6 rfl (cohomologicalWuTwo u hu) T := by
    rw [← cohomologicalWuTwo_basis_sum u hu b]
    simp only [modTwoCup_eq_intersection_smul_top u hu, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply]
    rfl
  rw [modTwoDiagonalClass_dualBasis_formula I X hE u hu b, map_add, map_add, h04, h40,
    zero_add, add_zero, map_sum]
  simp only [singularSqTwoFour_cross_two_two, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) h42 h24

theorem singularSqTwoFour_diagonal_slant (hE : Module.finrank ℝ E = 4)
    (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u) :
    singularModuleSlant (ZMod 2) 2 4 6 rfl
      (singularSqTwoFour (X × X) (hE ▸ modTwoDiagonalClass I X))
      (integralHomologyModTwoMap X 4 u) = cohomologicalWuTwo u hu := by
  rw [singularSqTwoFour_diagonal_wu_formula I X hE u hu, singularModuleSlant_add_left,
    singularModuleSlant_cross_of_ne (ZMod 2) 2 4 4 2 6 rfl rfl (by decide),
    singularModuleSlant_cross, zero_add]
  have hT : singularModuleEvaluation (ZMod 2) 4 (modTwoTopClass X u hu)
      (integralHomologyModTwoMap X 4 u) = 1 := by
    rw [← modTwoTopEvaluationEquiv_singularEvaluation X u hu]
    exact (modTwoTopEvaluationEquiv X u hu).apply_symm_apply 1
  rw [hT, one_smul]

theorem cohomologicalWuTwo_eq_zero_of_diagonal_square_zero (hE : Module.finrank ℝ E = 4)
    (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u)
    (h : singularSqTwoFour (X × X) (hE ▸ modTwoDiagonalClass I X) = 0) :
    cohomologicalWuTwo u hu = 0 := by
  rw [← singularSqTwoFour_diagonal_slant I X hE u hu, h,
    ← singularModuleSlantLinear_apply, map_zero, LinearMap.zero_apply]
theorem cohomologicalWuTwo_eq_zero_iff_diagonal_square_zero (hE : Module.finrank ℝ E = 4)
    (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u) :
    cohomologicalWuTwo u hu = 0 ↔
      singularSqTwoFour (X × X) (hE ▸ modTwoDiagonalClass I X) = 0 := by
  constructor
  · intro hw
    rw [singularSqTwoFour_diagonal_wu_formula I X hE u hu, hw, map_zero, map_zero,
      LinearMap.zero_apply, add_zero]
  · exact cohomologicalWuTwo_eq_zero_of_diagonal_square_zero I X hE u hu

end Smoothability
