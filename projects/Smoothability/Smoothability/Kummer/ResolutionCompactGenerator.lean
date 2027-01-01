/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ResolutionCompactThomClass
public import Smoothability.Kummer.ResolutionHomology
public import Smoothability.Kummer.ResolutionSmooth
public import Smoothability.Kummer.ResolutionSimplyConnected
public import Smoothability.Topology.CompactSupportDuality
public import Smoothability.Topology.ComplexCompactCohomology
public import Smoothability.Topology.IntegralRankOnePrimitive

/-! # The actual integral compact Thom class generates the entire group

Compact-support Poincaré duality proves the group has rank one. Proper fibre
restriction detects value one, so the constructed class is primitive integrally.
-/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability.Kummer

local instance resolutionCompactGeneratorLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.Algebra.instLinear

/-- An actual integral coordinate, obtained by restricting to the entire affine fibre. -/
@[expose] def resolutionCompactFiberCoordinate :
    integralCompactlySupportedCohomology 2 Resolution →ₗ[ℤ] ℤ :=
  complexCompactCohomologyEquiv.toLinearMap.comp
    (integralCompactlySupportedCohomologyProperPullback 2 resolutionOriginFiber
      isProperMap_resolutionOriginFiber)

/-- The fibre coordinate is one on the constructed compact Thom class. -/
theorem resolutionCompactFiberCoordinate_thom :
    resolutionCompactFiberCoordinate resolutionCompactThomClass = 1 := by
  change complexCompactCohomologyEquiv
    (integralCompactlySupportedCohomologyProperPullback 2 resolutionOriginFiber
      isProperMap_resolutionOriginFiber resolutionCompactThomClass) = 1
  rw [resolutionCompactThomClass_fiber, complexCompactCohomologyEquiv_thom]

/-- The original compactly supported cohomology of the resolution is infinite cyclic. -/
theorem nonempty_resolutionCompactCohomologyEquiv :
    Nonempty (integralCompactlySupportedCohomology 2 Resolution ≃ₗ[ℤ] ℤ) := by
  obtain ⟨_, e, _⟩ := TopOrientation.exists_compactSupportCapEquiv
    (E := Model4) (X := Resolution) 2 2 (by simp [Model4])
  exact ⟨e.trans resolutionHomologyTwoEquiv⟩

/-- The actual fibre coordinate is bijective, proved using compact-support duality. -/
theorem resolutionCompactFiberCoordinate_bijective :
    Function.Bijective resolutionCompactFiberCoordinate := by
  obtain ⟨e⟩ := nonempty_resolutionCompactCohomologyEquiv
  exact linearMap_bijective_of_integer_equiv e resolutionCompactFiberCoordinate
    resolutionCompactThomClass resolutionCompactFiberCoordinate_thom

/-- The normalized coordinate on the entire compactly supported integral group. -/
@[expose] def resolutionCompactCohomologyEquiv :
    integralCompactlySupportedCohomology 2 Resolution ≃ₗ[ℤ] ℤ :=
  LinearEquiv.ofBijective resolutionCompactFiberCoordinate
    resolutionCompactFiberCoordinate_bijective

/-- The constructed compact Thom class has coordinate one. -/
theorem resolutionCompactCohomologyEquiv_thom :
    resolutionCompactCohomologyEquiv resolutionCompactThomClass = 1 :=
  resolutionCompactFiberCoordinate_thom

/-- Every actual compactly supported integral class is an integer multiple of this Thom class. -/
theorem span_resolutionCompactThomClass :
    Submodule.span ℤ {resolutionCompactThomClass} = ⊤ :=
  span_singleton_eq_top_of_integer_equiv resolutionCompactCohomologyEquiv
    resolutionCompactFiberCoordinate resolutionCompactThomClass
    resolutionCompactFiberCoordinate_thom

/-- The actual forget-support map sends the compact Thom class to minus twice the base class. -/
theorem resolutionCompactThomClass_absolute :
    integralSingularCohomologyModuleEquiv Resolution 2
      (integralCompactlySupportedToSingularCohomology 2 Resolution resolutionCompactThomClass) =
        (-2 : ℤ) • resolutionBaseCohomologyEquiv projectiveLineCohomologyGenerator := by
  change integralSingularCohomologyModuleEquiv Resolution 2
    (integralCompactlySupportedToSingularCohomology 2 Resolution
      (integralRelativeToCompactlySupportedCohomology 2 resolutionExceptionalSupport
        resolutionIntegralThomClass)) = _
  rw [integralCompactlySupportedToSingularCohomology_representative,
    ← integralRelativeCohomologyModuleEquiv_absolute]
  change (resolutionThomPair.singularCohomologyπ (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2)
    ((integralRelativeCohomologyModuleEquiv 2 _) resolutionIntegralThomClass) = _
  erw [resolutionIntegralThomClass, LinearEquiv.apply_symm_apply]
  rw [resolutionBaseCohomologyEquiv_apply]
  exact resolutionThomAbsoluteClass_eq

/-- In integral coordinates, the entire forget-support map is multiplication by -2. -/
theorem resolutionCompactCohomology_absolute
    (a : integralCompactlySupportedCohomology 2 Resolution) :
    integralSingularCohomologyModuleEquiv Resolution 2
      (integralCompactlySupportedToSingularCohomology 2 Resolution a) =
        (-2 * resolutionCompactCohomologyEquiv a : ℤ) •
          resolutionBaseCohomologyEquiv projectiveLineCohomologyGenerator := by
  have ha : resolutionCompactCohomologyEquiv a • resolutionCompactThomClass = a :=
    resolutionCompactCohomologyEquiv.injective (by
      rw [map_zsmul, resolutionCompactCohomologyEquiv_thom]
      exact mul_one _)
  conv_lhs => rw [← ha]
  rw [map_zsmul, map_zsmul, resolutionCompactThomClass_absolute, smul_smul, mul_comm]

end Smoothability.Kummer
