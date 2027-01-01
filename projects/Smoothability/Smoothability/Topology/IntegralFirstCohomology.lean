/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CircleHomology
public import Smoothability.Topology.ModuleCohomology
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.Topology.ContinuousMap.Algebra

/-! # Integral first cohomology and winding classes

Zeroth singular homology is a coproduct of copies of the coefficient module. Its projectivity
kills the first Ext term, so integral first cohomology is naturally dual to first homology.
-/

public section
noncomputable section

open CategoryTheory Limits AlgebraicTopology TauCeti.HurewiczOne

universe w

namespace Smoothability

/-- Zeroth singular homology with projective module coefficients is projective. -/
theorem singularHomologyZero_projective {k : Type w} [Ring k]
    (X : TopCat.{w}) (R : ModuleCat.{w} k) [Module.Projective k R] :
    Projective (((singularHomologyFunctor (ModuleCat.{w} k) 0).obj R).obj X) := by
  have : Projective R := ModuleCat.projective_of_categoryTheory_projective R
  exact Projective.of_iso (X.singularHomology₀Iso R).symm inferInstance

/-- The degree-one universal coefficient map is bijective over a principal ideal domain,
without hypotheses on the higher homology of the space. -/
theorem singularFirstKronecker_bijective {k : Type w} [CommRing k]
    [NoZeroDivisors k] [IsPrincipalIdealRing k] (X : TopCat.{w})
    (R M : ModuleCat.{w} k) [Module.Projective k R] :
    Function.Bijective (X.singularKronecker (R := R) (M := M) k 1) := by
  have := singularHomologyZero_projective X R
  refine ⟨?_, X.singularKronecker_surjective R M 1⟩
  rw [← LinearMap.ker_eq_bot,
    (X.exact_singularExtToCohomology_singularKronecker R M 0).linearMap_ker_eq,
    LinearMap.range_eq_bot]
  exact LinearMap.ext fun e => by
    rw [Abelian.Ext.eq_zero_of_projective e, map_zero, LinearMap.zero_apply]

/-- First integral singular cohomology is the integral dual of actual first singular homology. -/
@[expose] def integralFirstEvaluationEquiv (X : Type) [TopologicalSpace X] :
    singularModuleCohomology ℤ 1 X ≃ₗ[ℤ] (singularModuleHomology ℤ 1 X →ₗ[ℤ] ℤ) :=
  (LinearEquiv.ofBijective _ (singularFirstKronecker_bijective (TopCat.of X)
    (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ))).trans ModuleCat.homLinearEquiv

/-- The degree-one comparison is the original Kronecker evaluation. -/
theorem integralFirstEvaluationEquiv_apply (X : Type) [TopologicalSpace X]
    (a : singularModuleCohomology ℤ 1 X) :
    integralFirstEvaluationEquiv X a = singularModuleEvaluation ℤ 1 a := rfl

/-- In a path-connected space, each first integral homology class is represented by a loop
at any prescribed base point. -/
theorem singularFirstHomology_loopClass_surjective (X : TopCat) [PathConnectedSpace X] (x : X) :
    Function.Surjective (fun γ : Path x x => H₁AddEquivHomology X (loopClass γ)) := by
  intro a
  obtain ⟨a, rfl⟩ := (hurewiczHomologyAddEquiv (X := X) x).surjective a
  induction a using Additive.rec with | ofMul a =>
  induction a using Quot.ind with | mk p =>
  obtain ⟨p⟩ := p
  induction p using Path.Homotopic.Quotient.ind with | mk γ =>
  refine ⟨γ, ?_⟩
  rw [Abelianization.mk_eq_of, hurewiczHomologyAddEquiv_ofMul_of_mk]

/-- The integral first cohomology class of the circle normalized by positive winding. -/
@[expose] def circleWindingCohomologyClass : singularModuleCohomology ℤ 1 Circle :=
  (integralFirstEvaluationEquiv Circle).symm circleFirstHomologyEquiv.toLinearMap

/-- The winding class evaluates by the original integer winding coordinate on homology. -/
theorem circleWindingCohomologyClass_evaluation (a : singularModuleHomology ℤ 1 Circle) :
    singularModuleEvaluation ℤ 1 circleWindingCohomologyClass a = circleFirstHomologyEquiv a := by
  have h := (integralFirstEvaluationEquiv Circle).apply_symm_apply
    circleFirstHomologyEquiv.toLinearMap
  rw [integralFirstEvaluationEquiv_apply] at h
  exact LinearMap.congr_fun h a

/-- First integral circle cohomology is the integers, normalized by evaluation on
positive winding. -/
@[expose] def circleFirstCohomologyEquiv : singularModuleCohomology ℤ 1 Circle ≃ₗ[ℤ] ℤ :=
  (integralFirstEvaluationEquiv Circle).trans
    ((LinearEquiv.arrowCongr circleFirstHomologyEquiv (LinearEquiv.refl ℤ ℤ)).trans
      (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ))

/-- The circle cohomology coordinate is evaluation on the positive winding homology generator. -/
theorem circleFirstCohomologyEquiv_apply (a : singularModuleCohomology ℤ 1 Circle) :
    circleFirstCohomologyEquiv a =
      singularModuleEvaluation ℤ 1 a (circleFirstHomologyEquiv.symm 1) := by
  simp [circleFirstCohomologyEquiv, LinearEquiv.arrowCongr_apply,
    LinearMap.ringLmapEquivSelf_apply, integralFirstEvaluationEquiv_apply]

/-- The original winding class is the positive generator of first circle cohomology. -/
@[simp]
theorem circleFirstCohomologyEquiv_winding :
    circleFirstCohomologyEquiv circleWindingCohomologyClass = 1 := by
  rw [circleFirstCohomologyEquiv_apply, circleWindingCohomologyClass_evaluation,
    LinearEquiv.apply_symm_apply]

/-- The winding class generates all of integral first circle cohomology. -/
theorem span_circleWindingCohomologyClass :
    Submodule.span ℤ {circleWindingCohomologyClass} = ⊤ := by
  refine (Submodule.span_singleton_eq_top_iff ℤ _).mpr fun a =>
    ⟨circleFirstCohomologyEquiv a, circleFirstCohomologyEquiv.injective ?_⟩
  calc
    _ = circleFirstCohomologyEquiv a • circleFirstCohomologyEquiv _ :=
      circleFirstCohomologyEquiv.map_smul' _ _
    _ = _ := by rw [circleFirstCohomologyEquiv_winding]; exact mul_one _

variable {X : Type} [TopologicalSpace X]

/-- Pulling the winding class back along an actual map evaluates a loop by its image winding. -/
theorem circleWindingCohomologyClass_pullback_loop (f : C(X, Circle)) {x : X} (γ : Path x x) :
    singularModuleEvaluation ℤ 1
      (singularModuleCohomologyMap ℤ 1 f circleWindingCohomologyClass)
      (H₁AddEquivHomology (TopCat.of X) (loopClass γ)) = Circle.degree (γ.map f.continuous) := by
  erw [singularModuleEvaluation_natural, circleWindingCohomologyClass_evaluation]
  change circleFirstHomologyEquiv
    ((HomologicalComplex.homologyMap ((TauCeti.singularChains ℤ).map (TopCat.ofHom f)) 1).hom
      (H₁AddEquivHomology (TopCat.of X) (loopClass γ))) = _
  erw [homologyMap_H₁AddEquivHomology_loopClass, circleFirstHomologyEquiv_loopClass]

/-- The integral winding class is additive under pointwise multiplication of circle maps. -/
theorem circleWindingCohomologyClass_mul [PathConnectedSpace X] (f g : C(X, Circle)) :
    singularModuleCohomologyMap ℤ 1 (f * g) circleWindingCohomologyClass =
      singularModuleCohomologyMap ℤ 1 f circleWindingCohomologyClass +
        singularModuleCohomologyMap ℤ 1 g circleWindingCohomologyClass := by
  apply (integralFirstEvaluationEquiv X).injective
  rw [integralFirstEvaluationEquiv_apply, integralFirstEvaluationEquiv_apply, map_add]
  ext a
  rw [LinearMap.add_apply]
  obtain ⟨γ, rfl⟩ := singularFirstHomology_loopClass_surjective
    (TopCat.of X) (Classical.arbitrary X) a
  simp only [circleWindingCohomologyClass_pullback_loop]
  have hγ : γ.map (f * g).continuous = (γ.map f.continuous).mul (γ.map g.continuous) := by
    ext t
    rfl
  rw [hγ, Circle.degree_mul]

/-- Squaring an actual circle map doubles the pullback of the integral winding class. -/
theorem circleWindingCohomologyClass_sq [PathConnectedSpace X] (f : C(X, Circle)) :
    singularModuleCohomologyMap ℤ 1 (f ^ 2) circleWindingCohomologyClass =
      (2 : ℤ) • singularModuleCohomologyMap ℤ 1 f circleWindingCohomologyClass := by
  rw [pow_two, circleWindingCohomologyClass_mul]
  exact (two_zsmul _).symm

end Smoothability
