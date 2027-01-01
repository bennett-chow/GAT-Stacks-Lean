/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleHomology
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Actual singular cohomology and its field-valued Kronecker equivalence -/

public section
noncomputable section

open CategoryTheory
open scoped ContinuousMap

namespace Smoothability

/-- Ordinary singular cohomology with both coefficient objects equal to the displayed ring. -/
abbrev singularModuleCohomology (k : Type) [CommRing k] (n : ℕ)
    (X : Type) [TopologicalSpace X] : ModuleCat.{0} k :=
  (TopCat.of X).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n

variable (k : Type) [CommRing k] (n : ℕ)
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Pullback by the actual continuous map on ordinary singular cohomology. -/
@[expose] def singularModuleCohomologyMap (f : C(X, Y)) :
    singularModuleCohomology k n Y →ₗ[k] singularModuleCohomology k n X :=
  (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
    (TopCat.ofHom f) n).hom

/-- Contravariant composition retains the original point maps. -/
theorem singularModuleCohomologyMap_comp (f : C(X, Y)) (g : C(Y, Z)) :
    singularModuleCohomologyMap k n (g.comp f) =
      (singularModuleCohomologyMap k n f).comp (singularModuleCohomologyMap k n g) := by
  exact congrArg ModuleCat.Hom.hom
    (TopCat.singularCohomologyMap_comp (TopCat.ofHom f) (TopCat.ofHom g) n)

@[simp]
theorem singularModuleCohomologyMap_id :
    singularModuleCohomologyMap k n (ContinuousMap.id X) = LinearMap.id := by
  exact congrArg ModuleCat.Hom.hom (TopCat.singularCohomologyMap_id
    (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k) (TopCat.of X) n)

/-- A homeomorphism induces an injective actual cohomology pullback over every ring. -/
theorem singularModuleCohomologyMap_homeomorph_injective (e : X ≃ₜ Y) :
    Function.Injective (singularModuleCohomologyMap k n (ContinuousMap.ofClass e)) := by
  have he : (ContinuousMap.ofClass e).comp (ContinuousMap.ofClass e.symm) =
      ContinuousMap.id Y := by ext y; exact e.apply_symm_apply y
  have hleft : (singularModuleCohomologyMap k n (ContinuousMap.ofClass e.symm)).comp
      (singularModuleCohomologyMap k n (ContinuousMap.ofClass e)) = LinearMap.id := by
    rw [← singularModuleCohomologyMap_comp, he, singularModuleCohomologyMap_id]
  have hl : Function.LeftInverse
      (singularModuleCohomologyMap k n (ContinuousMap.ofClass e.symm))
      (singularModuleCohomologyMap k n (ContinuousMap.ofClass e)) :=
    fun a => LinearMap.congr_fun hleft a
  exact hl.injective

/-- Evaluation is the actual singular Kronecker pairing, as an ordinary linear map. -/
@[expose] def singularModuleEvaluation :
    singularModuleCohomology k n X →ₗ[k] (singularModuleHomology k n X →ₗ[k] k) :=
  ModuleCat.homLinearEquiv.toLinearMap.comp
    ((TopCat.of X).singularKronecker (R := ModuleCat.of k k) (M := ModuleCat.of k k) k n)

/-- Evaluation of a pullback is evaluation on the actual pushed-forward homology class. -/
theorem singularModuleEvaluation_natural (f : C(X, Y))
    (a : singularModuleCohomology k n Y) (z : singularModuleHomology k n X) :
    singularModuleEvaluation k n (singularModuleCohomologyMap k n f a) z =
      singularModuleEvaluation k n a (singularModuleHomologyMap k n f z) := by
  have h := TopCat.singularKronecker_naturality (R := ModuleCat.of k k)
    (M := ModuleCat.of k k) (TopCat.ofHom f) k n a
  exact congrArg (fun φ => φ z) h

section Field
variable (K : Type) [Field K]

/-- Vector spaces are injective objects, by extending along a linear retraction. -/
theorem moduleCat_injective_field (M : ModuleCat.{0} K) : Injective M where
  factors g f hf := by
    obtain ⟨l, hl⟩ := f.hom.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective f).mp hf))
    refine ⟨ModuleCat.ofHom (g.hom.comp l), ?_⟩
    ext x
    change g (l (f x)) = g x
    exact congrArg g (LinearMap.congr_fun hl x)

/-- Universal coefficients over a field identifies actual cohomology with the dual
of actual homology through the original Kronecker map. -/
@[expose] def singularModuleEvaluationEquiv :
    singularModuleCohomology K n X ≃ₗ[K] (singularModuleHomology K n X →ₗ[K] K) := by
  let : Injective (ModuleCat.of K K) := moduleCat_injective_field K _
  exact ((TopCat.of X).singularKroneckerEquiv (R := ModuleCat.of K K)
    (M := ModuleCat.of K K) K n).trans ModuleCat.homLinearEquiv

@[simp]
theorem singularModuleEvaluationEquiv_apply (a : singularModuleCohomology K n X) :
    singularModuleEvaluationEquiv n K a = singularModuleEvaluation K n a := by
  simp only [singularModuleEvaluationEquiv, LinearEquiv.trans_apply,
    TopCat.singularKroneckerEquiv_apply]
  rfl

/-- A bijection on actual homology induces a bijection on field-valued cohomology. -/
theorem singularModuleCohomologyMap_bijective_of_homology (f : C(X, Y))
    (hf : Function.Bijective (singularModuleHomologyMap K n f)) :
    Function.Bijective (singularModuleCohomologyMap K n f) := by
  let e := LinearEquiv.ofBijective (singularModuleHomologyMap K n f) hf
  constructor
  · intro a b h
    apply (singularModuleEvaluationEquiv n K).injective
    ext z
    obtain ⟨w, rfl⟩ := hf.surjective z
    rw [singularModuleEvaluationEquiv_apply, singularModuleEvaluationEquiv_apply,
      ← singularModuleEvaluation_natural, ← singularModuleEvaluation_natural, h]
  · intro a
    let l := (singularModuleEvaluation K n a).comp e.symm.toLinearMap
    obtain ⟨b, hb⟩ := (singularModuleEvaluationEquiv n K).surjective l
    refine ⟨b, ?_⟩
    apply (singularModuleEvaluationEquiv n K).injective
    ext z
    rw [singularModuleEvaluationEquiv_apply, singularModuleEvaluationEquiv_apply,
      singularModuleEvaluation_natural]
    have hb' : singularModuleEvaluation K n b = l := by simpa using hb
    rw [hb']
    change singularModuleEvaluation K n a (e.symm (e z)) = _
    rw [e.symm_apply_apply]

/-- Finite-dimensional homology gives finite-dimensional cohomology over a field. -/
instance singularModuleCohomology_finite
    [Module.Finite K (singularModuleHomology K n X)] :
    Module.Finite K (singularModuleCohomology K n X) :=
  Module.Finite.equiv (singularModuleEvaluationEquiv n K).symm

/-- The dimension agrees with that of actual homology, through Kronecker evaluation. -/
theorem singularModuleCohomology_finrank :
    Module.finrank K (singularModuleCohomology K n X) =
      Module.finrank K (singularModuleHomology K n X) := by
  rw [(singularModuleEvaluationEquiv n K (X := X)).finrank_eq,
    Subspace.dual_finrank_eq]

end Field
end Smoothability
