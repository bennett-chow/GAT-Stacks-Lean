/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleCohomology
public import Smoothability.Topology.ModuleHomologySigma

/-! # Actual field cohomology restrictions on a disjoint union -/

public section
noncomputable section

open CategoryTheory Limits

namespace Smoothability

variable (K : Type) [Field K] (n : ℕ) {ι : Type}
variable (X : ι → Type) [∀ i, TopologicalSpace (X i)]

/-- Pullback along all original summand inclusions. -/
@[expose] def singularModuleCohomologySigmaRestriction :
    singularModuleCohomology K n (Σ i, X i) →ₗ[K]
      (∀ i, singularModuleCohomology K n (X i)) :=
  LinearMap.pi fun i => singularModuleCohomologyMap K n (ContinuousMap.sigmaMk i)

/-- Actual restriction to all summands is bijective, even for an infinite disjoint union. -/
theorem singularModuleCohomologySigmaRestriction_bijective :
    Function.Bijective (singularModuleCohomologySigmaRestriction K n X) := by
  let H := TauCeti.isColimitCofanSingularHomology (fun i => TopCat.of (X i))
    (ModuleCat.{0} K) (ModuleCat.of K K) n
  constructor
  · intro a b hab
    apply (singularModuleEvaluationEquiv n K).injective
    rw [singularModuleEvaluationEquiv_apply, singularModuleEvaluationEquiv_apply]
    have he : ModuleCat.ofHom (singularModuleEvaluation K n a) =
        ModuleCat.ofHom (singularModuleEvaluation K n b) := by
      apply H.hom_ext
      rintro ⟨i⟩
      ext z
      change singularModuleEvaluation K n a
        (singularModuleHomologyMap K n (ContinuousMap.sigmaMk i) z) =
        singularModuleEvaluation K n b
          (singularModuleHomologyMap K n (ContinuousMap.sigmaMk i) z)
      rw [← singularModuleEvaluation_natural, ← singularModuleEvaluation_natural]
      exact congrArg (fun c => singularModuleEvaluation K n c z) (congrFun hab i)
    exact congrArg ModuleCat.Hom.hom he
  · intro a
    let F := Cofan.mk (ModuleCat.of K K)
      (fun i => ModuleCat.ofHom (singularModuleEvaluation K n (a i)))
    let l := (H.desc F).hom
    obtain ⟨b, hb⟩ := (singularModuleEvaluationEquiv n K).surjective l
    have hb' : singularModuleEvaluation K n b = l := by simpa using hb
    refine ⟨b, funext fun i => ?_⟩
    apply (singularModuleEvaluationEquiv n K).injective
    ext z
    rw [singularModuleEvaluationEquiv_apply, singularModuleEvaluationEquiv_apply]
    change singularModuleEvaluation K n
      (singularModuleCohomologyMap K n (ContinuousMap.sigmaMk i) b) z =
      singularModuleEvaluation K n (a i) z
    rw [singularModuleEvaluation_natural, hb']
    exact ConcreteCategory.congr_hom (H.fac F ⟨i⟩) z

/-- The actual cohomology equivalence is the original family of pullbacks. -/
@[expose] def singularModuleCohomologySigmaEquiv :
    singularModuleCohomology K n (Σ i, X i) ≃ₗ[K]
      (∀ i, singularModuleCohomology K n (X i)) :=
  LinearEquiv.ofBijective _ (singularModuleCohomologySigmaRestriction_bijective K n X)

@[simp]
theorem singularModuleCohomologySigmaEquiv_apply
    (a : singularModuleCohomology K n (Σ i, X i)) (i : ι) :
    singularModuleCohomologySigmaEquiv K n X a i =
      singularModuleCohomologyMap K n (ContinuousMap.sigmaMk i) a := rfl

/-- Reconstruction has each prescribed restriction along the original summand inclusion. -/
@[simp]
theorem singularModuleCohomologySigmaEquiv_symm_restrict
    (a : ∀ i, singularModuleCohomology K n (X i)) (i : ι) :
    singularModuleCohomologyMap K n (ContinuousMap.sigmaMk i)
      ((singularModuleCohomologySigmaEquiv K n X).symm a) = a i :=
  congrFun ((singularModuleCohomologySigmaEquiv K n X).apply_symm_apply a) i

end Smoothability
