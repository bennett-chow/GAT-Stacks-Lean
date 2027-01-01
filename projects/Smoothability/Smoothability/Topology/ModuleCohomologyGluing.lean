/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleCohomology

/-! # Actual cohomology restriction from a homological Mayer--Vietoris decomposition -/

public section
noncomputable section

open scoped ContinuousMap

namespace Smoothability

variable (k : Type) [CommRing k] (n : ℕ)
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Restriction along the two original maps. -/
@[expose] def singularModuleCohomologyRestriction (f : C(Y, X)) (g : C(Z, X)) :
    singularModuleCohomology k n X →ₗ[k]
      (singularModuleCohomology k n Y × singularModuleCohomology k n Z) :=
  (singularModuleCohomologyMap k n f).prod (singularModuleCohomologyMap k n g)

section Field
variable (K : Type) [Field K] (f : C(Y, X)) (g : C(Z, X))

/-- An actual homology inclusion-sum isomorphism gives the actual cohomology restriction
isomorphism over a field. This follows by natural Kronecker evaluation, in every degree. -/
theorem singularModuleCohomologyRestriction_bijective
    (h : Function.Bijective ((singularModuleHomologyMap K n f).coprod
      (singularModuleHomologyMap K n g))) :
    Function.Bijective (singularModuleCohomologyRestriction K n f g) := by
  let E := LinearEquiv.ofBijective _ h
  constructor
  · intro a b hab
    apply (singularModuleEvaluationEquiv n K).injective
    ext z
    obtain ⟨⟨u, v⟩, rfl⟩ := h.surjective z
    have hf : singularModuleCohomologyMap K n f a = singularModuleCohomologyMap K n f b :=
      congrArg Prod.fst hab
    have hg : singularModuleCohomologyMap K n g a = singularModuleCohomologyMap K n g b :=
      congrArg Prod.snd hab
    simp only [singularModuleEvaluationEquiv_apply, LinearMap.coprod_apply, map_add,
      ← singularModuleEvaluation_natural, hf, hg]
  · rintro ⟨a, b⟩
    let F := (singularModuleEvaluation K n a).coprod (singularModuleEvaluation K n b)
    let l := F.comp E.symm.toLinearMap
    obtain ⟨c, hc⟩ := (singularModuleEvaluationEquiv n K).surjective l
    have hc' : singularModuleEvaluation K n c = l := by simpa using hc
    refine ⟨c, Prod.ext ?_ ?_⟩
    · apply (singularModuleEvaluationEquiv n K).injective
      ext z
      change singularModuleEvaluationEquiv n K
        (singularModuleCohomologyMap K n f c) z = singularModuleEvaluationEquiv n K a z
      rw [singularModuleEvaluationEquiv_apply, singularModuleEvaluationEquiv_apply,
        singularModuleEvaluation_natural, hc']
      have hz : singularModuleHomologyMap K n f z = E (z, 0) := by
        simp [E, LinearMap.coprod_apply]
      rw [hz]
      change F (E.symm (E (z, 0))) = _
      rw [E.symm_apply_apply]
      simp [F]
    · apply (singularModuleEvaluationEquiv n K).injective
      ext z
      change singularModuleEvaluationEquiv n K
        (singularModuleCohomologyMap K n g c) z = singularModuleEvaluationEquiv n K b z
      rw [singularModuleEvaluationEquiv_apply, singularModuleEvaluationEquiv_apply,
        singularModuleEvaluation_natural, hc']
      have hz : singularModuleHomologyMap K n g z = E (0, z) := by
        simp [E, LinearMap.coprod_apply]
      rw [hz]
      change F (E.symm (E (0, z))) = _
      rw [E.symm_apply_apply]
      simp [F]

/-- The cohomology equivalence retains the original two restriction maps. -/
@[expose] def singularModuleCohomologyGluingEquiv
    (h : Function.Bijective ((singularModuleHomologyMap K n f).coprod
      (singularModuleHomologyMap K n g))) :
    singularModuleCohomology K n X ≃ₗ[K]
      (singularModuleCohomology K n Y × singularModuleCohomology K n Z) :=
  LinearEquiv.ofBijective _ (singularModuleCohomologyRestriction_bijective n K f g h)

@[simp]
theorem singularModuleCohomologyGluingEquiv_apply
    (h : Function.Bijective ((singularModuleHomologyMap K n f).coprod
      (singularModuleHomologyMap K n g))) (a : singularModuleCohomology K n X) :
    singularModuleCohomologyGluingEquiv n K f g h a =
      (singularModuleCohomologyMap K n f a, singularModuleCohomologyMap K n g a) := rfl

end Field
end Smoothability
