/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleHomology
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic
public import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-! # Coefficient-module homology splitting for an actual open cover

The forward map is the sum of the two original inclusion maps. This is the
Mayer–Vietoris input to computations with rational or other ring coefficients.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace Smoothability

variable (k : Type) [CommRing k]
variable {X : Type} [TopologicalSpace X]

/-- Add the homology classes carried by the two actual subspace inclusions. -/
@[expose] def moduleHomologyCoverInclusion (U V : Set X) (n : ℕ) :
    (singularModuleHomology k n U × singularModuleHomology k n V) →ₗ[k]
      singularModuleHomology k n X :=
  (singularModuleHomologyMap k n (ContinuousMap.subtypeVal U)).coprod
    (singularModuleHomologyMap k n (ContinuousMap.subtypeVal V))

@[simp]
theorem moduleHomologyCoverInclusion_apply (U V : Set X) (n : ℕ)
    (c : singularModuleHomology k n U × singularModuleHomology k n V) :
    moduleHomologyCoverInclusion k U V n c =
      singularModuleHomologyMap k n (ContinuousMap.subtypeVal U) c.1 +
        singularModuleHomologyMap k n (ContinuousMap.subtypeVal V) c.2 := rfl

/-- Two neighboring vanishing overlap groups make the actual Mayer–Vietoris
inclusion sum an isomorphism. Neither simple connectivity nor compactness is needed. -/
theorem moduleHomologyCoverInclusion_bijective {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ)
    [Subsingleton (singularModuleHomology k n ↥(U ∩ V))]
    [Subsingleton (singularModuleHomology k (n + 1) ↥(U ∩ V))] :
    Function.Bijective (moduleHomologyCoverInclusion k U V (n + 1)) := by
  let f := SSet.mayerVietorisFromBiprod (ModuleCat.of k k)
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) (n + 1)
  have hmono : Mono f :=
    (TopCat.mayerVietoris_exact₂ (ModuleCat.of k k)
      (X := TopCat.of X) hU hV hUV (n + 1)).mono_g
      (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro c
        change singularModuleHomology k (n + 1) ↥(U ∩ V) at c
        rw [Subsingleton.elim c 0]
        exact map_zero _)
  have hepi : Epi f :=
    (TopCat.mayerVietoris_exact₃ (ModuleCat.of k k)
      (X := TopCat.of X) hU hV hUV (n + 1) n).epi_f
      (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro c
        change (_ : singularModuleHomology k n ↥(U ∩ V)) = _
        exact Subsingleton.elim _ _)
  let HU := (TopCat.toSSet.obj (TopCat.of U)).homology (ModuleCat.of k k) (n + 1)
  let HV := (TopCat.toSSet.obj (TopCat.of V)).homology (ModuleCat.of k k) (n + 1)
  let e := (ModuleCat.biprodIsoProd HU HV).symm
  have hf : Function.Bijective f.hom :=
    ⟨(ModuleCat.mono_iff_injective f).mp hmono,
      (ModuleCat.epi_iff_surjective f).mp hepi⟩
  have hdesc : f = biprod.desc
      (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
        (ModuleCat.of k k) (n + 1))
      (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V)))
        (ModuleCat.of k k) (n + 1)) := by
    apply biprod.hom_ext'
    · rw [biprod.inl_desc]
      exact SSet.inl_mayerVietorisFromBiprod _ _ _ _
    · rw [biprod.inr_desc]
      exact SSet.inr_mayerVietorisFromBiprod _ _ _ _
  have heq : (moduleHomologyCoverInclusion k U V (n + 1) : _ → _) = f.hom ∘ e.hom.hom := by
    funext c
    change _ = (e.hom ≫ f).hom c
    rw [hdesc, biprod.desc_eq, Preadditive.comp_add, ← Category.assoc, ← Category.assoc]
    dsimp only [e, Iso.symm_hom]
    rw [ModuleCat.biprodIsoProd_inv_comp_fst HU HV,
      ModuleCat.biprodIsoProd_inv_comp_snd HU HV]
    rfl
  rw [heq]
  exact hf.comp e.toLinearEquiv.bijective

/-- The actual inclusion sum as a coefficient-module homology equivalence. -/
@[expose] def moduleHomologyCoverEquiv {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ)
    [Subsingleton (singularModuleHomology k n ↥(U ∩ V))]
    [Subsingleton (singularModuleHomology k (n + 1) ↥(U ∩ V))] :
    (singularModuleHomology k (n + 1) U × singularModuleHomology k (n + 1) V) ≃ₗ[k]
      singularModuleHomology k (n + 1) X :=
  LinearEquiv.ofBijective _ (moduleHomologyCoverInclusion_bijective k hU hV hUV n)

@[simp]
theorem moduleHomologyCoverEquiv_apply {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ)
    [Subsingleton (singularModuleHomology k n ↥(U ∩ V))]
    [Subsingleton (singularModuleHomology k (n + 1) ↥(U ∩ V))]
    (c : singularModuleHomology k (n + 1) U × singularModuleHomology k (n + 1) V) :
    moduleHomologyCoverEquiv k hU hV hUV n c = moduleHomologyCoverInclusion k U V (n + 1) c := rfl

end Smoothability
