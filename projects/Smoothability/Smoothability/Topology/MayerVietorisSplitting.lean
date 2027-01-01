/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CohomologyProduct
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic
public import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-! # The actual homology splitting of an open cover with vanishing overlap

The forward map is the sum of the two original inclusion maps. This is the
Mayer–Vietoris input to the integral pairing calculation for connected sums.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology

namespace Smoothability

universe u
variable {X : Type u} [TopologicalSpace X]

/-- Add the homology classes carried by the two actual subspace inclusions. -/
@[expose] def homologyCoverInclusion (U V : Set X) (n : ℕ) :
    (integralSingularHomology n U × integralSingularHomology n V) →ₗ[ℤ]
      integralSingularHomology n X :=
  intLinearMapOfAdd
    ((integralSingularHomologyMap n (ContinuousMap.subtypeVal U)).toAddMonoidHom.coprod
      (integralSingularHomologyMap n (ContinuousMap.subtypeVal V)).toAddMonoidHom)

@[simp]
theorem homologyCoverInclusion_apply (U V : Set X) (n : ℕ)
    (c : integralSingularHomology n U × integralSingularHomology n V) :
    homologyCoverInclusion U V n c =
      integralSingularHomologyMap n (ContinuousMap.subtypeVal U) c.1 +
        integralSingularHomologyMap n (ContinuousMap.subtypeVal V) c.2 := rfl

/-- Two neighboring vanishing overlap groups make the actual Mayer–Vietoris
inclusion sum an isomorphism. Neither simple connectivity nor compactness is needed. -/
theorem homologyCoverInclusion_bijective {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ)
    [Subsingleton (integralSingularHomology n ↥(U ∩ V))]
    [Subsingleton (integralSingularHomology (n + 1) ↥(U ∩ V))] :
    Function.Bijective (homologyCoverInclusion U V (n + 1)) := by
  let f := SSet.mayerVietorisFromBiprod integralSingularCoefficients.{u}
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) (n + 1)
  have hmono : Mono f :=
    (TopCat.mayerVietoris_exact₂ integralSingularCoefficients.{u}
      (X := TopCat.of X) hU hV hUV (n + 1)).mono_g
      (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro c
        change integralSingularHomology (n + 1) ↥(U ∩ V) at c
        rw [Subsingleton.elim c 0]
        exact map_zero _)
  have hepi : Epi f :=
    (TopCat.mayerVietoris_exact₃ integralSingularCoefficients.{u}
      (X := TopCat.of X) hU hV hUV (n + 1) n).epi_f
      (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro c
        change (_ : integralSingularHomology n ↥(U ∩ V)) = _
        exact Subsingleton.elim _ _)
  let HU := (TopCat.toSSet.obj (TopCat.of U)).homology integralSingularCoefficients.{u} (n + 1)
  let HV := (TopCat.toSSet.obj (TopCat.of V)).homology integralSingularCoefficients.{u} (n + 1)
  let e := (ModuleCat.biprodIsoProd HU HV).symm
  have hf : Function.Bijective f.hom :=
    ⟨(ModuleCat.mono_iff_injective f).mp hmono,
      (ModuleCat.epi_iff_surjective f).mp hepi⟩
  have hdesc : f = biprod.desc
      (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
        integralSingularCoefficients.{u} (n + 1))
      (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V)))
        integralSingularCoefficients.{u} (n + 1)) := by
    apply biprod.hom_ext'
    · rw [biprod.inl_desc]
      exact SSet.inl_mayerVietorisFromBiprod _ _ _ _
    · rw [biprod.inr_desc]
      exact SSet.inr_mayerVietorisFromBiprod _ _ _ _
  have heq : (homologyCoverInclusion U V (n + 1) : _ → _) = f.hom ∘ e.hom.hom := by
    funext c
    change _ = (e.hom ≫ f).hom c
    rw [hdesc, biprod.desc_eq, Preadditive.comp_add, ← Category.assoc, ← Category.assoc]
    dsimp only [e, Iso.symm_hom]
    rw [ModuleCat.biprodIsoProd_inv_comp_fst HU HV,
      ModuleCat.biprodIsoProd_inv_comp_snd HU HV]
    rfl
  rw [heq]
  exact hf.comp e.toLinearEquiv.bijective

/-- The actual inclusion sum as an integral homology equivalence. -/
@[expose] def homologyCoverEquiv {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ)
    [Subsingleton (integralSingularHomology n ↥(U ∩ V))]
    [Subsingleton (integralSingularHomology (n + 1) ↥(U ∩ V))] :
    (integralSingularHomology (n + 1) U × integralSingularHomology (n + 1) V) ≃ₗ[ℤ]
      integralSingularHomology (n + 1) X :=
  LinearEquiv.ofBijective _ (homologyCoverInclusion_bijective hU hV hUV n)

@[simp]
theorem homologyCoverEquiv_apply {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ)
    [Subsingleton (integralSingularHomology n ↥(U ∩ V))]
    [Subsingleton (integralSingularHomology (n + 1) ↥(U ∩ V))]
    (c : integralSingularHomology (n + 1) U × integralSingularHomology (n + 1) V) :
    homologyCoverEquiv hU hV hUV n c = homologyCoverInclusion U V (n + 1) c := rfl

end Smoothability
