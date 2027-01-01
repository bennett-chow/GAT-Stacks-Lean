/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProjSpan

/-! # Ground-ring action and principal opens on Proj -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- On a standard chart, the degree-zero action agrees with the
structure morphism. Every coordinate ratio cuts out the exact
intersection of the corresponding standard opens. -/
def nativeDiscProjBaseContract : Prop :=
  ∀ (f : A) (hf : f ∈ 𝒜 1),
    (Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv ≫
        (Proj.toSpecZero 𝒜).appLE ⊤ (Proj.basicOpen 𝒜 f) (by simp) =
      CommRingCat.ofHom (algebraMap (𝒜 0) (Away 𝒜 f)) ≫ Proj.awayToSection 𝒜 f ∧
    ∀ (g : A) (hg : g ∈ 𝒜 1),
      (Proj 𝒜).basicOpen (Proj.awayToSection 𝒜 f (Away.isLocalizationElem hf hg)) =
        Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g

private lemma disc_proj_affine_map (f : A) (hf : f ∈ 𝒜 1) :
    Spec.map (Proj.awayToSection 𝒜 f) ≫ Proj.awayι 𝒜 f hf Nat.one_pos =
      (Proj.isAffineOpen_basicOpen 𝒜 f hf Nat.one_pos).fromSpec := by
  have hu := Proj.isAffineOpen_basicOpen 𝒜 f hf Nat.one_pos
  rw [← cancel_epi hu.isoSpec.hom, hu.isoSpec_hom_fromSpec, ← Category.assoc]
  change (Proj.basicOpenIsoSpec 𝒜 f hf Nat.one_pos).hom ≫ _ = _
  rw [Proj.awayι, Iso.hom_inv_id_assoc]

/-- One comparison of chart immersions identifies both the
coefficient map and the open on which a ratio is invertible. -/
theorem native_disc_proj_base : nativeDiscProjBaseContract 𝒜 := by
  intro f hf
  have hu := Proj.isAffineOpen_basicOpen 𝒜 f hf Nat.one_pos
  constructor
  · apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, ← Scheme.isoSpec_Spec_inv,
      ← IsAffineOpen.fromSpec_top]
    refine (IsAffineOpen.SpecMap_appLE_fromSpec (Proj.toSpecZero 𝒜)
      (isAffineOpen_top _) hu (by simp)).trans ?_
    rw [← disc_proj_affine_map 𝒜 f hf, Category.assoc, Proj.awayι_toSpecZero]
  intro g hg
  have he : hu.fromSpec ⁻¹ᵁ Proj.basicOpen 𝒜 g =
      PrimeSpectrum.basicOpen (Proj.awayToSection 𝒜 f (Away.isLocalizationElem hf hg)) := by
    rw [← disc_proj_affine_map 𝒜 f hf, Scheme.Hom.comp_preimage,
      Proj.awayι_preimage_basicOpen 𝒜 hf Nat.one_pos hg Nat.one_pos]
    rfl
  rw [← hu.fromSpec_image_basicOpen, ← he, Scheme.Hom.image_preimage_eq_opensRange_inf,
    hu.opensRange_fromSpec]

end DifferentialGeometry.PDE.RicciFlow
end
