/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscHomogeneous

/-! # Coordinate changes for homogeneous sections -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Dehomogenization in arbitrary degree, including the exact
principal open in any chart and the overlap equality of sections. -/
def nativeDiscGlobalRowContract : Prop :=
  ∀ {N : ℕ}, 0 < N → ∀ {f g k : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) (hk : k ∈ 𝒜 N),
    let s := Proj.awayToSection 𝒜 f (Away.isLocalizationElem hf hk)
    let t := Proj.awayToSection 𝒜 g (Away.isLocalizationElem hg hk)
    let z := Proj.awayToSection 𝒜 f (Away.isLocalizationElem hf hg)
    let U := Proj.basicOpen 𝒜 f
    let V := Proj.basicOpen 𝒜 g
    let a := (Proj 𝒜).presheaf.map (homOfLE (show U ⊓ V ≤ U from inf_le_left)).op
    let b := (Proj 𝒜).presheaf.map (homOfLE (show U ⊓ V ≤ V from inf_le_right)).op
    (Proj 𝒜).basicOpen s = U ⊓ Proj.basicOpen 𝒜 k ∧ a s = (a z) ^ N * b t

private lemma disc_degree_mul {N : ℕ} {f g k : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) (hk : k ∈ 𝒜 N) :
    awayMap 𝒜 hg (show f * g = f * g from rfl) (Away.isLocalizationElem hf hk) =
      awayMap 𝒜 hg rfl (Away.isLocalizationElem hf hg) ^ N *
      awayMap 𝒜 hf (mul_comm f g) (Away.isLocalizationElem hg hk) := by
  apply val_injective
  simp only [Away.isLocalizationElem, awayMap_mk, val_mul, val_pow, Away.val_mk,
    Localization.mk_pow, Localization.mk_mul]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  use 1
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow,
    pow_one, mul_pow]
  ring

private lemma disc_degree_res {N : ℕ} {f g k x : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1)
    (hk : k ∈ 𝒜 N) (e : x = f * g) (h : Proj.basicOpen 𝒜 x ≤ Proj.basicOpen 𝒜 f) :
    (Proj 𝒜).presheaf.map (homOfLE h).op
        (Proj.awayToSection 𝒜 f (Away.isLocalizationElem hf hk)) =
      Proj.awayToSection 𝒜 x (awayMap 𝒜 hg e (Away.isLocalizationElem hf hk)) :=
  ConcreteCategory.congr_hom (Proj.awayMap_awayToSection 𝒜 hg e).symm
    (Away.isLocalizationElem hf hk)

private lemma disc_degree_transition {N : ℕ} {f g k : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1)
    (hk : k ∈ 𝒜 N) (O : (Proj 𝒜).Opens) (e : O = Proj.basicOpen 𝒜 (f * g))
    (a : O ≤ Proj.basicOpen 𝒜 f) (b : O ≤ Proj.basicOpen 𝒜 g) :
    let r := (Proj 𝒜).presheaf.map (homOfLE a).op
    let s := (Proj 𝒜).presheaf.map (homOfLE b).op
    r (Proj.awayToSection 𝒜 f (Away.isLocalizationElem hf hk)) =
      r (Proj.awayToSection 𝒜 f (Away.isLocalizationElem hf hg)) ^ N *
        s (Proj.awayToSection 𝒜 g (Away.isLocalizationElem hg hk)) := by
  subst O
  intro r s
  unfold r s
  rw [disc_degree_res 𝒜 hf hg hk rfl a, disc_degree_res 𝒜 hf hg hg rfl a,
    disc_degree_res 𝒜 hg hf hk (mul_comm f g) b, disc_degree_mul 𝒜 hf hg hk, map_mul, map_pow]

open private disc_proj_affine_map from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProjBase

/-- The numerator may vanish and the chart rings may have zero
divisors. The identity is computed at the product denominator. -/
theorem native_disc_global_row : nativeDiscGlobalRowContract 𝒜 := by
  intro N hN f g k hf hg hk s t z U V a b
  refine ⟨?_, disc_degree_transition 𝒜 hf hg hk _
    (Proj.basicOpen_mul 𝒜 f g).symm inf_le_left inf_le_right⟩
  have hu := Proj.isAffineOpen_basicOpen 𝒜 f hf Nat.one_pos
  have he : hu.fromSpec ⁻¹ᵁ Proj.basicOpen 𝒜 k = PrimeSpectrum.basicOpen s := by
    rw [← disc_proj_affine_map 𝒜 f hf, Scheme.Hom.comp_preimage,
      Proj.awayι_preimage_basicOpen 𝒜 hf Nat.one_pos hk hN]
    rfl
  rw [← hu.fromSpec_image_basicOpen, ← he, Scheme.Hom.image_preimage_eq_opensRange_inf,
    hu.opensRange_fromSpec]

end DifferentialGeometry.PDE.RicciFlow
end
