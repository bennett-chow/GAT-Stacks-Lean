/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPrincipal

/-! # Homogeneous extension with exact nonzero locus -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Represent a chart section in every sufficiently large degree.
Padding by its own chart coordinate forces exact support. -/
def nativeDiscHomogeneousContract : Prop :=
  ∀ (f : A) (hf : f ∈ 𝒜 1) (s : Γ(Proj 𝒜, Proj.basicOpen 𝒜 f)),
    ∃ n : ℕ, ∀ N : ℕ, n < N → ∃ (g : A) (hg : g ∈ 𝒜 N),
      f ∣ g ∧ Proj.awayToSection 𝒜 f (Away.isLocalizationElem hf hg) = s ∧
        Proj.basicOpen 𝒜 g = (Proj 𝒜).basicOpen s

open private disc_proj_affine_map from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProjBase

private lemma disc_homogeneous_locus {f g : A} (hf : f ∈ 𝒜 1)
    {N : ℕ} (hg : g ∈ 𝒜 N) (hN : 0 < N) (hd : f ∣ g) :
    Proj.basicOpen 𝒜 g =
      (Proj 𝒜).basicOpen (Proj.awayToSection 𝒜 f (Away.isLocalizationElem hf hg)) := by
  have hu := Proj.isAffineOpen_basicOpen 𝒜 f hf Nat.one_pos
  have he : hu.fromSpec ⁻¹ᵁ Proj.basicOpen 𝒜 g =
      PrimeSpectrum.basicOpen (Proj.awayToSection 𝒜 f (Away.isLocalizationElem hf hg)) := by
    rw [← disc_proj_affine_map 𝒜 f hf, Scheme.Hom.comp_preimage,
      Proj.awayι_preimage_basicOpen 𝒜 hf Nat.one_pos hg hN]
    rfl
  rw [← hu.fromSpec_image_basicOpen, ← he, Scheme.Hom.image_preimage_eq_opensRange_inf,
    hu.opensRange_fromSpec, inf_eq_right.mpr (Proj.basicOpen_mono 𝒜 f g hd)]

/-- Lift the chart section to a fraction and give the
numerator a strictly positive power of the chart coordinate. -/
theorem native_disc_homogeneous : nativeDiscHomogeneousContract 𝒜 := by
  intro f hf s
  obtain ⟨x, hx⟩ :=
    (Proj.basicOpenIsoAway 𝒜 f hf Nat.one_pos).commRingCatIsoToRingEquiv.surjective s
  change Proj.awayToSection 𝒜 f x = s at hx
  obtain ⟨n, y, hy, rfl⟩ := Away.mk_surjective 𝒜 hf x
  refine ⟨n, ?_⟩
  intro N hN
  let g := y * f ^ (N - n)
  have hg : g ∈ 𝒜 N := by
    have H := SetLike.mul_mem_graded hy (SetLike.pow_mem_graded (N - n) hf)
    simpa [smul_eq_mul, Nat.add_sub_of_le hN.le] using H
  have hd : f ∣ g :=
    dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.sub_pos_of_lt hN).ne') _
  have he : Away.isLocalizationElem hf hg = Away.mk 𝒜 hf n y hy := by
    apply val_injective
    simp only [Away.isLocalizationElem, Away.val_mk, pow_one]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    use 1
    simp only [OneMemClass.coe_one, one_mul, g]
    rw [mul_comm y, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hN.le]
  have hs : Proj.awayToSection 𝒜 f (Away.isLocalizationElem hf hg) = s := by rw [he, hx]
  refine ⟨g, hg, hd, hs, ?_⟩
  rw [← hs]
  exact disc_homogeneous_locus 𝒜 hf hg (Nat.zero_le n |>.trans_lt hN) hd

end DifferentialGeometry.PDE.RicciFlow
end
