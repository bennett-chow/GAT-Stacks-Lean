/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProjBase

/-! # Transition identity for the standard charts of Proj -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The actual standard projective sections satisfy all four
coordinate-cover clauses, with equality on the full overlaps. -/
def nativeDiscProjCoverContract : Prop :=
  ∀ {ι : Type*} (v : ι → A) (h : ∀ i, v i ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    nativeDiscCoordinateCover (fun i => Proj.basicOpen 𝒜 (v i))
      (fun i j => Proj.awayToSection 𝒜 (v i) (Away.isLocalizationElem (h i) (h j)))

private lemma disc_ratio_one {f : A} (hf : f ∈ 𝒜 1) :
    Away.isLocalizationElem hf hf = 1 := by
  apply val_injective
  simp only [Away.isLocalizationElem, Away.val_mk, val_one, pow_one]
  exact Localization.mk_self ⟨f, _⟩

private lemma disc_ratio_mul {f g k : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) (hk : k ∈ 𝒜 1) :
    awayMap 𝒜 hg (show f * g = f * g from rfl) (Away.isLocalizationElem hf hk) =
      awayMap 𝒜 hg rfl (Away.isLocalizationElem hf hg) *
      awayMap 𝒜 hf (mul_comm f g) (Away.isLocalizationElem hg hk) := by
  apply val_injective
  simp only [Away.isLocalizationElem, awayMap_mk, val_mul, Away.val_mk, Localization.mk_mul]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  use 1
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, pow_one]
  ring

private lemma disc_ratio_res {f g k x : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1)
    (hk : k ∈ 𝒜 1) (e : x = f * g) (h : Proj.basicOpen 𝒜 x ≤ Proj.basicOpen 𝒜 f) :
    (Proj 𝒜).presheaf.map (homOfLE h).op
        (Proj.awayToSection 𝒜 f (Away.isLocalizationElem hf hk)) =
      Proj.awayToSection 𝒜 x (awayMap 𝒜 hg e (Away.isLocalizationElem hf hk)) :=
  ConcreteCategory.congr_hom (Proj.awayMap_awayToSection 𝒜 hg e).symm
    (Away.isLocalizationElem hf hk)

private lemma disc_ratio_transition {f g k : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1)
    (hk : k ∈ 𝒜 1) (O : (Proj 𝒜).Opens) (e : O = Proj.basicOpen 𝒜 (f * g))
    (a : O ≤ Proj.basicOpen 𝒜 f) (b : O ≤ Proj.basicOpen 𝒜 g) :
    let r := (Proj 𝒜).presheaf.map (homOfLE a).op
    let s := (Proj 𝒜).presheaf.map (homOfLE b).op
    r (Proj.awayToSection 𝒜 f (Away.isLocalizationElem hf hk)) =
      r (Proj.awayToSection 𝒜 f (Away.isLocalizationElem hf hg)) *
        s (Proj.awayToSection 𝒜 g (Away.isLocalizationElem hg hk)) := by
  subst O
  intro r s
  unfold r s
  rw [disc_ratio_res 𝒜 hf hg hk rfl a, disc_ratio_res 𝒜 hf hg hg rfl a,
    disc_ratio_res 𝒜 hg hf hk (mul_comm f g) b, disc_ratio_mul 𝒜 hf hg hk, map_mul]

/-- Obtain the coordinate cover from the graded ring. The
transition law is computed in the localization at the product. -/
theorem native_disc_proj_cover : nativeDiscProjCoverContract 𝒜 := by
  intro ι v h hv
  refine ⟨?_, ?_, fun i j => (native_disc_proj_base 𝒜 (v i) (h i)).2 (v j) (h j), ?_⟩
  · intro m
    apply TopologicalSpace.Opens.mem_iSup.mp
    rw [Proj.iSup_basicOpen_eq_top' 𝒜 v (fun i => ⟨1, h i⟩) hv]
    exact trivial
  · intro i
    change Proj.awayToSection 𝒜 (v i) (Away.isLocalizationElem (h i) (h i)) = 1
    rw [disc_ratio_one 𝒜 (h i), map_one]
  · intro i k j
    exact disc_ratio_transition 𝒜 (h i) (h k) (h j) _
      (Proj.basicOpen_mul 𝒜 (v i) (v k)).symm inf_le_left inf_le_right

end DifferentialGeometry.PDE.RicciFlow
end
