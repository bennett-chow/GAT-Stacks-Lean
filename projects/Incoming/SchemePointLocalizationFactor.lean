/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import SchemePointCoverTopology

/-! SOURCE only: manufacture actual local affine factors, not supplied transition maps. -/

noncomputable section
open CategoryTheory Topology MvPolynomial
namespace AlgebraicGeometry.AffineComplexCoordinates

local notation "S" => Spec (CommRingCat.of ℂ)

variable {Y : Scheme} (fY : Y ⟶ S) {A B : Type}
  [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  (g : Spec (CommRingCat.of A) ⟶ Y)
  (hg : g ≫ fY = Spec.algebraMap ℂ A)
  (j : Spec (CommRingCat.of B) ⟶ Y) [IsOpenImmersion j]
  (hj : j ≫ fY = Spec.algebraMap ℂ B)

include hg hj in
/-- A principal refinement and actual localized algebra map are produced from an open chart. -/
theorem exists_localized_factor (a : Point A)
    (ha : g (a.1 (IsLocalRing.closedPoint ℂ)) ∈ Set.range j) :
    ∃ f : A, pointAlgEquiv A a f ≠ 0 ∧
      (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) ⊆ g ⁻¹' Set.range j ∧
      ∃ φ : B →ₐ[ℂ] Localization.Away f,
        specAlgHom φ ≫ j =
          specAlgHom (Algebra.algHom ℂ A (Localization.Away f)) ≫ g := by
  have hO : IsOpen (g ⁻¹' Set.range j) :=
    j.isOpenEmbedding.isOpen_range.preimage g.continuous
  obtain ⟨_, ⟨f, rfl⟩, haf, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hO _ ha
  have hf : pointAlgEquiv A a f ≠ 0 := (mem_principalDomain_iff f a).mp haf
  let ℓ := specAlgHom (Algebra.algHom ℂ A (Localization.Away f))
  have hrange : Set.range ℓ = (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away f) f
  have H : Set.range (ℓ ≫ g) ⊆ Set.range j := by
    rintro _ ⟨t, rfl⟩
    exact hsub (hrange.le ⟨t, rfl⟩)
  let l := IsOpenImmersion.lift j (ℓ ≫ g) H
  have hl : l ≫ j = ℓ ≫ g := IsOpenImmersion.lift_fac j (ℓ ≫ g) H
  have hbase : l ≫ Spec.algebraMap ℂ B = Spec.algebraMap ℂ (Localization.Away f) := by
    rw [← hj, ← Category.assoc, hl, Category.assoc, hg]
    exact specAlgHom_over (Algebra.algHom ℂ A (Localization.Away f))
  let φ : B →ₐ[ℂ] Localization.Away f := Spec.homEquivAlgHom ⟨l, hbase⟩
  have hφ : specAlgHom φ = l :=
    congrArg Subtype.val (Spec.homEquivAlgHom.symm_apply_apply ⟨l, hbase⟩)
  exact ⟨f, hf, hsub, φ, (congrArg (fun k => k ≫ j) hφ).trans hl⟩

omit [IsOpenImmersion j] in
/-- The localized formula represents the identical original point after the actual chart map. -/
theorem localized_factor_point_eq (f : A)
    (φ : B →ₐ[ℂ] Localization.Away f)
    (hφ : specAlgHom φ ≫ j =
      specAlgHom (Algebra.algHom ℂ A (Localization.Away f)) ≫ g)
    (a : Point A) (hf : pointAlgEquiv A a f ≠ 0) :
    coverPointMap fY j hj (localizedTargetPoint f φ a hf) =
      complexPointMap (Spec.algebraMap ℂ A) fY g hg a := by
  apply Subtype.ext
  have hb := congrArg Subtype.val
    (extendedPoint_to_base (T := Localization.Away f) f a hf)
  change (extendedPoint (T := Localization.Away f) f a hf).1 ≫
    specAlgHom (Algebra.algHom ℂ A (Localization.Away f)) = a.1 at hb
  change ((extendedPoint (T := Localization.Away f) f a hf).1 ≫ specAlgHom φ) ≫ j =
    a.1 ≫ g
  rw [Category.assoc, hφ, ← Category.assoc, hb]

end AlgebraicGeometry.AffineComplexCoordinates
end
