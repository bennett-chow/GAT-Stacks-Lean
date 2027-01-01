/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted application of the isomorphism open to the given complex point.
-/
import AffineDomainTransfer

/-! # Lifting a complex point through the isomorphism open -/

open AlgebraicGeometry AlgebraicGeometry.AffineComplexCoordinates CategoryTheory

namespace MMPCheck.Projective

/-- Factor the actual complex point through the open and apply the inverse
of the restriction. The result lies over the same complex base point. -/
theorem resolution_lift {M X : Scheme.{0}} (p : M ⟶ X) (s : X ⟶ Spec (CommRingCat.of ℂ))
    (V : X.Opens) [IsIso (p ∣_ V)] (x : OverPoint s) (hx : underlyingPoint s x ∈ V) :
    ∃ y : OverPoint (p ≫ s), y.val ≫ p = x.val := by
  have hr : Set.range x.val ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι V]
    rintro _ ⟨t, rfl⟩
    rw [show t = IsLocalRing.closedPoint ℂ from Subsingleton.elim _ _]
    exact hx
  let u := IsOpenImmersion.lift V.ι x.val hr
  have hu : u ≫ V.ι = x.val := IsOpenImmersion.lift_fac _ _ _
  let z := u ≫ inv (p ∣_ V) ≫ (p ⁻¹ᵁ V).ι
  have he : z ≫ p = x.val := by
    dsimp only [z]
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc, hu]
  refine ⟨⟨z, ?_⟩, he⟩
  rw [← Category.assoc, he]
  exact x.property

end MMPCheck.Projective
