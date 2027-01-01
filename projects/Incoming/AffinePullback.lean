/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted audit of the affine charts in the Chow–Lu incoming proof.
-/
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! # Quotient charts for a closed immersion into a scheme with affine opens -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMPCheck.Projective

/-- On the inverse image of an affine open, the immersion is induced by a
quotient map from the actual chart ring. The equality of morphisms allows
both the base and the pointwise linear tests to be checked on this ring. -/
theorem quotient_chart {M Y : Scheme.{0}} (j : M ⟶ Y) [IsClosedImmersion j]
    {R : CommRingCat.{0}} (u : Spec R ⟶ Y) [IsOpenImmersion u] :
    ∃ (I : Ideal R) (k : Spec (CommRingCat.of (R ⧸ I)) ⟶ M),
      IsOpenImmersion k ∧ Set.range k = (j ⁻¹ᵁ u.opensRange : M.Opens) ∧
      k ≫ j = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ u := by
  obtain ⟨I, e, he⟩ := IsClosedImmersion.Spec_iff.mp
    (inferInstance : IsClosedImmersion (pullback.snd j u))
  refine ⟨I, e.inv ≫ pullback.fst j u, inferInstance, ?_, ?_⟩
  · rw [← Scheme.Hom.coe_opensRange, Scheme.Hom.opensRange_comp_of_isIso,
      Scheme.Hom.opensRange_pullbackFst]
  · rw [Category.assoc, pullback.condition, he, Category.assoc, Iso.inv_hom_id_assoc]

end MMPCheck.Projective
