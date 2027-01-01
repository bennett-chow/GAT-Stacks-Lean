/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu connected-fiber argument.
-/
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.Birational.Birational

/-! # The generic point over the local base

Use the given isomorphism of dense opens to lift the generic point of X.
Its field is already the fraction field of the local ring at the selected
point. No algebraic closure or extension of that field occurs.
-/

open AlgebraicGeometry CategoryTheory Set

namespace MMPCheck

/-- A generic point of the source over the actual fraction field of every
stalk of the target, compatible with the map from the local scheme. -/
theorem generic_birational_lift {M X : Scheme.{0}} [IsIntegral M] [IsIntegral X]
    (p : M ⟶ X) (b : M.PartialIso X) (hb : b.source.ι ≫ p = b.iso.hom ≫ b.target.ι)
    (x : X) : ∃ κ : Spec X.functionField ⟶ M,
      κ ≫ p = Spec.map (CommRingCat.ofHom
        (algebraMap (X.presheaf.stalk x) X.functionField)) ≫ X.fromSpecStalk x ∧
      closure ({κ (IsLocalRing.closedPoint X.functionField)} : Set M) = univ := by
  have : Nonempty b.target := b.dense_target.nonempty.to_subtype
  have : Nonempty b.source := b.dense_source.nonempty.to_subtype
  let t : Spec X.functionField ⟶ X := X.fromSpecStalk (genericPoint X)
  let c : Spec X.functionField := IsLocalRing.closedPoint X.functionField
  have hc : t c = genericPoint X := Scheme.fromSpecStalk_closedPoint
  have inU : range t ⊆ range b.target.ι := by
    rintro _ ⟨z, rfl⟩
    have hz : z = c := Subsingleton.elim (α := PrimeSpectrum X.functionField) _ _
    rw [hz, hc]
    exact ⟨_, genericPoint_eq_of_isOpenImmersion b.target.ι⟩
  let u := IsOpenImmersion.lift b.target.ι t inU
  have hu : u ≫ b.target.ι = t := IsOpenImmersion.lift_fac _ _ _
  have hg : u c = genericPoint b.target.toScheme := by
    apply b.target.ι.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, hu, hc, genericPoint_eq_of_isOpenImmersion]
  refine ⟨u ≫ b.iso.inv ≫ b.source.ι, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, hb, Iso.inv_hom_id_assoc, hu]
    exact (Scheme.SpecMap_stalkSpecializes_fromSpecStalk
      ((genericPoint_spec X).specializes (y := x) trivial)).symm
  · change closure ({b.source.ι (b.iso.inv (u c))} : Set M) = univ
    rw [hg, genericPoint_eq_of_isOpenImmersion, genericPoint_eq_of_isOpenImmersion]
    exact (genericPoint_spec M).def

end MMPCheck
