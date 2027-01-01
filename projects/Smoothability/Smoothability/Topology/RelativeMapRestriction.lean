/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Topology.RelativeCohomologyUnion
/-! # Original restrictions of a map of topological pairs to target subsets. -/
public section
open CategoryTheory Set
noncomputable section
universe w
namespace Smoothability
variable {X Y : TopCat.{w}} (g : X ⟶ Y)

/-- The actual map from the preimage of a subset to that subset. -/
@[expose] def topCatPreimageMap (U : Set Y) : TopCat.of (g ⁻¹' U) ⟶ TopCat.of U :=
  TopCat.ofHom ⟨fun x => ⟨g x, x.property⟩,
    (g.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The original map of restricted pairs over a target subset. -/
@[expose] def topPairPreimageMap {A : Set X} {B : Set Y} (hA : MapsTo g A B) (U : Set Y) :
    TopPair.interPair (g ⁻¹' U) A ⟶ TopPair.interPair U B :=
  TopPair.interPairMap g (fun _ hx => hx) hA

theorem topPairPreimageMap_fst {A : Set X} {B : Set Y} (hA : MapsTo g A B) (U : Set Y) :
    TopPair.Hom.fst (topPairPreimageMap g hA U) = topCatPreimageMap g U := by
  apply TopCat.ext
  intro x
  apply Subtype.ext
  exact TopPair.interPairMap_fst_apply g (fun _ hx => hx) hA x

/-- The ambient restriction carries the actual restricted subspace into the target subspace. -/
theorem topCatPreimageMap_mapsTo {A : Set X} {B : Set Y}
    (hA : MapsTo g A B) (U : Set Y) :
    MapsTo (topCatPreimageMap g U) (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) :=
  fun _ hx => hA hx

/-- A restricted pair map is the original subset-pair map of its ambient restriction. -/
theorem topPairPreimageMap_eq_ofSubsetMap {A : Set X} {B : Set Y}
    (hA : MapsTo g A B) (U : Set Y) :
    topPairPreimageMap g hA U = TopPair.ofSubsetMap (topCatPreimageMap g U)
      (topCatPreimageMap_mapsTo g hA U) := by
  apply TopPair.hom_ext_of_fst
  rw [topPairPreimageMap_fst, TopPair.ofSubsetMap_fst]

/-- Restricting twice commutes with the genuine homeomorphisms flattening nested subspaces. -/
theorem topPairPreimageMap_nested {A : Set X} {B : Set Y}
    (hA : MapsTo g A B) {U W : Set Y} (hUW : U ⊆ W) :
    topPairPreimageMap (topCatPreimageMap g W)
        (topCatPreimageMap_mapsTo g hA W) (Subtype.val ⁻¹' U) ≫
        (interPairNestedIso B hUW).hom =
      (interPairNestedIso A (Set.preimage_mono (f := g) hUW)).hom ≫ topPairPreimageMap g hA U := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro x
  apply Subtype.ext
  change (TopPair.Hom.fst (interPairNestedIso B hUW).hom
      (TopPair.Hom.fst (topPairPreimageMap (topCatPreimageMap g W) _ _) x)).val =
    (TopPair.Hom.fst (topPairPreimageMap g hA U)
      (TopPair.Hom.fst (interPairNestedIso A (Set.preimage_mono (f := g) hUW)).hom x)).val
  erw [interPairNestedIso_hom_fst_apply, topPairPreimageMap_fst, topPairPreimageMap_fst]
  change g x.val.val = g (TopPair.Hom.fst
    (interPairNestedIso A (Set.preimage_mono (f := g) hUW)).hom x).val
  erw [interPairNestedIso_hom_fst_apply]

/-- The original nested restriction induces an isomorphism whenever the flattened one does. -/
theorem isIso_relativeHomology_preimageMap_nested {k : Type w} [CommRing k]
    (R : ModuleCat.{w} k) {A : Set X} {B : Set Y} (hA : MapsTo g A B)
    {U W : Set Y} (hUW : U ⊆ W) (n : ℕ)
    [IsIso (TopPair.singularHomologyMap (topPairPreimageMap g hA U) R n)] :
    IsIso (TopPair.singularHomologyMap
      (topPairPreimageMap (topCatPreimageMap g W)
        (topCatPreimageMap_mapsTo g hA W) (Subtype.val ⁻¹' U)) R n) := by
  let a := TopPair.singularHomologyMap
    (interPairNestedIso A (Set.preimage_mono (f := g) hUW)).hom R n
  let b := TopPair.singularHomologyMap (interPairNestedIso B hUW).hom R n
  let f := TopPair.singularHomologyMap
    (topPairPreimageMap (topCatPreimageMap g W)
      (topCatPreimageMap_mapsTo g hA W) (Subtype.val ⁻¹' U)) R n
  have : IsIso a := Functor.map_isIso (SSetPair.homologyFunctor R n)
    (TopPair.toSSetPair.map (interPairNestedIso A (Set.preimage_mono (f := g) hUW)).hom)
  have : IsIso b := Functor.map_isIso (SSetPair.homologyFunctor R n)
    (TopPair.toSSetPair.map (interPairNestedIso B hUW).hom)
  have he : f ≫ b = a ≫ TopPair.singularHomologyMap (topPairPreimageMap g hA U) R n := by
    erw [← TopPair.singularHomologyMap_comp, topPairPreimageMap_nested g hA hUW,
      TopPair.singularHomologyMap_comp]
    rfl
  have : IsIso (f ≫ b) := by
    rw [he]
    exact (asIso a ≪≫ asIso (TopPair.singularHomologyMap
      (topPairPreimageMap g hA U) R n)).isIso_hom
  exact IsIso.of_isIso_comp_right f b
end Smoothability
