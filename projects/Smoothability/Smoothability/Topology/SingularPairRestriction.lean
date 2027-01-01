/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeCohomologyRestriction
public import TauCeti.AlgebraicTopology.Singular.Excision

/-! # Singular pairs restricted to embedded subspaces -/

public section
noncomputable section

open CategoryTheory Limits Topology

universe w

namespace Smoothability

/-- The subspace image of a map of pairs lies over its ambient image. -/
theorem simplicialPairRange_left_le {P Q : SSetPair.{w}} (f : P ⟶ Q) :
    SSet.Subcomplex.range f.left ≤ (SSet.Subcomplex.range f.right).preimage Q.hom := by
  rintro n _ ⟨x, rfl⟩
  exact ⟨P.hom.app n x, (congr($(f.w).app n x)).symm⟩

/-- Factor a morphism of simplicial pairs through the restriction to its ambient range. -/
@[expose] def simplicialPairRangeMap {P Q : SSetPair.{w}} (f : P ⟶ Q) :
    P ⟶ Q.restrict (SSet.Subcomplex.range f.right) :=
  SSetPair.homMk (SSet.Subcomplex.lift f.left (simplicialPairRange_left_le f))
    (SSet.Subcomplex.toRange f.right) (by
      ext n x
      apply Subtype.ext
      exact congr($(f.w).app n x))

/-- The range factorization followed by the original inclusion is the original pair map. -/
@[reassoc]
theorem simplicialPairRangeMap_comp {P Q : SSetPair.{w}} (f : P ⟶ Q) :
    simplicialPairRangeMap f ≫ Q.restrictι (SSet.Subcomplex.range f.right) = f := by
  apply MorphismProperty.Arrow.Hom.ext
  · change (simplicialPairRangeMap f).left ≫ (Q.restrictι _).left = f.left
    rw [SSetPair.restrictι_left]
    exact SSet.Subcomplex.lift_ι f.left (simplicialPairRange_left_le f)
  · change (simplicialPairRangeMap f).right ≫ (Q.restrictι _).right = f.right
    rw [SSetPair.restrictι_right]
    exact SSet.Subcomplex.toRange_ι _

/-- An embedded full subpair identifies with the restriction to its ambient range. -/
theorem isIso_simplicialPairRangeMap {P Q : SSetPair.{w}} (f : P ⟶ Q)
    [Mono f.left] [Mono f.right]
    (h : (SSet.Subcomplex.range f.right).preimage Q.hom ≤ SSet.Subcomplex.range f.left) :
    IsIso (simplicialPairRangeMap f) := by
  have hleft : IsIso (simplicialPairRangeMap f).left := by
    have hi (n : SimplexCategoryᵒᵖ) : IsIso ((simplicialPairRangeMap f).left.app n) := by
      refine (isIso_iff_bijective _).mpr ⟨?_, ?_⟩
      · intro x y hxy
        exact injective_of_mono (f.left.app n) (congrArg Subtype.val hxy)
      · intro y
        obtain ⟨x, hx⟩ := h n y.2
        exact ⟨x, Subtype.ext hx⟩
    exact NatIso.isIso_of_isIso_app _
  have hright : IsIso (simplicialPairRangeMap f).right :=
    inferInstanceAs (IsIso (SSet.Subcomplex.toRange f.right))
  let e := MorphismProperty.Comma.isoMk (asIso (simplicialPairRangeMap f).left)
    (asIso (simplicialPairRangeMap f).right) (simplicialPairRangeMap f).w
  have he : e.hom = simplicialPairRangeMap f := by
    apply MorphismProperty.Arrow.Hom.ext <;> rfl
  rw [← he]
  infer_instance

/-- Range factorizations commute with maps between subpairs of the same pair. -/
theorem simplicialPairRangeMap_naturality {P Q T : SSetPair.{w}}
    (f : P ⟶ T) (g : Q ⟶ T) (i : P ⟶ Q) (hi : i ≫ g = f)
    (h : SSet.Subcomplex.range f.right ≤ SSet.Subcomplex.range g.right) :
    simplicialPairRangeMap f ≫ simplicialPairRestrictionMap T h =
      i ≫ simplicialPairRangeMap g := by
  apply MorphismProperty.Arrow.Hom.ext
  · ext n x
    apply Subtype.ext
    exact (congr($(hi).left.app n x)).symm
  · ext n x
    apply Subtype.ext
    exact (congr($(hi).right.app n x)).symm

/-- For a full embedded topological subpair, the singular subspace image is the full preimage
of the singular ambient image. -/
theorem singularPairRange_preimage_le {P Q : TopPair.{w}} (f : P ⟶ Q)
    (hf : IsEmbedding (TopPair.Hom.fst f))
    (hfull : ∀ x, TopPair.Hom.fst f x ∈ Set.range Q.map → x ∈ Set.range P.map) :
    (SSet.Subcomplex.range (TopPair.toSSetPair.map f).right).preimage
        (TopPair.toSSetPair.obj Q).hom ≤
      SSet.Subcomplex.range (TopPair.toSSetPair.map f).left := by
  change (SSet.Subcomplex.range (TopCat.toSSet.map (TopPair.Hom.fst f))).preimage
      (TopCat.toSSet.map Q.map) ≤
    SSet.Subcomplex.range (TopCat.toSSet.map (TopPair.Hom.snd f))
  intro n σ hσ
  have hσ' := hf.isInducing.mem_range_toSSet_map_app_iff n
    ((TopCat.toSSet.map Q.map).app n σ)
  have hh : Set.range (Q.fst.toSSetObjEquiv n ((TopCat.toSSet.map Q.map).app n σ)) ⊆
      Set.range (TopPair.Hom.fst f) := hσ'.mp hσ
  rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app] at hh
  have hs := (TopPair.isEmbedding_snd_of_isEmbedding_fst f hf).isInducing
  apply (hs.mem_range_toSSet_map_app_iff n σ).mpr
  rintro _ ⟨z, rfl⟩
  obtain ⟨x, hx⟩ := hh ⟨z, rfl⟩
  obtain ⟨a, ha⟩ := hfull x (by rw [hx]; exact ⟨_, rfl⟩)
  refine ⟨a, Q.isEmbedding_map.injective ?_⟩
  exact (TopPair.Hom.w_apply f a).trans ((congrArg (TopPair.Hom.fst f) ha).trans hx)

/-- Singular simplices of a full embedded subpair identify with the restriction of the
original singular pair to the ambient image. -/
theorem isIso_singularPairRangeMap {P Q : TopPair.{w}} (f : P ⟶ Q)
    (hf : IsEmbedding (TopPair.Hom.fst f))
    (hfull : ∀ x, TopPair.Hom.fst f x ∈ Set.range Q.map → x ∈ Set.range P.map) :
    IsIso (simplicialPairRangeMap (TopPair.toSSetPair.map f)) := by
  have : Mono (TopPair.Hom.fst f) := (TopCat.mono_iff_injective _).mpr hf.injective
  have : Mono (TopPair.Hom.snd f) :=
    (TopCat.mono_iff_injective _).mpr (TopPair.isEmbedding_snd_of_isEmbedding_fst f hf).injective
  have : Mono (TopPair.toSSetPair.map f).left := by
    rw [TopPair.toSSetPair_map_left]
    exact Functor.map_mono _ _
  have : Mono (TopPair.toSSetPair.map f).right := by
    rw [TopPair.toSSetPair_map_right]
    exact Functor.map_mono _ _
  exact isIso_simplicialPairRangeMap _ (singularPairRange_preimage_le f hf hfull)

end Smoothability
