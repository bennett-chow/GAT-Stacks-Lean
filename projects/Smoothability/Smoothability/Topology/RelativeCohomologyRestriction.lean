/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeCohomologyMayerVietoris

/-! # Relative cohomology on unions of subcomplexes -/

public section
noncomputable section

open CategoryTheory Limits

universe w

namespace Smoothability

/-- The inclusion between restrictions of the same simplicial pair. -/
abbrev simplicialPairRestrictionMap (P : SSetPair.{w})
    {S T : P.right.Subcomplex} (h : S ≤ T) : P.restrict S ⟶ P.restrict T :=
  SSetPair.homMk (SSet.Subcomplex.homOfLE (SSet.Subcomplex.preimage_monotone P.hom h))
    (SSet.Subcomplex.homOfLE h) (by rfl)

instance simplicialPairRestrictionMap_mono_left (P : SSetPair.{w})
    {S T : P.right.Subcomplex} (h : S ≤ T) : Mono (simplicialPairRestrictionMap P h).left :=
  inferInstanceAs (Mono (SSet.Subcomplex.homOfLE (SSet.Subcomplex.preimage_monotone P.hom h)))

instance simplicialPairRestrictionMap_mono_right (P : SSetPair.{w})
    {S T : P.right.Subcomplex} (h : S ≤ T) : Mono (simplicialPairRestrictionMap P h).right :=
  inferInstanceAs (Mono (SSet.Subcomplex.homOfLE h))

/-- Restriction inclusions commute with the inclusion into the original pair. -/
@[reassoc]
theorem simplicialPairRestrictionMap_comp (P : SSetPair.{w})
    {S T : P.right.Subcomplex} (h : S ≤ T) :
    simplicialPairRestrictionMap P h ≫ P.restrictι T = P.restrictι S := by
  apply MorphismProperty.Arrow.Hom.ext
  · change (simplicialPairRestrictionMap P h).left ≫ (P.restrictι T).left =
      (P.restrictι S).left
    simp only [SSetPair.restrictι_left]
    exact SSet.Subcomplex.homOfLE_ι (SSet.Subcomplex.preimage_monotone P.hom h)
  · change (simplicialPairRestrictionMap P h).right ≫ (P.restrictι T).right =
      (P.restrictι S).right
    simp only [SSetPair.restrictι_right]
    exact SSet.Subcomplex.homOfLE_ι h

variable (P : SSetPair.{w}) {A₁ A₂ A₃ A₄ : P.right.Subcomplex}
  (sq : SSet.Subcomplex.BicartSq A₁ A₂ A₃ A₄)

/-- Restricting a pair to a union and intersection gives a pushout on subspaces. -/
theorem simplicialPairRestriction_isPushout_left :
    IsPushout (simplicialPairRestrictionMap P sq.le₁₂).left
      (simplicialPairRestrictionMap P sq.le₁₃).left
      (simplicialPairRestrictionMap P sq.le₂₄).left
      (simplicialPairRestrictionMap P sq.le₃₄).left := by
  have hs : SSet.Subcomplex.BicartSq (A₁.preimage P.hom) (A₂.preimage P.hom)
      (A₃.preimage P.hom) (A₄.preimage P.hom) := by
    constructor
    · rw [← sq.sup_eq]
      rfl
    · rw [← sq.inf_eq]
      rfl
  exact hs.isPushout

/-- Restricting a pair to a union and intersection gives a pushout on ambient simplicial sets. -/
theorem simplicialPairRestriction_isPushout_right :
    IsPushout (simplicialPairRestrictionMap P sq.le₁₂).right
      (simplicialPairRestrictionMap P sq.le₁₃).right
      (simplicialPairRestrictionMap P sq.le₂₄).right
      (simplicialPairRestrictionMap P sq.le₃₄).right :=
  sq.isPushout

/-- Compatible relative cohomology classes on restrictions to two subcomplexes glue on their
union. The maps are the canonical inclusions of restrictions of the original pair. -/
theorem relativeCohomologyRestriction_glue
    {k : Type w} [CommRing k] (R M : ModuleCat.{w} k) [Module.Projective k R] (n : ℕ)
    (a₂ : (((P.restrict A₂).chainComplex R).linearYonedaObj k M).homology n)
    (a₃ : (((P.restrict A₃).chainComplex R).linearYonedaObj k M).homology n)
    (ha : HomologicalComplex.homologyMap
        (simplicialPairCochainMap R M (simplicialPairRestrictionMap P sq.le₁₂)) n a₂ =
      HomologicalComplex.homologyMap
        (simplicialPairCochainMap R M (simplicialPairRestrictionMap P sq.le₁₃)) n a₃) :
    ∃ a₄ : (((P.restrict A₄).chainComplex R).linearYonedaObj k M).homology n,
      HomologicalComplex.homologyMap
        (simplicialPairCochainMap R M (simplicialPairRestrictionMap P sq.le₂₄)) n a₄ = a₂ ∧
      HomologicalComplex.homologyMap
        (simplicialPairCochainMap R M (simplicialPairRestrictionMap P sq.le₃₄)) n a₄ = a₃ := by
  exact relativeMayerVietorisCohomology_glue R M
    (simplicialPairRestriction_isPushout_left P sq)
    (simplicialPairRestriction_isPushout_right P sq) n a₂ a₃ ha

end Smoothability
