/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SingularPairRestriction

/-! # Relative cohomology over a two-set open cover -/

public section
noncomputable section

open CategoryTheory Limits Topology

universe w

namespace Smoothability

variable {X : TopCat.{w}} (A U : Set X)

/-- The ambient singular simplices of the restriction `(U, U ∩ A)` of `(X, A)`. -/
abbrev singularInterPairSubcomplex :
    (TopPair.toSSetPair.obj (TopPair.ofSubset A)).right.Subcomplex :=
  SSet.Subcomplex.range (TopPair.toSSetPair.map (TopPair.excisionMap U A)).right

/-- Membership in the restricted ambient singular subcomplex is the original image condition. -/
theorem mem_singularInterPairSubcomplex_iff (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj X).obj n) :
    σ ∈ (singularInterPairSubcomplex A U).obj n ↔ Set.range (X.toSSetObjEquiv n σ) ⊆ U := by
  change σ ∈ (SSet.Subcomplex.range
    (TopCat.toSSet.map (TopPair.Hom.fst (TopPair.excisionMap U A)))).obj n ↔ _
  have hf : TopPair.Hom.fst (TopPair.excisionMap U A) =
      TopCat.ofHom (ContinuousMap.subtypeVal U) := by
    ext x
    exact TopPair.excisionMap_fst_apply U A x
  rw [hf]
  exact TopCat.mem_range_toSSet_subtypeVal_iff U n σ

/-- The singular pair of the restriction maps to the original singular pair restricted to
the simplices whose images lie in `U`. -/
abbrev singularInterPairRangeMap :
    TopPair.toSSetPair.obj (TopPair.interPair U A) ⟶
      (TopPair.toSSetPair.obj (TopPair.ofSubset A)).restrict (singularInterPairSubcomplex A U) :=
  simplicialPairRangeMap (TopPair.toSSetPair.map (TopPair.excisionMap U A))

instance singularInterPairRangeMap_isIso : IsIso (singularInterPairRangeMap A U) := by
  apply isIso_singularPairRangeMap
  · have hf : (TopPair.Hom.fst (TopPair.excisionMap U A) : U → X) = Subtype.val :=
      funext (TopPair.excisionMap_fst_apply U A)
    rw [hf]
    exact IsEmbedding.subtypeVal
  · rintro x ⟨y, hy⟩
    have hy' : y.1 = x.1 := hy.trans (TopPair.excisionMap_fst_apply U A x)
    exact ⟨⟨x, (hy' ▸ y.2 : x.1 ∈ A)⟩, rfl⟩

/-- The intersection and union of ambient restricted singular subcomplexes are the ones
required by the relative small-chain theorem. -/
theorem singularInterPairSubcomplex_bicart (V : Set X) :
    SSet.Subcomplex.BicartSq (singularInterPairSubcomplex A (U ∩ V))
      (singularInterPairSubcomplex A U) (singularInterPairSubcomplex A V)
      ((TopPair.ofSubset A).smallSingularSubcomplex ![U, V]) := by
  constructor
  · ext n σ
    change (σ ∈ (singularInterPairSubcomplex A U).obj n ∨
      σ ∈ (singularInterPairSubcomplex A V).obj n) ↔ _
    erw [mem_singularInterPairSubcomplex_iff, mem_singularInterPairSubcomplex_iff,
      TopPair.mem_smallSingularSubcomplex_iff]
    change (_ ∨ _) ↔ ∃ i : Fin 2, Set.range (X.toSSetObjEquiv n σ) ⊆ ![U, V] i
    simp only [Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  · ext n σ
    change (σ ∈ (singularInterPairSubcomplex A U).obj n ∧
      σ ∈ (singularInterPairSubcomplex A V).obj n) ↔ _
    erw [mem_singularInterPairSubcomplex_iff, mem_singularInterPairSubcomplex_iff,
      mem_singularInterPairSubcomplex_iff]
    exact Set.subset_inter_iff.symm

/-- Inclusion of restrictions of a pair to nested ambient subsets. -/
abbrev interPairInclusion {U V : Set X} (h : U ⊆ V) :
    TopPair.interPair U A ⟶ TopPair.interPair V A :=
  TopPair.interPairMap (𝟙 X) h (Set.mapsTo_id A)

/-- The inclusion of restrictions commutes with the original ambient inclusion. -/
@[reassoc]
theorem interPairInclusion_comp {U V : Set X} (h : U ⊆ V) :
    interPairInclusion A h ≫ TopPair.excisionMap V A = TopPair.excisionMap U A := by
  apply TopPair.hom_ext_of_fst
  ext x
  change TopPair.Hom.fst (TopPair.excisionMap V A)
    (TopPair.Hom.fst (interPairInclusion A h) x) =
      TopPair.Hom.fst (TopPair.excisionMap U A) x
  rw [TopPair.excisionMap_fst_apply, TopPair.excisionMap_fst_apply]
  exact TopPair.interPairMap_fst_apply (𝟙 X) h (Set.mapsTo_id A) x

/-- The ambient singular subcomplex restriction is monotone in the subset. -/
theorem singularInterPairSubcomplex_mono {U V : Set X} (h : U ⊆ V) :
    singularInterPairSubcomplex A U ≤ singularInterPairSubcomplex A V := by
  intro n σ hσ
  exact (mem_singularInterPairSubcomplex_iff A V n σ).mpr
    (((mem_singularInterPairSubcomplex_iff A U n σ).mp hσ).trans h)

/-- The comparison of singular pairs commutes with the actual inclusions of restrictions. -/
theorem singularInterPairRangeMap_naturality {U V : Set X} (h : U ⊆ V) :
    singularInterPairRangeMap A U ≫ simplicialPairRestrictionMap
        (TopPair.toSSetPair.obj (TopPair.ofSubset A)) (singularInterPairSubcomplex_mono A h) =
      TopPair.toSSetPair.map (interPairInclusion A h) ≫ singularInterPairRangeMap A V := by
  apply simplicialPairRangeMap_naturality
  rw [← Functor.map_comp, interPairInclusion_comp]

variable {k : Type w} [CommRing k] (R M : ModuleCat.{w} k)

/-- The cohomology comparison between a restricted singular pair and the original topological
restriction, induced by its canonical pair isomorphism. -/
@[expose] def singularInterPairCohomologyEquiv (n : ℕ) :
    simplicialPairCohomology R M
        ((TopPair.toSSetPair.obj (TopPair.ofSubset A)).restrict
          (singularInterPairSubcomplex A U)) n ≃ₗ[k]
      (TopPair.interPair U A).singularCohomology R k M n :=
  (asIso (simplicialPairCohomologyMap R M (singularInterPairRangeMap A U) n)).toLinearEquiv

/-- The comparison sends restriction between singular subcomplexes to the original topological
cohomology restriction. -/
theorem singularInterPairCohomologyEquiv_naturality {U V : Set X} (h : U ⊆ V) (n : ℕ)
    (a : simplicialPairCohomology R M
      ((TopPair.toSSetPair.obj (TopPair.ofSubset A)).restrict
        (singularInterPairSubcomplex A V)) n) :
    singularInterPairCohomologyEquiv A U R M n
        (simplicialPairCohomologyMap R M (simplicialPairRestrictionMap
          (TopPair.toSSetPair.obj (TopPair.ofSubset A))
          (singularInterPairSubcomplex_mono A h)) n a) =
      TopPair.singularCohomologyMap (interPairInclusion A h) n
        (singularInterPairCohomologyEquiv A V R M n a) := by
  change simplicialPairCohomologyMap R M (singularInterPairRangeMap A U) n
      (simplicialPairCohomologyMap R M _ n a) =
    simplicialPairCohomologyMap R M (TopPair.toSSetPair.map (interPairInclusion A h)) n
      (simplicialPairCohomologyMap R M (singularInterPairRangeMap A V) n a)
  rw [← ConcreteCategory.comp_apply, ← simplicialPairCohomologyMap_comp,
    singularInterPairRangeMap_naturality, simplicialPairCohomologyMap_comp]
  rfl

/-- Restricting first to any singular subcomplex containing the chart simplices and then to the
chart computes the original topological restriction map. -/
theorem singularInterPairCohomologyEquiv_restrictι (n : ℕ)
    (T : (TopPair.toSSetPair.obj (TopPair.ofSubset A)).right.Subcomplex)
    (h : singularInterPairSubcomplex A U ≤ T)
    (a : (TopPair.ofSubset A).singularCohomology R k M n) :
    singularInterPairCohomologyEquiv A U R M n
      (simplicialPairCohomologyMap R M (simplicialPairRestrictionMap
          (TopPair.toSSetPair.obj (TopPair.ofSubset A)) h) n
        (simplicialPairCohomologyMap R M
          ((TopPair.toSSetPair.obj (TopPair.ofSubset A)).restrictι T) n a)) =
      TopPair.singularCohomologyMap (TopPair.excisionMap U A) n a := by
  change simplicialPairCohomologyMap R M (singularInterPairRangeMap A U) n
      (simplicialPairCohomologyMap R M _ n (simplicialPairCohomologyMap R M _ n a)) = _
  have hh : singularInterPairRangeMap A U ≫
      simplicialPairRestrictionMap (TopPair.toSSetPair.obj (TopPair.ofSubset A)) h ≫
      (TopPair.toSSetPair.obj (TopPair.ofSubset A)).restrictι T =
        TopPair.toSSetPair.map (TopPair.excisionMap U A) := by
    rw [simplicialPairRestrictionMap_comp]
    exact simplicialPairRangeMap_comp _
  have hm := congrArg (fun f => simplicialPairCohomologyMap R M f n) hh
  rw [simplicialPairCohomologyMap_comp, simplicialPairCohomologyMap_comp] at hm
  exact ConcreteCategory.congr_hom hm a

/-- Compatible relative cohomology classes on a two-set open cover glue to a class on the
original pair. The extension is measured by the original inclusions `(U, U ∩ A) → (X, A)`. -/
theorem relativeCohomology_glue_openCover [Module.Projective k R]
    (V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) (n : ℕ)
    (aU : (TopPair.interPair U A).singularCohomology R k M n)
    (aV : (TopPair.interPair V A).singularCohomology R k M n)
    (hUV : TopPair.singularCohomologyMap (interPairInclusion A Set.inter_subset_left) n aU =
      TopPair.singularCohomologyMap (interPairInclusion A Set.inter_subset_right) n aV) :
    ∃ a : (TopPair.ofSubset A).singularCohomology R k M n,
      TopPair.singularCohomologyMap (TopPair.excisionMap U A) n a = aU ∧
      TopPair.singularCohomologyMap (TopPair.excisionMap V A) n a = aV := by
  let P := TopPair.toSSetPair.obj (TopPair.ofSubset A)
  let sq := singularInterPairSubcomplex_bicart A U V
  let a₂ := (singularInterPairCohomologyEquiv A U R M n).symm aU
  let a₃ := (singularInterPairCohomologyEquiv A V R M n).symm aV
  have h₂₃ : simplicialPairCohomologyMap R M
      (simplicialPairRestrictionMap P sq.le₁₂) n a₂ =
    simplicialPairCohomologyMap R M (simplicialPairRestrictionMap P sq.le₁₃) n a₃ := by
    apply (singularInterPairCohomologyEquiv A (U ∩ V) R M n).injective
    rw [singularInterPairCohomologyEquiv_naturality,
      singularInterPairCohomologyEquiv_naturality]
    simpa only [a₂, a₃, LinearEquiv.apply_symm_apply] using hUV
  obtain ⟨a₄, h₄U, h₄V⟩ := relativeCohomologyRestriction_glue P sq R M n a₂ a₃ h₂₃
  let ρ := simplicialPairCohomologyMap R M
    (P.restrictι ((TopPair.ofSubset A).smallSingularSubcomplex ![U, V])) n
  have : IsIso ρ := isIso_relativeSmallCohomologyMap R M (TopPair.ofSubset A) ![U, V]
    (TauCeti.isOpen_vecCons hU hV) (by
      change (⋃ i : Fin 2, (![U, V] i : Set X)) = Set.univ
      rw [TauCeti.iUnion_vecCons]
      exact hcover) n
  obtain ⟨a, ha⟩ := (asIso ρ).toLinearEquiv.surjective a₄
  change ρ a = a₄ at ha
  refine ⟨a, ?_, ?_⟩
  · rw [← singularInterPairCohomologyEquiv_restrictι A U R M n _ sq.le₂₄ a]
    change singularInterPairCohomologyEquiv A U R M n
      (simplicialPairCohomologyMap R M _ n (ρ a)) = aU
    rw [ha, h₄U]
    exact (singularInterPairCohomologyEquiv A U R M n).apply_symm_apply aU
  · rw [← singularInterPairCohomologyEquiv_restrictι A V R M n _ sq.le₃₄ a]
    change singularInterPairCohomologyEquiv A V R M n
      (simplicialPairCohomologyMap R M _ n (ρ a)) = aV
    rw [ha, h₄V]
    exact (singularInterPairCohomologyEquiv A V R M n).apply_symm_apply aV

end Smoothability
