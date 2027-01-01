/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SingularProjectionCup
public import Smoothability.Topology.LocalRankFourCup
public import Smoothability.Topology.FiniteThomDetection

/-! # Original rank-four Thom cup over finite covers in base degrees zero through two

The induction uses the original linear charts and the supplied original Thom class.
Degree zero uses actual overlap relative H³ vanishing; positive degrees use adjacent
Mayer--Vietoris terms. Compactness extracts a finite chart cover. No good-cover or
nonempty-base hypothesis is imposed.
-/

public section
noncomputable section

section

open Bundle CategoryTheory Limits HomologicalComplex TauCeti
open scoped Bundle

namespace Smoothability

private theorem subsingleton_singularCohomology_of_isEmpty
    (K : Type) [CommRing K] (X : TopCat.{0}) [IsEmpty X] (q : ℕ) :
    Subsingleton (X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) q) := by
  have : (TopCat.toSSet.obj X).HasDimensionLT 0 :=
    (SSet.notNonempty_iff_hasDimensionLT_zero _).mp fun h => by
      obtain ⟨σ⟩ := h
      exact isEmptyElim (TopCat.toSSetObj₀Equiv σ)
  have hz := SSet.isZero_chainComplex (X := TopCat.toSSet.obj X) (ModuleCat.of K K)
  exact ModuleCat.subsingleton_of_isZero
    ((HomologicalComplex.homologyFunctor (ModuleCat K) (.up ℕ) q).map_isZero
      ((TauCeti.ChainComplex.linearYonedaFunctor K (ModuleCat.of K K)).map_isZero hz.op))

private theorem singularCohomologyMap_cast (K : Type) [CommRing K]
    {P Q : TopPair.{0}} (f : P ⟶ Q) (a b : ℕ) (h : a = b)
    (u : Q.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) a) :
    (h ▸ TopPair.singularCohomologyMap f a u) =
      TopPair.singularCohomologyMap f b (h ▸ u) := by
  subst b
  rfl

variable {B : Type} [TopologicalSpace B]
  (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type) [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]

/-- Every original mod-two Thom class over a finite union of original linear rank-four
charts gives bijective original projection cup in base degrees zero, one, and two. -/
theorem relativeSingularCup_isThomClassOn_rankFour_bijective_finite_chart_union
    (hF : Module.finrank ℝ F = 4)
    {ι : Type} (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    (s : Finset ι) :
    ∀ u : (thomPairOn F E (⋃ i ∈ s, (e i).baseSet)).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
        (Module.finrank ℝ F),
      IsThomClassOn F E (ZMod 2) (⋃ i ∈ s, (e i).baseSet) u →
      ∀ q ≤ 2, Function.Bijective
        (fun a : (TopCat.of ↥(⋃ i ∈ s, (e i).baseSet)).singularCohomology
          (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) q =>
          relativeSingularCup (ZMod 2) (thomPairOn F E (⋃ i ∈ s, (e i).baseSet))
            4 q (4 + q) rfl (hF ▸ u)
            (TopCat.singularCohomologyMap
              (thomPairOnProjection F E (⋃ i ∈ s, (e i).baseSet)) q a)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hempty : (⋃ i ∈ (∅ : Finset ι), (e i).baseSet) = (∅ : Set B) := by simp
    rw [hempty]
    intro u hu q hq
    have := subsingleton_singularCohomology_of_isEmpty (ZMod 2)
      (TopCat.of (∅ : Set B)) q
    have := subsingleton_thomPairOn_empty_cohomology F E (ZMod 2) (4 + q)
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun b => ⟨0, Subsingleton.elim _ _⟩⟩
  | @insert i s hi ih =>
    let U : Set B := ⋃ j ∈ s, (e j).baseSet
    have hins : (⋃ j ∈ insert i s, (e j).baseSet) = U ∪ (e i).baseSet := by
      simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
      exact Set.union_comm _ _
    rw [hins]
    intro u hu
    have := hu.1
    let p : TopCat.of (TotalSpace F E) ⟶ TopCat.of B :=
      TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩
    have hp (W : Set B) : TopCat.ofHom (p.hom.restrictPreimage W) =
        thomPairOnProjection F E W := by
      apply TopCat.ext
      intro x
      rfl
    have hc := relativeSingularCup_projection_bijective_union (ZMod 2)
      (zeroSectionCompl F E) p U (e i).baseSet (hF ▸ u)
      (isOpen_biUnion fun j _ => (e j).open_baseSet) (e i).open_baseSet 2
    have hI : U ∩ (e i).baseSet ⊆ U ∪ (e i).baseSet :=
      Set.inter_subset_left.trans Set.subset_union_left
    apply hc
    · intro q hq
      dsimp only
      erw [hp]
      have hb := relativeSingularCup_isThomClassOn_rankFour_bijective_of_subset_trivialization
        F E (e i) (U ∩ (e i).baseSet) Set.inter_subset_right hF q
        (TopPair.singularCohomologyMap (thomPairOnInclusion F E hI)
          (Module.finrank ℝ F) u)
        (IsThomClassOn.restrict F E (ZMod 2) hI u hu)
      rw [singularCohomologyMap_cast] at hb
      exact hb
    · intro q hq
      dsimp only
      erw [hp]
      have hb := ih
        (TopPair.singularCohomologyMap (thomPairOnInclusion F E Set.subset_union_left)
          (Module.finrank ℝ F) u)
        (IsThomClassOn.restrict F E (ZMod 2) Set.subset_union_left u hu) q hq
      rw [singularCohomologyMap_cast] at hb
      exact hb
    · intro q hq
      dsimp only
      erw [hp]
      have hb := relativeSingularCup_isThomClassOn_rankFour_bijective_of_subset_trivialization
        F E (e i) (e i).baseSet Set.Subset.rfl hF q
        (TopPair.singularCohomologyMap (thomPairOnInclusion F E Set.subset_union_right)
          (Module.finrank ℝ F) u)
        (IsThomClassOn.restrict F E (ZMod 2) Set.subset_union_right u hu)
      rw [singularCohomologyMap_cast] at hb
      exact hb
    · exact subsingleton_thomPairOn_cohomology_of_subset_trivialization F E (e i)
        (U ∩ (e i).baseSet) Set.inter_subset_right (ZMod 2) 3 (by omega)


/-- A finite original linear chart cover gives bijective projection cup with every
original global mod-two Thom class in base degrees zero through two. -/
theorem relativeSingularCup_isThomClass_rankFour_bijective_of_finite_chart_cover
    (hF : Module.finrank ℝ F = 4)
    {ι : Type} (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    (s : Finset ι) (hs : (⋃ i ∈ s, (e i).baseSet) = Set.univ)
    (u : (thomPair F E).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
        (Module.finrank ℝ F)) (hu : IsThomClass F E u) :
    ∀ q ≤ 2, Function.Bijective
      (fun a : (TopCat.of B).singularCohomology
        (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) q =>
        relativeSingularCup (ZMod 2) (thomPair F E) 4 q (4 + q) rfl (hF ▸ u)
          (TopCat.singularCohomologyMap
            (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩) q a)) := by
  have hlocal := relativeSingularCup_isThomClassOn_rankFour_bijective_finite_chart_union
    F E hF e s
  rw [hs] at hlocal
  let f : thomPairOn F E Set.univ ⟶ thomPair F E :=
    TopPair.excisionMap (X := TopCat.of (TotalSpace F E))
      ((π F E) ⁻¹' Set.univ) (zeroSectionCompl F E)
  have : IsIso f := by
    change IsIso (TopPair.excisionMap (X := TopCat.of (TotalSpace F E))
      ((π F E) ⁻¹' Set.univ) (zeroSectionCompl F E))
    rw [Set.preimage_univ]
    exact isIso_excisionMap_univ (X := TopCat.of (TotalSpace F E)) (zeroSectionCompl F E)
  let b : TopCat.of (Set.univ : Set B) ≅ TopCat.of B :=
    TopCat.isoOfHomeo (Homeomorph.Set.univ B)
  let p : (thomPair F E).fst ⟶ TopCat.of B :=
    TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩
  have hπ : TopPair.Hom.fst (asIso f).hom ≫ p =
      thomPairOnProjection F E Set.univ ≫ b.hom := by
    apply TopCat.ext
    intro x
    change (π F E) (TopPair.Hom.fst (TopPair.excisionMap
      ((π F E) ⁻¹' Set.univ) (zeroSectionCompl F E)) x) = (π F E) x.val
    rw [TopPair.excisionMap_fst_apply]
  intro q hq
  have hb := hlocal (TopPair.singularCohomologyMap f (Module.finrank ℝ F) u)
    (isThomClassOn_of_isThomClass F E (ZMod 2) Set.univ u hu) q hq
  rw [singularCohomologyMap_cast] at hb
  exact (relativeSingularCup_projection_bijective_iff_of_isos
    (ZMod 2) (asIso f) b (thomPairOnProjection F E Set.univ) p hπ
    4 q (4 + q) rfl (hF ▸ u)).mp hb

/-- Compactness supplies a finite original linear chart cover, so every original
mod-two rank-four Thom class gives bijective projection cup in base degrees zero
through two on the original global Thom pair and the actual bundle projection. -/
theorem relativeSingularCup_isThomClass_rankFour_bijective_of_compactSpace
    [CompactSpace B] [VectorBundle ℝ F E] (hF : Module.finrank ℝ F = 4)
    (u : (thomPair F E).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
        (Module.finrank ℝ F)) (hu : IsThomClass F E u) :
    ∀ q ≤ 2, Function.Bijective
      (fun a : (TopCat.of B).singularCohomology
        (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) q =>
        relativeSingularCup (ZMod 2) (thomPair F E) 4 q (4 + q) rfl (hF ▸ u)
          (TopCat.singularCohomologyMap
            (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩) q a)) := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun b : B => (trivializationAt F E b).baseSet)
    (fun b => (trivializationAt F E b).open_baseSet) (by
      intro b _
      exact Set.mem_iUnion.mpr ⟨b, mem_baseSet_trivializationAt F E b⟩)
  exact relativeSingularCup_isThomClass_rankFour_bijective_of_finite_chart_cover
    F E hF (trivializationAt F E) s (Set.eq_univ_of_univ_subset hs) u hu

end Smoothability

end
