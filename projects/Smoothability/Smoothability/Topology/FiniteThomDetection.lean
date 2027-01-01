/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.FiniteThomGluing
public import Smoothability.Topology.LocalThomDetection
public import Smoothability.Topology.RelativeCohomologyInjectivity
public import Smoothability.Topology.RelativeCohomologyEmpty

/-! # Global Thom detection, vanishing and mod-two uniqueness from finite covers

For a real vector bundle with a finite original linear chart cover, field-valued relative
cohomology vanishes below the fibre rank, and rank-degree classes are detected by the original
fibre restrictions. The finite induction uses Mayer--Vietoris injectivity: the preceding
cohomology of each overlap vanishes since that overlap lies inside the newly added chart.
The empty union and degree zero are included.

Consequently a finite-rank real vector bundle over a compact base has a unique original mod-two
Thom class. This completes the compact-base existence and uniqueness assertion of
Milnor--Stasheff, *Characteristic Classes*, Section 10, Theorem 10.2, pp. 106--109.
The full Thom isomorphism and the diagonal Poincare-duality comparison are separate results.
-/

public section

open Bundle CategoryTheory Limits Topology TauCeti
open scoped Bundle
noncomputable section
namespace Smoothability
variable {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type) [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]

omit [∀ b, Module ℝ (E b)] [FiberBundle F E] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, TopologicalSpace (E b)] in
/-- The restriction over the empty base subset has zero cohomology in every degree. -/
theorem subsingleton_thomPairOn_empty_cohomology (K : Type) [CommRing K] (n : ℕ) :
    Subsingleton ((thomPairOn F E ∅).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) n) := by
  have : IsEmpty (thomPairOn F E (∅ : Set B)).fst := ⟨fun p => p.property⟩
  exact ModuleCat.subsingleton_of_isZero (isZero_relativeCohomology_of_isEmpty
    (ModuleCat.of K K) (ModuleCat.of K K) (thomPairOn F E ∅) n)

omit [∀ b, Module ℝ (E b)] [NormedSpace ℝ F] in
/-- Original fibre restriction commutes with restriction between base subsets in every degree. -/
theorem fiberThomPairMapOn_cohomology_inclusion (K : Type) [CommRing K]
    {U V : Set B} (h : U ⊆ V) (n : ℕ)
    (u : (thomPairOn F E V).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) n) (x : B) (hx : x ∈ U) :
    TopPair.singularCohomologyMap (fiberThomPairMapOn F E U x hx) n
      (TopPair.singularCohomologyMap (thomPairOnInclusion F E h) n u) =
    TopPair.singularCohomologyMap (fiberThomPairMapOn F E V x (h hx)) n u := by
  rw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
    fiberThomPairMapOn_comp_inclusion]

omit [∀ b, Module ℝ (E b)] [NormedSpace ℝ F] in
/-- Original fibre restriction commutes with restriction of a global relative class. -/
theorem fiberThomPairMapOn_cohomology_excision (K : Type) [CommRing K] (U : Set B) (n : ℕ)
    (u : (thomPair F E).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) n) (x : B) (hx : x ∈ U) :
    TopPair.singularCohomologyMap (fiberThomPairMapOn F E U x hx) n
      (TopPair.singularCohomologyMap (TopPair.excisionMap (X := TopCat.of (TotalSpace F E))
        ((π F E) ⁻¹' U) (zeroSectionCompl F E)) n u) =
    TopPair.singularCohomologyMap (fiberThomPairMap F E x) n u := by
  rw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
    fiberThomPairMapOn_comp_excision]

variable [FiniteDimensional ℝ F] (K : Type) [Field K]

/-- Below-rank cohomology vanishes on a finite union of original linear chart domains. -/
theorem subsingleton_thomPairOn_finite_chart_union_cohomology
    {ι : Type} (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    (s : Finset ι) (n : ℕ) (hn : n < Module.finrank ℝ F) :
    Subsingleton ((thomPairOn F E (⋃ i ∈ s, (e i).baseSet)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hempty : (⋃ i ∈ (∅ : Finset ι), (e i).baseSet) = (∅ : Set B) := by simp
    rw [hempty]
    exact subsingleton_thomPairOn_empty_cohomology F E K n
  | @insert i s hi ih =>
    let U := ⋃ j ∈ s, (e j).baseSet
    have hins : (⋃ j ∈ insert i s, (e j).baseSet) = U ∪ (e i).baseSet := by
      simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
      exact Set.union_comm _ _
    rw [hins]
    refine ⟨fun a b => ?_⟩
    apply relativeCohomology_ext_union (ModuleCat.of K K) (ModuleCat.of K K)
      (X := TopCat.of (TotalSpace F E)) (zeroSectionCompl F E)
      ((π F E) ⁻¹' U) ((π F E) ⁻¹' (e i).baseSet)
      ((isOpen_biUnion fun j _ => (e j).open_baseSet).preimage
        (FiberBundle.continuous_proj F E))
      ((e i).open_baseSet.preimage (FiberBundle.continuous_proj F E)) n
    · intro q hq
      exact subsingleton_thomPairOn_cohomology_of_subset_trivialization F E (e i)
        (U ∩ (e i).baseSet) Set.inter_subset_right K q (by omega)
    · exact @Subsingleton.elim _ ih _ _
    · exact @Subsingleton.elim _
        (subsingleton_thomPairOn_cohomology_of_subset_trivialization F E (e i)
          (e i).baseSet Set.Subset.rfl K n hn) _ _

/-- The original fibres detect rank-degree cohomology on any finite union of linear charts. -/
theorem thomPairOnCohomology_ext_finite_chart_union
    {ι : Type} (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ] (s : Finset ι) :
    ∀ (a b : (thomPairOn F E (⋃ i ∈ s, (e i).baseSet)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (Module.finrank ℝ F)),
      (∀ (x : B) (hx : x ∈ ⋃ i ∈ s, (e i).baseSet),
        TopPair.singularCohomologyMap (fiberThomPairMapOn F E _ x hx) (Module.finrank ℝ F) a =
        TopPair.singularCohomologyMap (fiberThomPairMapOn F E _ x hx) (Module.finrank ℝ F) b) →
      a = b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hempty : (⋃ i ∈ (∅ : Finset ι), (e i).baseSet) = (∅ : Set B) := by simp
    rw [hempty]
    intro a b _
    exact @Subsingleton.elim _ (subsingleton_thomPairOn_empty_cohomology F E K _) a b
  | @insert i s hi ih =>
    let U := ⋃ j ∈ s, (e j).baseSet
    have hins : (⋃ j ∈ insert i s, (e j).baseSet) = U ∪ (e i).baseSet := by
      simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
      exact Set.union_comm _ _
    rw [hins]
    intro a b hab
    apply relativeCohomology_ext_union (ModuleCat.of K K) (ModuleCat.of K K)
      (X := TopCat.of (TotalSpace F E)) (zeroSectionCompl F E)
      ((π F E) ⁻¹' U) ((π F E) ⁻¹' (e i).baseSet)
      ((isOpen_biUnion fun j _ => (e j).open_baseSet).preimage
        (FiberBundle.continuous_proj F E))
      ((e i).open_baseSet.preimage (FiberBundle.continuous_proj F E)) (Module.finrank ℝ F)
    · intro q hq
      exact subsingleton_thomPairOn_cohomology_of_subset_trivialization F E (e i)
        (U ∩ (e i).baseSet) Set.inter_subset_right K q (by omega)
    · apply ih
      intro x hx
      exact (fiberThomPairMapOn_cohomology_inclusion F E K
        (Set.subset_union_left : U ⊆ U ∪ (e i).baseSet) (Module.finrank ℝ F) a x hx).trans
        ((hab x (Or.inl hx)).trans (fiberThomPairMapOn_cohomology_inclusion F E K
          (Set.subset_union_left : U ⊆ U ∪ (e i).baseSet) (Module.finrank ℝ F) b x hx).symm)
    · apply thomPairOnCohomology_ext_of_subset_trivialization F E (e i)
        (e i).baseSet Set.Subset.rfl K
      intro x hx
      exact (fiberThomPairMapOn_cohomology_inclusion F E K
        (Set.subset_union_right : (e i).baseSet ⊆ U ∪ (e i).baseSet)
          (Module.finrank ℝ F) a x hx).trans
        ((hab x (Or.inr hx)).trans (fiberThomPairMapOn_cohomology_inclusion F E K
          (Set.subset_union_right : (e i).baseSet ⊆ U ∪ (e i).baseSet)
            (Module.finrank ℝ F) b x hx).symm)

/-- A finite linear chart cover makes original global rank-degree classes detectable on fibres. -/
theorem thomCohomology_ext_of_finite_chart_cover
    {ι : Type} (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    (s : Finset ι) (hs : (⋃ i ∈ s, (e i).baseSet) = Set.univ)
    (a b : (thomPair F E).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (Module.finrank ℝ F))
    (hab : ∀ x : B, TopPair.singularCohomologyMap (fiberThomPairMap F E x)
        (Module.finrank ℝ F) a =
      TopPair.singularCohomologyMap (fiberThomPairMap F E x) (Module.finrank ℝ F) b) : a = b := by
  have hlocal := thomPairOnCohomology_ext_finite_chart_union F E K e s
  rw [hs] at hlocal
  have : IsIso (TopPair.excisionMap (X := TopCat.of (TotalSpace F E))
      ((π F E) ⁻¹' Set.univ) (zeroSectionCompl F E)) := by
    rw [Set.preimage_univ]
    exact isIso_excisionMap_univ (X := TopCat.of (TotalSpace F E)) (zeroSectionCompl F E)
  let C := TopPair.singularCohomologyFunctor (ModuleCat.of K K) K (ModuleCat.of K K)
    (Module.finrank ℝ F)
  let c := (C.mapIso (asIso (TopPair.excisionMap (X := TopCat.of (TotalSpace F E))
    ((π F E) ⁻¹' Set.univ) (zeroSectionCompl F E))).op).toLinearEquiv
  apply c.injective
  apply hlocal
  intro x hx
  exact (fiberThomPairMapOn_cohomology_excision F E K Set.univ
    (Module.finrank ℝ F) a x hx).trans
    ((hab x).trans (fiberThomPairMapOn_cohomology_excision F E K Set.univ
      (Module.finrank ℝ F) b x hx).symm)

/-- Every field-valued original Thom cohomology group below rank vanishes under a finite cover. -/
theorem subsingleton_thomCohomology_of_finite_chart_cover
    {ι : Type} (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    (s : Finset ι) (hs : (⋃ i ∈ s, (e i).baseSet) = Set.univ)
    (n : ℕ) (hn : n < Module.finrank ℝ F) :
    Subsingleton ((thomPair F E).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) n) := by
  have hlocal := subsingleton_thomPairOn_finite_chart_union_cohomology F E K e s n hn
  rw [hs] at hlocal
  have : IsIso (TopPair.excisionMap (X := TopCat.of (TotalSpace F E))
      ((π F E) ⁻¹' Set.univ) (zeroSectionCompl F E)) := by
    rw [Set.preimage_univ]
    exact isIso_excisionMap_univ (X := TopCat.of (TotalSpace F E)) (zeroSectionCompl F E)
  let c := ((TopPair.singularCohomologyFunctor (ModuleCat.of K K) K (ModuleCat.of K K) n).mapIso
    (asIso (TopPair.excisionMap (X := TopCat.of (TotalSpace F E))
      ((π F E) ⁻¹' Set.univ) (zeroSectionCompl F E))).op).toLinearEquiv
  exact ⟨fun a b => c.injective (@Subsingleton.elim _ hlocal (c a) (c b))⟩

/-- Original fibre restrictions detect rank-degree Thom cohomology over a compact base. -/
theorem thomCohomology_ext_of_compactSpace [CompactSpace B] [VectorBundle ℝ F E]
    (a b : (thomPair F E).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (Module.finrank ℝ F))
    (hab : ∀ x : B, TopPair.singularCohomologyMap (fiberThomPairMap F E x)
        (Module.finrank ℝ F) a =
      TopPair.singularCohomologyMap (fiberThomPairMap F E x) (Module.finrank ℝ F) b) : a = b := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun b : B => (trivializationAt F E b).baseSet)
    (fun b => (trivializationAt F E b).open_baseSet) (by
      intro b _
      exact Set.mem_iUnion.mpr ⟨b, mem_baseSet_trivializationAt F E b⟩)
  exact thomCohomology_ext_of_finite_chart_cover F E K (trivializationAt F E) s
    (Set.eq_univ_of_univ_subset hs) a b hab

/-- Original Thom cohomology over a compact base vanishes below the real fibre rank. -/
theorem subsingleton_thomCohomology_of_compactSpace [CompactSpace B] [VectorBundle ℝ F E]
    (n : ℕ) (hn : n < Module.finrank ℝ F) :
    Subsingleton ((thomPair F E).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) n) := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun b : B => (trivializationAt F E b).baseSet)
    (fun b => (trivializationAt F E b).open_baseSet) (by
      intro b _
      exact Set.mem_iUnion.mpr ⟨b, mem_baseSet_trivializationAt F E b⟩)
  exact subsingleton_thomCohomology_of_finite_chart_cover F E K (trivializationAt F E) s
    (Set.eq_univ_of_univ_subset hs) n hn

/-- A finite original linear chart cover yields a unique global mod-two Thom class. -/
theorem existsUnique_isThomClass_modTwo_of_finite_chart_cover
    {ι : Type} (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    (s : Finset ι) (hs : (⋃ i ∈ s, (e i).baseSet) = Set.univ) :
    ∃! u : (thomPair F E).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
        (Module.finrank ℝ F), IsThomClass F E u := by
  obtain ⟨u, hu⟩ := exists_isThomClass_modTwo_of_finite_chart_cover F E e s hs
  refine ⟨u, hu, fun v hv => ?_⟩
  apply thomCohomology_ext_of_finite_chart_cover F E (ZMod 2) e s hs
  intro x
  exact eq_of_span_singleton_eq_top_modTwo ((isThomClass_iff.mp hv).2 x)
    ((isThomClass_iff.mp hu).2 x)

/-- A finite-dimensional real vector bundle over a compact base has a unique mod-two Thom class. -/
theorem existsUnique_isThomClass_modTwo_of_compactSpace [CompactSpace B] [VectorBundle ℝ F E] :
    ∃! u : (thomPair F E).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
        (Module.finrank ℝ F), IsThomClass F E u := by
  obtain ⟨u, hu⟩ := exists_isThomClass_modTwo_of_compactSpace F E
  refine ⟨u, hu, fun v hv => ?_⟩
  apply thomCohomology_ext_of_compactSpace F E (ZMod 2)
  intro x
  exact eq_of_span_singleton_eq_top_modTwo ((isThomClass_iff.mp hv).2 x)
    ((isThomClass_iff.mp hu).2 x)

end Smoothability
