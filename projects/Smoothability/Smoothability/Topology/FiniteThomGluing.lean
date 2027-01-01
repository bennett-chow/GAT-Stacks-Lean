/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.LocalThomTrivialization
public import Smoothability.Topology.RelativeCohomologyUnion

/-! # Global mod-two Thom existence from finite original chart covers

Local mod-two Thom classes agree on an overlap contained in one original linear bundle chart.
Original relative cohomology gluing therefore constructs a Thom class on every finite union
of chart domains. A finite chart cover yields a class on the original total-space pair; in
particular, every finite-rank real vector bundle over a compact base has such a class.

This is the finite-cover part of Milnor--Stasheff, *Characteristic Classes*, Section 10,
Theorem 10.2, pp. 106--109. No good cover, metric, orientation, connectedness or nonemptiness
assumption is needed. This file proves existence, not global uniqueness or a Thom isomorphism.
-/

public section

open Bundle CategoryTheory Limits Topology TauCeti
open scoped Bundle
noncomputable section
namespace Smoothability

variable {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type) [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]

omit [∀ b, Module ℝ (E b)] in
/-- A class over a union is Thom exactly when both original restrictions are Thom. -/
theorem isThomClassOn_union_iff (K : Type) [CommRing K] (U V : Set B)
    (u : (thomPairOn F E (U ∪ V)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (Module.finrank ℝ F)) :
    IsThomClassOn F E K (U ∪ V) u ↔
      IsThomClassOn F E K U (TopPair.singularCohomologyMap
        (thomPairOnInclusion F E Set.subset_union_left) (Module.finrank ℝ F) u) ∧
      IsThomClassOn F E K V (TopPair.singularCohomologyMap
        (thomPairOnInclusion F E Set.subset_union_right) (Module.finrank ℝ F) u) := by
  constructor
  · intro hu
    exact ⟨IsThomClassOn.restrict F E K Set.subset_union_left u hu,
      IsThomClassOn.restrict F E K Set.subset_union_right u hu⟩
  · rintro ⟨hU, hV⟩
    refine ⟨hU.1, fun b hb => ?_⟩
    rcases hb with hb | hb
    · have h := hU.2 b hb
      rw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
        fiberThomPairMapOn_comp_inclusion] at h
      exact h
    · have h := hV.2 b hb
      rw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
        fiberThomPairMapOn_comp_inclusion] at h
      exact h

omit [∀ b, Module ℝ (E b)] in
/-- Original local Thom classes glue when their restrictions to the overlap agree. -/
theorem exists_isThomClassOn_union_of_compatible (K : Type) [CommRing K]
    (U V : Set B) (hU : IsOpen U) (hV : IsOpen V)
    (u : (thomPairOn F E U).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (Module.finrank ℝ F))
    (v : (thomPairOn F E V).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (Module.finrank ℝ F))
    (hu : IsThomClassOn F E K U u) (hv : IsThomClassOn F E K V v)
    (huv : TopPair.singularCohomologyMap (thomPairOnInclusion F E Set.inter_subset_left)
        (Module.finrank ℝ F) u =
      TopPair.singularCohomologyMap (thomPairOnInclusion F E Set.inter_subset_right)
        (Module.finrank ℝ F) v) :
    ∃ a : (thomPairOn F E (U ∪ V)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (Module.finrank ℝ F),
      IsThomClassOn F E K (U ∪ V) a := by
  obtain ⟨a, haU, haV⟩ := relativeCohomology_glue_union
    (X := TopCat.of (TotalSpace F E)) (zeroSectionCompl F E)
    (ModuleCat.of K K) (ModuleCat.of K K) ((π F E) ⁻¹' U) ((π F E) ⁻¹' V)
    (hU.preimage (FiberBundle.continuous_proj F E))
    (hV.preimage (FiberBundle.continuous_proj F E)) (Module.finrank ℝ F) u v huv
  refine ⟨a, (isThomClassOn_union_iff F E K U V a).mpr ?_⟩
  exact ⟨haU.symm ▸ hu, haV.symm ▸ hv⟩

/-- One more chart can be attached to any open subset already carrying a mod-two Thom class. -/
theorem exists_isThomClassOn_union_chart [FiniteDimensional ℝ F]
    (U V : Set B) (hU : IsOpen U) (hV : IsOpen V)
    (e : Trivialization F (π F E)) [e.IsLinear ℝ] (hVe : V ⊆ e.baseSet)
    (hu : ∃ u : (thomPairOn F E U).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
        (Module.finrank ℝ F), IsThomClassOn F E (ZMod 2) U u) :
    ∃ a : (thomPairOn F E (U ∪ V)).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
        (Module.finrank ℝ F), IsThomClassOn F E (ZMod 2) (U ∪ V) a := by
  obtain ⟨u, hu⟩ := hu
  obtain ⟨v, hv, _⟩ := existsUnique_isThomClassOn_of_subset_trivialization F E e V hVe
  have huv := (existsUnique_isThomClassOn_of_subset_trivialization F E e (U ∩ V)
    (Set.inter_subset_right.trans hVe)).unique
    (IsThomClassOn.restrict F E (ZMod 2) Set.inter_subset_left u hu)
    (IsThomClassOn.restrict F E (ZMod 2) Set.inter_subset_right v hv)
  exact exists_isThomClassOn_union_of_compatible F E (ZMod 2) U V hU hV u v hu hv huv

/-- A finite union of original linear chart domains carries a mod-two Thom class. -/
theorem exists_isThomClassOn_finite_chart_union [FiniteDimensional ℝ F]
    {ι : Type} (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    (s : Finset ι) :
    ∃ a : (thomPairOn F E (⋃ i ∈ s, (e i).baseSet)).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
        (Module.finrank ℝ F), IsThomClassOn F E (ZMod 2) (⋃ i ∈ s, (e i).baseSet) a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hempty : (⋃ i ∈ (∅ : Finset ι), (e i).baseSet) = (∅ : Set B) := by simp
    rw [hempty]
    exact ⟨0, inferInstance, fun _ h => False.elim h⟩
  | @insert i s hi ih =>
    have hins : (⋃ j ∈ insert i s, (e j).baseSet) =
        (⋃ j ∈ s, (e j).baseSet) ∪ (e i).baseSet := by
      simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
      exact Set.union_comm _ _
    rw [hins]
    exact exists_isThomClassOn_union_chart F E (⋃ j ∈ s, (e j).baseSet) (e i).baseSet
      (isOpen_biUnion fun j _ => (e j).open_baseSet) (e i).open_baseSet (e i) Set.Subset.rfl ih

omit [∀ b, Module ℝ (E b)] in
/-- Whole-base restriction preserves and reflects the original global Thom condition. -/
theorem isThomClassOn_univ_iff (K : Type) [CommRing K]
    (u : (thomPair F E).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (Module.finrank ℝ F)) :
    IsThomClassOn F E K Set.univ (TopPair.singularCohomologyMap
      (TopPair.excisionMap (X := TopCat.of (TotalSpace F E))
        ((π F E) ⁻¹' Set.univ) (zeroSectionCompl F E)) (Module.finrank ℝ F) u) ↔
      IsThomClass F E u := by
  constructor
  · intro hu
    refine isThomClass_iff.mpr ⟨hu.1, fun b => ?_⟩
    have h := hu.2 b (Set.mem_univ b)
    rw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
      fiberThomPairMapOn_comp_excision] at h
    exact h
  · exact isThomClassOn_of_isThomClass F E K Set.univ u

/-- A finite linear bundle atlas covering the original base gives a global mod-two Thom class. -/
theorem exists_isThomClass_modTwo_of_finite_chart_cover [FiniteDimensional ℝ F]
    {ι : Type} (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear ℝ]
    (s : Finset ι) (hs : (⋃ i ∈ s, (e i).baseSet) = Set.univ) :
    ∃ a : (thomPair F E).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
        (Module.finrank ℝ F), IsThomClass F E a := by
  have hu := exists_isThomClassOn_finite_chart_union F E e s
  rw [hs] at hu
  obtain ⟨u, hu⟩ := hu
  have : IsIso (TopPair.excisionMap (X := TopCat.of (TotalSpace F E))
      ((π F E) ⁻¹' Set.univ) (zeroSectionCompl F E)) := by
    rw [Set.preimage_univ]
    exact isIso_excisionMap_univ (X := TopCat.of (TotalSpace F E)) (zeroSectionCompl F E)
  let C := TopPair.singularCohomologyFunctor (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
    (ModuleCat.of (ZMod 2) (ZMod 2)) (Module.finrank ℝ F)
  let c := (C.mapIso (asIso (TopPair.excisionMap (X := TopCat.of (TotalSpace F E))
    ((π F E) ⁻¹' Set.univ) (zeroSectionCompl F E))).op).toLinearEquiv
  refine ⟨c.symm u, (isThomClassOn_univ_iff F E (ZMod 2) (c.symm u)).mp ?_⟩
  change IsThomClassOn F E (ZMod 2) Set.univ (c (c.symm u))
  exact (congrArg (IsThomClassOn F E (ZMod 2) Set.univ) (c.apply_symm_apply u)).mpr hu

/-- Every finite-rank real vector bundle over a compact original base has a mod-two Thom class. -/
theorem exists_isThomClass_modTwo_of_compactSpace [FiniteDimensional ℝ F] [CompactSpace B]
    [VectorBundle ℝ F E] :
    ∃ a : (thomPair F E).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
        (Module.finrank ℝ F), IsThomClass F E a := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun b : B => (trivializationAt F E b).baseSet)
    (fun b => (trivializationAt F E b).open_baseSet) (by
      intro b _
      exact Set.mem_iUnion.mpr ⟨b, mem_baseSet_trivializationAt F E b⟩)
  exact exists_isThomClass_modTwo_of_finite_chart_cover F E (trivializationAt F E) s
    (Set.eq_univ_of_univ_subset hs)

end Smoothability
