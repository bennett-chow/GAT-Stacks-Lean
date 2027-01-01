/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Topology.RelativeHomologyUnionComparison
public import Smoothability.Topology.RelativeHomologyEmpty
/-! # Original low-degree relative comparison from finite open covers. -/
public section
open CategoryTheory Set
noncomputable section
universe w
namespace Smoothability
variable {k : Type w} [CommRing k] (R : ModuleCat.{w} k)
  {X Y : TopCat.{w}} (g : X ⟶ Y) {A : Set X} {B : Set Y} (hA : MapsTo g A B)
  {Z : TopCat.{w}} (p : Y ⟶ Z)
  {ι : Type*} (U : ι → Set Z) (oU : ∀ i, IsOpen (U i)) (N : ℕ)
  (hlocal : ∀ i (V : Set Z), IsOpen V → V ⊆ U i → ∀ n ≤ N,
    IsIso (TopPair.singularHomologyMap (topPairPreimageMap g hA (p ⁻¹' V)) R n))

include oU hlocal in
/-- The actual preimage map over a finite union of base subsets is an isomorphism
in every requested degree. -/
theorem isIso_relativeHomology_preimageMap_finiteBaseUnion (s : Finset ι) (n : ℕ) (hn : n ≤ N) :
    IsIso (TopPair.singularHomologyMap (topPairPreimageMap g hA (p ⁻¹' (⋃ i ∈ s, U i))) R n) := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    have hu : (⋃ i ∈ (∅ : Finset ι), U i) = ∅ := by simp
    rw [hu, preimage_empty]
    have : IsEmpty (TopPair.interPair (g ⁻¹' (∅ : Set Y)) A).fst := ⟨fun p => p.property⟩
    have : IsEmpty (TopPair.interPair (∅ : Set Y) B).fst := ⟨fun p => p.property⟩
    exact isIso_relativeHomologyMap_of_isEmpty R _ n
  | @insert i s hi ih =>
    have hu : (⋃ j ∈ insert i s, U j) = U i ∪ ⋃ j ∈ s, U j := by simp
    rw [hu, preimage_union]
    have os : IsOpen (⋃ j ∈ s, U j) := isOpen_biUnion (fun j _ => oU j)
    apply isIso_relativeHomology_preimageMap_union R g hA ((oU i).preimage p.hom.continuous)
      (os.preimage p.hom.continuous) n
    · intro q hq
      exact hlocal i (U i) (oU i) Subset.rfl q (hq.trans hn)
    · intro q hq
      exact ih q (hq.trans hn)
    · intro q hq
      rw [← preimage_inter]
      exact hlocal i _ ((oU i).inter os) inter_subset_left q (hq.trans hn)

include oU hlocal in
/-- A finite cover of a base whose open chart subsets satisfy the local comparison
induces the global original relative homology isomorphism, including empty spaces. -/
theorem isIso_relativeHomologyMap_of_finite_baseCover (s : Finset ι)
    (hcover : ⋃ i ∈ s, U i = univ) (n : ℕ) (hn : n ≤ N) :
    IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap g hA) R n) := by
  have hi := isIso_relativeHomology_preimageMap_finiteBaseUnion R g hA p U oU N hlocal s n hn
  rw [hcover, preimage_univ] at hi
  let a := TopPair.singularHomologyMap (TopPair.excisionMap (univ : Set X) A) R n
  let b := TopPair.singularHomologyMap (TopPair.excisionMap (univ : Set Y) B) R n
  have : IsIso (TopPair.excisionMap (univ : Set X) A) := isIso_excisionMap_univ A
  have : IsIso (TopPair.excisionMap (univ : Set Y) B) := isIso_excisionMap_univ B
  have : IsIso a := Functor.map_isIso (SSetPair.homologyFunctor R n)
    (TopPair.toSSetPair.map (TopPair.excisionMap (univ : Set X) A))
  have : IsIso b := Functor.map_isIso (SSetPair.homologyFunctor R n)
    (TopPair.toSSetPair.map (TopPair.excisionMap (univ : Set Y) B))
  have he : TopPair.singularHomologyMap (topPairPreimageMap g hA univ) R n ≫ b =
      a ≫ TopPair.singularHomologyMap (TopPair.ofSubsetMap g hA) R n := by
    rw [← TopPair.singularHomologyMap_comp]
    change TopPair.singularHomologyMap
      (TopPair.interPairMap g (fun _ hx => hx) hA ≫ TopPair.excisionMap univ B) R n = _
    erw [TopPair.interPairMap_comp_excisionMap, TopPair.singularHomologyMap_comp]
    rfl
  have : IsIso (a ≫ TopPair.singularHomologyMap (TopPair.ofSubsetMap g hA) R n) := by
    rw [← he]
    exact (asIso (TopPair.singularHomologyMap (topPairPreimageMap g hA univ) R n) ≪≫
      asIso b).isIso_hom
  exact IsIso.of_isIso_comp_left a _

include oU hlocal in
/-- Compactness of the base supplies the finite cover used by the original comparison. -/
theorem isIso_relativeHomologyMap_of_compact_baseCover [CompactSpace Z]
    (hcover : ⋃ i, U i = univ) (n : ℕ) (hn : n ≤ N) :
    IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap g hA) R n) := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U oU (by
    rw [hcover])
  exact isIso_relativeHomologyMap_of_finite_baseCover R g hA p U oU N hlocal s
    (Set.eq_univ_of_univ_subset hs) n hn
end Smoothability
