/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeCohomologyExcision

/-! # Excision for actual open embeddings of pairs

An open embedding induces relative singular homology and cohomology isomorphisms when the
source subspace is exactly the preimage of the target subspace, the target subspace is open,
and the embedding contains its complement. The two-set cover by the embedding range and the
target subspace supplies the original singular excision theorem.
-/

public section

open CategoryTheory Set Topology
noncomputable section
universe w
namespace Smoothability
variable {k : Type w} [CommRing k] (R A : ModuleCat.{w} k)
  {X Y : TopCat.{w}} (f : X ⟶ Y) (hf : IsOpenEmbedding f)
  {S : Set X} {T : Set Y} (hST : ∀ x, x ∈ S ↔ f x ∈ T)
  (hT : IsOpen T) (hcover : range f ∪ T = univ)

include hf hT hcover in
/-- An open embedding covering the retained support induces the original homology isomorphism. -/
theorem isIso_singularHomologyMap_openEmbedding_ofSubset (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap f (fun x => (hST x).mp)) R n) := by
  let φ := TopPair.ofSubsetMap f (fun x => (hST x).mp)
  have hfst : TopPair.Hom.fst φ = f :=
    TopCat.ext fun x => TopPair.ofSubsetMap_fst_apply f (fun x => (hST x).mp) x
  refine TopPair.isIso_singularHomologyMap_of_open_cover R φ
    (hfst.symm ▸ hf.isEmbedding) ?_ (fun b : Bool => bif b then range f else T) ?_ ?_ ?_ n
  · intro x hx
    rw [hfst, TopPair.range_ofSubset_map] at hx
    rw [TopPair.range_ofSubset_map]
    exact (hST x).mpr hx
  · intro b
    cases b
    · exact hT
    · exact hf.isOpen_range
  · change (⋃ b : Bool, bif b then range f else T) = (univ : Set Y)
    rw [← Set.union_eq_iUnion]
    exact hcover
  · intro b
    cases b
    · exact Or.inl (by rw [TopPair.range_ofSubset_map]; exact Subset.rfl)
    · exact Or.inr (by rw [hfst]; exact Subset.rfl)

include hf hT hcover in
/-- The actual pullback under an open embedding covering the retained support is a cohomology
isomorphism when the chain coefficient module is projective. -/
theorem isIso_singularCohomologyMap_openEmbedding_ofSubset [Module.Projective k R] (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := A)
      (TopPair.ofSubsetMap f (fun x => (hST x).mp)) n) :=
  isIso_topPairCohomologyMap_of_homology R A _
    (isIso_singularHomologyMap_openEmbedding_ofSubset R f hf hST hT hcover) n

end Smoothability
