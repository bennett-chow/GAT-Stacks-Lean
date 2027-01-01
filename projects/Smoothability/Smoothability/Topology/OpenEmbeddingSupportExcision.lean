/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeCohomologyExcision

/-! # Excision around a closed support through an actual open embedding -/

public section
noncomputable section

open CategoryTheory Topology

namespace Smoothability

variable {k : Type} [CommRing k] (R : ModuleCat.{0} k)
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The actual pair map whose support is the image of the discarded-subspace complement. -/
@[expose] def openEmbeddingSupportPairMap (f : C(X, Y))
    (hf : Function.Injective f) (A : Set X) :
    TopPair.ofSubset (X := TopCat.of X) A ⟶
      TopPair.ofSubset (X := TopCat.of Y) (f '' Aᶜ)ᶜ :=
  TopPair.ofSubsetMap (TopCat.ofHom f) (by
    intro x hx
    rintro ⟨y, hy, he⟩
    exact hy ((hf he).symm ▸ hx))

/-- The ambient map is precisely the original continuous map. -/
theorem openEmbeddingSupportPairMap_fst (f : C(X, Y))
    (hf : Function.Injective f) (A : Set X) :
    TopPair.Hom.fst (openEmbeddingSupportPairMap f hf A) = TopCat.ofHom f :=
  TopPair.ofSubsetMap_fst _ _

/-- Excision retains the original embedding and its original support. -/
theorem openEmbeddingSupportPairMap_homology_isIso (f : C(X, Y))
    (hf : IsOpenEmbedding f) (A : Set X) (hK : IsClosed (f '' Aᶜ)) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (openEmbeddingSupportPairMap f hf.injective A) R n) := by
  refine TopPair.isIso_singularHomologyMap_of_open_cover R
    (openEmbeddingSupportPairMap f hf.injective A)
    (by rw [openEmbeddingSupportPairMap_fst]; exact hf.isEmbedding) ?_
    (fun b : Bool => cond b (Set.range f) (f '' Aᶜ)ᶜ) ?_ ?_ ?_ n
  · rintro x ⟨y, hy⟩
    rw [openEmbeddingSupportPairMap_fst] at hy
    change y.val = f x at hy
    refine ⟨⟨x, ?_⟩, rfl⟩
    by_contra hx
    exact y.property (hy.symm ▸ ⟨x, hx, rfl⟩)
  · intro b
    cases b
    · exact hK.isOpen_compl
    · exact hf.isOpen_range
  · change (⋃ b : Bool, cond b (Set.range f) (f '' Aᶜ)ᶜ) = Set.univ
    rw [← Set.union_eq_iUnion]
    apply Set.eq_univ_of_forall
    intro y
    by_cases h : y ∈ f '' Aᶜ
    · exact Or.inl (Set.image_subset_range _ _ h)
    · exact Or.inr h
  · intro b
    cases b
    · exact Or.inl (by rintro y hy; exact ⟨⟨y, hy⟩, rfl⟩)
    · right
      rw [openEmbeddingSupportPairMap_fst]
      exact Set.Subset.refl _

/-- Cohomological excision for the same actual support map. -/
theorem openEmbeddingSupportPairMap_cohomology_isIso [Module.Projective k R]
    (M : ModuleCat.{0} k) (f : C(X, Y)) (hf : IsOpenEmbedding f)
    (A : Set X) (hK : IsClosed (f '' Aᶜ)) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (openEmbeddingSupportPairMap f hf.injective A) n) :=
  isIso_topPairCohomologyMap_of_homology R M _
    (openEmbeddingSupportPairMap_homology_isIso R f hf A hK) n

end Smoothability
