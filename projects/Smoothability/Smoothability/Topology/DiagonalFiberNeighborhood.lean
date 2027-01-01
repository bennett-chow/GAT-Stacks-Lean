/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.DiagonalThomExcision
public import Smoothability.Topology.OpenEmbeddingExcision

/-! # Original tangent fibres and local diagonal cohomology

The chosen diagonal neighborhood lies over the first projection. Its restriction to each
original tangent fibre is therefore an open embedding into the original manifold, sending zero
to the base point. Excision identifies the fibre Thom pair with the local pair `(M, M ∖ {x})`.
The actual fibre inclusion square commutes with `y ↦ (x,y)`.

Consequently, a diagonal-supported class pulls back to a tangent Thom class exactly when its
restriction to every original local pair generates its local cohomology. This proves the
comparison of generator conditions; it does not construct a global Thom class or select the
preferred sign of an integral local generator.

Reference: Milnor--Stasheff, *Characteristic Classes*, §11, Lemma 11.7 and its proof (pp. 123--124).
-/

public section

open Bundle CategoryTheory TauCeti Set Topology
open scoped Manifold ContDiff
noncomputable section
namespace Smoothability
section Point
variable (M : Type) [TopologicalSpace M]

/-- The original local-pair map y ↦ (x,y) into the product relative to the diagonal complement. -/
@[expose] def diagonalPointPairMap (x : M) :
    TopPair.ofSubset (X := TopCat.of M) ({x}ᶜ : Set M) ⟶
      TopPair.ofSubset (X := TopCat.of (M × M)) (diagonal M)ᶜ :=
  TopPair.ofSubsetMap (TopCat.ofHom ((ContinuousMap.const M x).prodMk (.id M))) fun y hy => by
    change y ≠ x at hy
    change ¬ x = y
    exact Ne.symm hy

/-- The point-pair map has its original pointwise formula. -/
theorem diagonalPointPairMap_fst_apply (x y : M) :
    TopPair.Hom.fst (diagonalPointPairMap M x) y = (x, y) := by
  erw [diagonalPointPairMap, TopPair.ofSubsetMap_fst_apply]
  rfl

end Point

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The second coordinate of the actual neighborhood map on one original tangent fibre. -/
@[expose] def diagonalFiberNeighborhoodMap (x : M) : C(TangentSpace I x, M) :=
  ⟨fun v => (diagonalNeighborhoodHomeomorph I M ⟨x, v⟩).val.2,
    (continuous_subtype_val.comp (diagonalNeighborhoodHomeomorph I M).continuous).snd.comp
      (FiberBundle.continuous_totalSpaceMk E (TangentSpace I) x)⟩

/-- The zero of the original tangent fibre maps to its base point. -/
theorem diagonalFiberNeighborhoodMap_zero (x : M) :
    diagonalFiberNeighborhoodMap I M x 0 = x :=
  congrArg Prod.snd (diagonalNeighborhoodHomeomorph_zeroSection I M x)

/-- The fibre map retains its original fibre topology as the subspace topology. -/
theorem isEmbedding_diagonalFiberNeighborhoodMap (x : M) :
    IsEmbedding (diagonalFiberNeighborhoodMap I M x) := by
  have h : (fun v : TangentSpace I x => (x, diagonalFiberNeighborhoodMap I M x v)) =
      fun v => (diagonalNeighborhoodHomeomorph I M ⟨x, v⟩).val := by
    funext v
    exact Prod.ext (diagonalNeighborhoodHomeomorph_fst I M ⟨x, v⟩).symm rfl
  apply IsEmbedding.of_comp (diagonalFiberNeighborhoodMap I M x).continuous
    (continuous_const.prodMk continuous_id) (g := fun y : M => (x, y))
  change IsEmbedding (fun v : TangentSpace I x => (x, diagonalFiberNeighborhoodMap I M x v))
  rw [h]
  exact (IsEmbedding.subtypeVal.comp (diagonalNeighborhoodHomeomorph I M).isEmbedding).comp
    (FiberBundle.totalSpaceMk_isEmbedding E (TangentSpace I) x)

/-- The fibre image is exactly the slice of the chosen open diagonal neighborhood. -/
theorem range_diagonalFiberNeighborhoodMap (x : M) :
    range (diagonalFiberNeighborhoodMap I M x) =
      {y : M | (x, y) ∈ diagonalNeighborhood I M} := by
  ext y
  constructor
  · rintro ⟨v, rfl⟩
    have hp := (diagonalNeighborhoodHomeomorph I M ⟨x, v⟩).property
    have he : (diagonalNeighborhoodHomeomorph I M ⟨x, v⟩).val =
        (x, diagonalFiberNeighborhoodMap I M x v) :=
      Prod.ext (diagonalNeighborhoodHomeomorph_fst I M ⟨x, v⟩) rfl
    change (x, diagonalFiberNeighborhoodMap I M x v) ∈ diagonalNeighborhood I M
    exact he ▸ hp
  · intro hy
    obtain ⟨⟨b, v⟩, hv⟩ := (diagonalNeighborhoodHomeomorph I M).surjective ⟨(x, y), hy⟩
    have he := congrArg Subtype.val hv
    have hb : b = x := (diagonalNeighborhoodHomeomorph_fst I M ⟨b, v⟩).symm.trans
      (congrArg Prod.fst he)
    subst b
    exact ⟨v, congrArg Prod.snd he⟩

/-- Each actual tangent fibre maps homeomorphically onto an open neighborhood in the manifold. -/
theorem isOpenEmbedding_diagonalFiberNeighborhoodMap (x : M) :
    IsOpenEmbedding (diagonalFiberNeighborhoodMap I M x) :=
  ⟨isEmbedding_diagonalFiberNeighborhoodMap I M x, by
    rw [range_diagonalFiberNeighborhoodMap]
    exact (diagonalNeighborhood I M).isOpen.preimage (continuous_const.prodMk continuous_id)⟩

/-- The fibre map hits the original base point exactly at zero. -/
theorem diagonalFiberNeighborhoodMap_eq_iff (x : M) (v : TangentSpace I x) :
    diagonalFiberNeighborhoodMap I M x v = x ↔ v = 0 := by
  constructor
  · intro h
    exact (isEmbedding_diagonalFiberNeighborhoodMap I M x).injective
      (h.trans (diagonalFiberNeighborhoodMap_zero I M x).symm)
  · intro h
    exact (congrArg (diagonalFiberNeighborhoodMap I M x) h).trans
      (diagonalFiberNeighborhoodMap_zero I M x)

/-- The actual fibre neighborhood induces a map from the fibre Thom pair to the local point pair. -/
@[expose] def diagonalFiberPairMap (x : M) :
    TopPair.ofSubset (X := TopCat.of (TangentSpace I x)) ({0}ᶜ : Set (TangentSpace I x)) ⟶
      TopPair.ofSubset (X := TopCat.of M) ({x}ᶜ : Set M) :=
  TopPair.ofSubsetMap (TopCat.ofHom (diagonalFiberNeighborhoodMap I M x)) fun v hv => by
    change v ≠ 0 at hv
    change diagonalFiberNeighborhoodMap I M x v ≠ x
    exact (not_congr (diagonalFiberNeighborhoodMap_eq_iff I M x v)).mpr hv

/-- The ambient part of the fibre-pair map is the original fibre neighborhood map. -/
theorem diagonalFiberPairMap_fst_apply (x : M) (v : TangentSpace I x) :
    TopPair.Hom.fst (diagonalFiberPairMap I M x) v =
      diagonalFiberNeighborhoodMap I M x v := by
  erw [diagonalFiberPairMap, TopPair.ofSubsetMap_fst_apply]
  rfl

/-- The original fibre inclusion square commutes with the actual point-pair map y ↦ (x,y). -/
theorem fiberThomPairMap_comp_diagonalThomPairMap (x : M) :
    fiberThomPairMap E (TangentSpace I) x ≫ diagonalThomPairMap I M =
      diagonalFiberPairMap I M x ≫ diagonalPointPairMap M x := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro v
  change TopPair.Hom.fst (diagonalThomPairMap I M)
      (TopPair.Hom.fst (fiberThomPairMap E (TangentSpace I) x) v) =
    TopPair.Hom.fst (diagonalPointPairMap M x)
      (TopPair.Hom.fst (diagonalFiberPairMap I M x) v)
  have h₁ := congrArg (TopPair.Hom.fst (diagonalThomPairMap I M))
    (fiberThomPairMap_fst_apply E (TangentSpace I) x v)
  have h₂ := diagonalThomPairMap_fst_apply I M ⟨x, v⟩
  have h₃ : (diagonalNeighborhoodHomeomorph I M ⟨x, v⟩).val =
      (x, diagonalFiberNeighborhoodMap I M x v) :=
    Prod.ext (diagonalNeighborhoodHomeomorph_fst I M ⟨x, v⟩) rfl
  have h₄ := diagonalPointPairMap_fst_apply M x (diagonalFiberNeighborhoodMap I M x v)
  have h₅ := congrArg (TopPair.Hom.fst (diagonalPointPairMap M x))
    (diagonalFiberPairMap_fst_apply I M x v)
  exact h₁.trans (h₂.trans (h₃.trans (h₄.symm.trans h₅.symm)))

variable {k : Type} [CommRing k] (R A : ModuleCat.{0} k)

/-- The actual fibre neighborhood induces an isomorphism on local relative homology
in every degree. -/
theorem isIso_singularHomologyMap_diagonalFiberPairMap (x : M) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (diagonalFiberPairMap I M x) R n) := by
  have hST (v : TangentSpace I x) : v ∈ ({0}ᶜ : Set (TangentSpace I x)) ↔
      diagonalFiberNeighborhoodMap I M x v ∈ ({x}ᶜ : Set M) :=
    (not_congr (diagonalFiberNeighborhoodMap_eq_iff I M x v)).symm
  have hc : range (diagonalFiberNeighborhoodMap I M x) ∪ ({x}ᶜ : Set M) = univ := by
    apply eq_univ_of_forall
    intro y
    by_cases hy : y = x
    · subst y
      exact Or.inl ⟨0, diagonalFiberNeighborhoodMap_zero I M x⟩
    · exact Or.inr hy
  exact isIso_singularHomologyMap_openEmbedding_ofSubset R
    (TopCat.ofHom (diagonalFiberNeighborhoodMap I M x))
    (isOpenEmbedding_diagonalFiberNeighborhoodMap I M x) hST isClosed_singleton.isOpen_compl hc n

/-- The actual fibre neighborhood induces an isomorphism on local relative cohomology in every
degree, for projective chain coefficients. -/
theorem isIso_singularCohomologyMap_diagonalFiberPairMap
    [Module.Projective k R] (x : M) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := A)
      (diagonalFiberPairMap I M x) n) :=
  isIso_topPairCohomologyMap_of_homology R A _
    (isIso_singularHomologyMap_diagonalFiberPairMap I M R x) n

/-- The original tangent Thom-generator condition is equivalent to the generator condition on
every original local pair, after pullback by the actual point-pair maps. -/
theorem isThomClass_diagonalThomPairMap_iff [Module.Projective k R]
    (u : (TopPair.ofSubset (X := TopCat.of (M × M)) (diagonal M)ᶜ).singularCohomology
      R k A (Module.finrank ℝ E)) :
    IsThomClass E (TangentSpace I : M → Type)
        (TopPair.singularCohomologyMap (diagonalThomPairMap I M) _ u) ↔
      ∀ x : M, Submodule.span k
        {TopPair.singularCohomologyMap (diagonalPointPairMap M x) (Module.finrank ℝ E) u} = ⊤ := by
  rw [isThomClass_iff, and_iff_right (show FiniteDimensional ℝ E from inferInstance)]
  apply forall_congr'
  intro x
  rw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
    fiberThomPairMap_comp_diagonalThomPairMap, TopPair.singularCohomologyMap_comp,
    ConcreteCategory.comp_apply]
  have := isIso_singularCohomologyMap_diagonalFiberPairMap I M R A x (Module.finrank ℝ E)
  let e := (asIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := A)
    (diagonalFiberPairMap I M x) (Module.finrank ℝ E))).toLinearEquiv
  let v := TopPair.singularCohomologyMap (R := R) (k := k) (M := A)
    (diagonalPointPairMap M x) (Module.finrank ℝ E) u
  change Submodule.span k {e v} = ⊤ ↔ Submodule.span k {v} = ⊤
  have hspan := Submodule.span_image_linearEquiv e (s := {v})
  simp only [Set.image_singleton] at hspan
  exact (iff_of_eq (congrArg (· = ⊤) hspan)).trans Submodule.map_eq_top_iff

end Smoothability
