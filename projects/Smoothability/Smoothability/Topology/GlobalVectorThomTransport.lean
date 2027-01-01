/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModTwoThomClass
public import Smoothability.Topology.RelativeModTwoSquareFour

/-! # Original Thom and square transport under an actual vector homeomorphism

The supplied total-space homeomorphism is tied to the supplied fibre linear equivalences
by its value on every original vector. Fibre continuity is derived from that formula.
Pair and Thom-generator transport require no compactness. Compactness is used only for
the existing selected mod-two Thom classes.
-/

public section
noncomputable section
open Bundle CategoryTheory Topology TauCeti
open scoped Bundle

namespace Smoothability

local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)

/-- An actual pair isomorphism preserves and reflects vanishing of the original relative square. -/
theorem relativeSqTwoFour_eq_zero_iff {P Q : TopPair.{0}} (e : P ≅ Q)
    (u : Q.singularCohomology R₂ (ZMod 2) R₂ 4) :
    relativeSqTwoFour P (TopPair.singularCohomologyMap e.hom 4 u) = 0 ↔
      relativeSqTwoFour Q u = 0 := by
  let C := TopPair.singularCohomologyFunctor R₂ (ZMod 2) R₂ 6
  let c := (C.mapIso e.op).toLinearEquiv
  rw [relativeSqTwoFour_natural]
  constructor
  · intro h
    apply c.injective
    change TopPair.singularCohomologyMap e.hom 6 (relativeSqTwoFour Q u) =
      TopPair.singularCohomologyMap e.hom 6 0
    rw [map_zero]
    exact h
  · intro h
    rw [h, map_zero]

namespace GlobalVectorThomTransport

section Pair

variable {B F F' : Type} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace F']
  {E : B → Type} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  {E' : B → Type} [∀ x, AddCommMonoid (E' x)] [∀ x, Module ℝ (E' x)]
  [∀ x, TopologicalSpace (E' x)] [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E']
  (H : TotalSpace F E ≃ₜ TotalSpace F' E') (l : ∀ x, E x ≃ₗ[ℝ] E' x)
  (hH : ∀ (x : B) (v : E x), H (TotalSpace.mk x v) = TotalSpace.mk x (l x v))

include hH

omit [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace F']
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [∀ x, TopologicalSpace (E' x)] [FiberBundle F' E'] in
/-- The inverse homeomorphism applies the inverse of the same original fibre equivalence. -/
theorem homeomorph_symm_apply (x : B) (v : E' x) :
    H.symm (TotalSpace.mk x v) = TotalSpace.mk x ((l x).symm v) := by
  apply H.injective
  rw [H.apply_symm_apply, hH, LinearEquiv.apply_symm_apply]

/-- The specified original fibre map inherits continuity from the total-space map. -/
theorem continuous_fiber (x : B) : Continuous (l x) := by
  apply (FiberBundle.totalSpaceMk_isInducing F' E' x).continuous_iff.mpr
  have heq : (fun v : E x => TotalSpace.mk x (l x v)) =
      H ∘ (TotalSpace.mk x : E x → TotalSpace F E) :=
    funext fun v => (hH x v).symm
  change Continuous (fun v : E x => TotalSpace.mk x (l x v))
  rw [heq]
  exact H.continuous.comp (FiberBundle.continuous_totalSpaceMk F E x)

/-- Its inverse inherits continuity from the inverse total-space map. -/
theorem continuous_fiber_symm (x : B) : Continuous (l x).symm := by
  apply (FiberBundle.totalSpaceMk_isInducing F E x).continuous_iff.mpr
  have heq : (fun v : E' x => TotalSpace.mk x ((l x).symm v)) =
      H.symm ∘ (TotalSpace.mk x : E' x → TotalSpace F' E') :=
    funext fun v => (homeomorph_symm_apply H l hH x v).symm
  change Continuous (fun v : E' x => TotalSpace.mk x ((l x).symm v))
  rw [heq]
  exact H.symm.continuous.comp (FiberBundle.continuous_totalSpaceMk F' E' x)

/-- The actual fibre map is continuous in both directions for the original fibre topologies. -/
@[expose] def fiberContinuousLinearEquiv (x : B) : E x ≃L[ℝ] E' x :=
  { l x with
    continuous_toFun := continuous_fiber H l hH x
    continuous_invFun := continuous_fiber_symm H l hH x }

omit [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace F']
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [∀ x, TopologicalSpace (E' x)] [FiberBundle F' E'] in
/-- The transported original vector is nonzero precisely when the original vector is nonzero. -/
theorem homeomorph_nonzero (p : TotalSpace F E) : (H p).2 ≠ 0 ↔ p.2 ≠ 0 := by
  rcases p with ⟨x, v⟩
  rw [hH]
  exact (l x).map_ne_zero_iff

/-- The actual total-space homeomorphism identifies the original zero-complement pairs. -/
@[expose] def thomPairIso : thomPair F E ≅ thomPair F' E' :=
  TopPair.ofSubsetIso H fun p => by
    rw [mem_zeroSectionCompl, mem_zeroSectionCompl]
    exact (homeomorph_nonzero H l hH p).symm

omit [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace F']
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [∀ x, TopologicalSpace (E' x)] [FiberBundle F' E'] in
/-- The forward ambient map of the original pair is exactly the supplied homeomorphism. -/
theorem thomPairIso_hom_fst_apply (p : TotalSpace F E) :
    TopPair.Hom.fst (thomPairIso H l hH).hom p = H p := by
  unfold thomPairIso
  erw [TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_fst_apply]
  rfl

omit [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace F']
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [∀ x, TopologicalSpace (E' x)] [FiberBundle F' E'] in
/-- The inverse ambient map of the original pair is exactly the supplied inverse. -/
theorem thomPairIso_inv_fst_apply (p : TotalSpace F' E') :
    TopPair.Hom.fst (thomPairIso H l hH).inv p = H.symm p := by
  unfold thomPairIso
  erw [TopPair.ofSubsetIso_inv, TopPair.ofSubsetMap_fst_apply]
  rfl

/-- The same fibre equivalence identifies the original punctured fibre pairs. -/
@[expose] def fiberPairIso (x : B) :
    TopPair.ofSubset (X := TopCat.of (E x)) ({0}ᶜ : Set (E x)) ≅
      TopPair.ofSubset (X := TopCat.of (E' x)) ({0}ᶜ : Set (E' x)) :=
  TopPair.ofSubsetIso (fiberContinuousLinearEquiv H l hH x).toHomeomorph
    fun _ => (l x).map_ne_zero_iff.symm

/-- The forward fibre-pair map applies the supplied original linear equivalence. -/
theorem fiberPairIso_hom_fst_apply (x : B) (v : E x) :
    TopPair.Hom.fst (fiberPairIso H l hH x).hom v = l x v := by
  unfold fiberPairIso
  erw [TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_fst_apply]
  rfl

/-- The inverse fibre-pair map applies the inverse of that same linear equivalence. -/
theorem fiberPairIso_inv_fst_apply (x : B) (v : E' x) :
    TopPair.Hom.fst (fiberPairIso H l hH x).inv v = (l x).symm v := by
  unfold fiberPairIso
  erw [TopPair.ofSubsetIso_inv, TopPair.ofSubsetMap_fst_apply]
  rfl

/-- Original fibre inclusions commute with the actual forward pair transport. -/
theorem fiberThomPairMap_comp_hom (x : B) :
    fiberThomPairMap F E x ≫ (thomPairIso H l hH).hom =
      (fiberPairIso H l hH x).hom ≫ fiberThomPairMap F' E' x := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro v
  change TopPair.Hom.fst (thomPairIso H l hH).hom
      (TopPair.Hom.fst (fiberThomPairMap F E x) v) =
    TopPair.Hom.fst (fiberThomPairMap F' E' x)
      (TopPair.Hom.fst (fiberPairIso H l hH x).hom v)
  erw [fiberThomPairMap_fst_apply, thomPairIso_hom_fst_apply,
    fiberPairIso_hom_fst_apply, fiberThomPairMap_fst_apply]
  exact hH x v

/-- Original fibre inclusions commute with the actual inverse pair transport. -/
theorem fiberThomPairMap_comp_inv (x : B) :
    fiberThomPairMap F' E' x ≫ (thomPairIso H l hH).inv =
      (fiberPairIso H l hH x).inv ≫ fiberThomPairMap F E x := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro v
  change TopPair.Hom.fst (thomPairIso H l hH).inv
      (TopPair.Hom.fst (fiberThomPairMap F' E' x) v) =
    TopPair.Hom.fst (fiberThomPairMap F E x)
      (TopPair.Hom.fst (fiberPairIso H l hH x).inv v)
  erw [fiberThomPairMap_fst_apply, thomPairIso_inv_fst_apply,
    fiberPairIso_inv_fst_apply, fiberThomPairMap_fst_apply]
  exact homeomorph_symm_apply H l hH x v

/-- Actual pair transport preserves and reflects generation on each original fibre. -/
theorem span_fiber_transport_iff (K : Type) [CommRing K] (n : ℕ)
    (u : (thomPair F' E').singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (x : B) :
    Submodule.span K {(TopPair.singularCohomologyMap (fiberThomPairMap F E x) n
      (TopPair.singularCohomologyMap (thomPairIso H l hH).hom n u))} = ⊤ ↔
      Submodule.span K {(TopPair.singularCohomologyMap (fiberThomPairMap F' E' x) n u)} = ⊤ := by
  rw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
    fiberThomPairMap_comp_hom, TopPair.singularCohomologyMap_comp,
    ConcreteCategory.comp_apply]
  let C := TopPair.singularCohomologyFunctor (ModuleCat.of K K) K (ModuleCat.of K K) n
  let c := (C.mapIso (fiberPairIso H l hH x).op).toLinearEquiv
  let v : C.obj (Opposite.op (TopPair.ofSubset
      (X := TopCat.of (E' x)) ({0}ᶜ : Set (E' x)))) :=
    TopPair.singularCohomologyMap (fiberThomPairMap F' E' x) n u
  change Submodule.span K {c v} = ⊤ ↔ Submodule.span K {v} = ⊤
  have hs := Submodule.span_image_linearEquiv c (s := {v})
  simp only [Set.image_singleton] at hs
  exact (iff_of_eq (congrArg (· = ⊤) hs)).trans Submodule.map_eq_top_iff

end Pair

section Classes

variable {B : Type} [TopologicalSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {E : B → Type} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  {E' : B → Type} [∀ x, AddCommMonoid (E' x)] [∀ x, Module ℝ (E' x)]
  [∀ x, TopologicalSpace (E' x)] [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E']
  (H : TotalSpace F E ≃ₜ TotalSpace F' E') (l : ∀ x, E x ≃ₗ[ℝ] E' x)
  (hH : ∀ (x : B) (v : E x), H (TotalSpace.mk x v) = TotalSpace.mk x (l x v))

omit [NormedSpace ℝ F'] [∀ x, Module ℝ (E' x)] in
private theorem fiber_span_cast (K : Type) [CommRing K] (n m : ℕ) (h : n = m)
    (u : (thomPair F' E').singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n) :
    (∀ x, Submodule.span K {(TopPair.singularCohomologyMap
      (fiberThomPairMap F' E' x) m (h ▸ u))} = ⊤) ↔
      ∀ x, Submodule.span K {(TopPair.singularCohomologyMap
        (fiberThomPairMap F' E' x) n u)} = ⊤ := by
  subst m
  rfl

/-- The actual transport preserves and reflects original Thom classes over any commutative
ring. The model equivalence relates rank and finite dimensionality even over an empty base. -/
theorem isThomClass_transport_iff (a : F ≃ₗ[ℝ] F') (K : Type) [CommRing K]
    (u : (thomPair F' E').singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K)
      (Module.finrank ℝ F')) :
    IsThomClass F E (TopPair.singularCohomologyMap (thomPairIso H l hH).hom
      (Module.finrank ℝ F) (a.finrank_eq.symm ▸ u)) ↔ IsThomClass F' E' u := by
  let u' : (thomPair F' E').singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K)
      (Module.finrank ℝ F) := a.finrank_eq.symm ▸ u
  have ht := fun x : B => span_fiber_transport_iff H l hH K (Module.finrank ℝ F) u' x
  have hc := fiber_span_cast (F' := F') (E' := E') K
    (Module.finrank ℝ F') (Module.finrank ℝ F) a.finrank_eq.symm u
  rw [isThomClass_iff, isThomClass_iff]
  apply and_congr
  · constructor
    · intro hfin
      let := hfin
      exact a.finiteDimensional
    · intro hfin
      let := hfin
      exact a.symm.finiteDimensional
  · exact (forall_congr' ht).trans hc

section Canonical

variable (a : F ≃ₗ[ℝ] F') [FiniteDimensional ℝ F]
  [CompactSpace B] [VectorBundle ℝ F E] [VectorBundle ℝ F' E']

/-- Actual pair transport carries the target's canonical mod-two Thom class to the source's. -/
theorem modTwoThomClass_transport :
    let : FiniteDimensional ℝ F' := a.finiteDimensional
    TopPair.singularCohomologyMap (thomPairIso H l hH).hom (Module.finrank ℝ F)
      (a.finrank_eq.symm ▸ modTwoThomClass F' E') = modTwoThomClass F E := by
  let : FiniteDimensional ℝ F' := a.finiteDimensional
  apply eq_modTwoThomClass
  exact (isThomClass_transport_iff H l hH a (ZMod 2) (modTwoThomClass F' E')).mpr
    (isThomClass_modTwoThomClass F' E')

private theorem cohomologyMap_cast {P Q : TopPair.{0}} (f : P ⟶ Q)
    (n m : ℕ) (h : n = m) (u : Q.singularCohomology R₂ (ZMod 2) R₂ n) :
    (h ▸ TopPair.singularCohomologyMap f n u) =
      TopPair.singularCohomologyMap f m (h ▸ u) := by
  subst m
  rfl

private theorem cohomology_cast_trans (P : TopPair.{0}) (n m k : ℕ)
    (h : n = m) (h' : m = k) (u : P.singularCohomology R₂ (ZMod 2) R₂ n) :
    (h' ▸ (h ▸ u)) = ((h.trans h') ▸ u) := by
  subst m
  subst k
  rfl

omit [FiniteDimensional ℝ F] in
/-- The rank-four transport uses the exact degree casts of the two original canonical classes. -/
theorem modTwoThomClass_four_transport (hF : Module.finrank ℝ F = 4) :
    let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [hF]; decide)
    let : FiniteDimensional ℝ F' := a.finiteDimensional
    TopPair.singularCohomologyMap (thomPairIso H l hH).hom 4
      ((a.finrank_eq.symm.trans hF) ▸ modTwoThomClass F' E') =
        hF ▸ modTwoThomClass F E := by
  let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [hF]; decide)
  let : FiniteDimensional ℝ F' := a.finiteDimensional
  have hc := congrArg
    (fun u : (thomPair F E).singularCohomology R₂ (ZMod 2) R₂ (Module.finrank ℝ F) =>
      hF ▸ u) (modTwoThomClass_transport H l hH a)
  rw [cohomologyMap_cast, cohomology_cast_trans] at hc
  exact hc

omit [FiniteDimensional ℝ F] in
/-- The original relative square of the target's canonical Thom class pulls back to the
original relative square of the source's canonical Thom class. -/
theorem relativeSqTwoFour_modTwoThomClass_transport (hF : Module.finrank ℝ F = 4) :
    let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [hF]; decide)
    let : FiniteDimensional ℝ F' := a.finiteDimensional
    TopPair.singularCohomologyMap (thomPairIso H l hH).hom 6
      (relativeSqTwoFour (thomPair F' E')
        ((a.finrank_eq.symm.trans hF) ▸ modTwoThomClass F' E')) =
      relativeSqTwoFour (thomPair F E) (hF ▸ modTwoThomClass F E) := by
  let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [hF]; decide)
  let : FiniteDimensional ℝ F' := a.finiteDimensional
  dsimp only
  rw [← relativeSqTwoFour_natural, modTwoThomClass_four_transport H l hH a hF]

omit [FiniteDimensional ℝ F] in
include hH in
/-- Both directions of square vanishing follow from the actual relative pair isomorphism. -/
theorem relativeSqTwoFour_modTwoThomClass_eq_zero_iff (hF : Module.finrank ℝ F = 4) :
    let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [hF]; decide)
    let : FiniteDimensional ℝ F' := a.finiteDimensional
    relativeSqTwoFour (thomPair F E) (hF ▸ modTwoThomClass F E) = 0 ↔
      relativeSqTwoFour (thomPair F' E')
        ((a.finrank_eq.symm.trans hF) ▸ modTwoThomClass F' E') = 0 := by
  let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [hF]; decide)
  let : FiniteDimensional ℝ F' := a.finiteDimensional
  have hc := relativeSqTwoFour_eq_zero_iff (thomPairIso H l hH)
    ((a.finrank_eq.symm.trans hF) ▸ modTwoThomClass F' E')
  rw [modTwoThomClass_four_transport H l hH a hF] at hc
  exact hc

end Canonical
end Classes
end GlobalVectorThomTransport
end Smoothability
