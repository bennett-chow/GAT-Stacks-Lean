/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.IntegralRelativeHomologyCoefficients
public import Smoothability.Topology.OpenGluingRelative
public import IndexTheory.Donaldson.IntersectionForm

/-! # Local-generator control for actual relative classes -/

public section
noncomputable section

open CategoryTheory Topology TopologicalSpace AlgebraicTopology
open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability

/-- A pair maps to the complement-of-a-point pair at every point outside its subspace. -/
@[expose] def relativeLocalPairMap (P : TopPair.{0}) (x : P.fst)
    (hx : x ∉ Set.range P.map) : P ⟶ TopPair.ofSubset (X := P.fst) ({x}ᶜ : Set P.fst) :=
  TopPair.ofHom (𝟙 P.fst)
    (TopCat.ofHom ⟨fun a => ⟨P.map a, fun h => hx ⟨a, h⟩⟩,
      P.map.hom.continuous.subtype_mk _⟩)
    (by ext a; rfl)

variable (k : Type) [CommRing k]

/-- The original integral local-generator condition is preserved by the actual coefficient iso. -/
theorem integralSingularHomologyModuleEquiv_local_generator {X : Type} [TopologicalSpace X]
    (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u) (x : X) :
    Function.Bijective (fun z : ℤ => z •
      (TopPair.ofSubset (X := TopCat.of X) ({x}ᶜ : Set X)).singularHomologyπ
        (ModuleCat.of ℤ ℤ) 4 (integralSingularHomologyModuleEquiv 4 X u)) := by
  have h := (integralRelativeHomologyModuleEquiv 4 ({x}ᶜ : Set X)).bijective.comp (hu x)
  simpa only [Function.comp_def, map_zsmul, integralRelativeHomologyModuleEquiv_absolute] using h

/-- Actual point-complement pairs are related by an open embedding. -/
@[expose] def moduleLocalPairMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (hf : IsOpenEmbedding f) (x : X) :
    TopPair.ofSubset (X := TopCat.of X) ({x}ᶜ : Set X) ⟶
      TopPair.ofSubset (X := TopCat.of Y) ({f x}ᶜ : Set Y) :=
  TopPair.ofHom (TopCat.ofHom f)
    (TopCat.ofHom ⟨fun a => ⟨f a, hf.injective.ne a.property⟩,
      (f.continuous.comp continuous_subtype_val).subtype_mk _⟩)
    (by ext a; rfl)

/-- Open-embedding excision for the actual local module homology maps. -/
theorem moduleLocalPairMap_isIso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T1Space Y] (f : C(X, Y)) (hf : IsOpenEmbedding f) (x : X) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (moduleLocalPairMap f hf x) (ModuleCat.of k k) n) := by
  refine TopPair.isIso_singularHomologyMap_of_open_cover (ModuleCat.of k k)
    (moduleLocalPairMap f hf x) hf.isEmbedding ?_
    (fun b : Bool => cond b (Set.range f) ({f x}ᶜ : Set Y)) ?_ ?_ ?_ n
  · rintro y ⟨a, ha⟩
    exact ⟨⟨y, fun hy => a.property (ha.trans (congrArg f hy))⟩, rfl⟩
  · intro b
    cases b
    · exact (show IsOpen ({f x}ᶜ : Set Y) from isClosed_singleton.isOpen_compl)
    · exact hf.isOpen_range
  · change (⋃ b : Bool, cond b (Set.range f) ({f x}ᶜ : Set Y)) = Set.univ
    rw [← Set.union_eq_iUnion]
    apply Set.eq_univ_of_forall
    intro y
    by_cases h : y = f x
    · exact Or.inl ⟨x, h.symm⟩
    · exact Or.inr h
  · intro b
    cases b
    · exact Or.inl (by rintro y hy; exact ⟨⟨y, hy⟩, rfl⟩)
    · exact Or.inr (Set.Subset.refl _)

/-- The two actual ways of localizing a map of pairs agree. -/
theorem relativeLocalPairMap_naturality {P Q : TopPair.{0}} (f : P ⟶ Q)
    (hf : IsOpenEmbedding (TopPair.Hom.fst f)) (x : P.fst)
    (hx : x ∉ Set.range P.map) (hy : TopPair.Hom.fst f x ∉ Set.range Q.map) :
    f ≫ relativeLocalPairMap Q (TopPair.Hom.fst f x) hy =
      relativeLocalPairMap P x hx ≫ moduleLocalPairMap (TopPair.Hom.fst f).hom hf x := by
  ext a
  · apply Subtype.ext
    exact TopPair.Hom.w_apply f a
  · rfl

/-- Localizing an absolute restriction is the original absolute-to-local map. -/
theorem relativeLocalPairMap_absolute (P : TopPair.{0}) (x : P.fst)
    (hx : x ∉ Set.range P.map) (n : ℕ) (u : singularModuleHomology k n P.fst) :
    TopPair.singularHomologyMap (relativeLocalPairMap P x hx) (ModuleCat.of k k) n
      (P.singularHomologyπ (ModuleCat.of k k) n u) =
      (TopPair.ofSubset (X := P.fst) ({x}ᶜ : Set P.fst)).singularHomologyπ
        (ModuleCat.of k k) n u := by
  have h := TopPair.singularHomologyπ_naturality
    (relativeLocalPairMap P x hx) (ModuleCat.of k k) n
  change SSet.homologyMap (TopCat.toSSet.map (𝟙 P.fst)) (ModuleCat.of k k) n ≫
      (TopPair.ofSubset (X := P.fst) ({x}ᶜ : Set P.fst)).singularHomologyπ (ModuleCat.of k k) n =
      P.singularHomologyπ (ModuleCat.of k k) n ≫
        TopPair.singularHomologyMap (relativeLocalPairMap P x hx) (ModuleCat.of k k) n at h
  rw [CategoryTheory.Functor.map_id, SSet.homologyMap_id] at h
  erw [Category.id_comp] at h
  exact (ConcreteCategory.congr_hom h u).symm

/-- The actual local restriction of a relative class agrees with the given global class. -/
theorem relativeLocalClass_map {P Q : TopPair.{0}} (f : P ⟶ Q)
    (hf : IsOpenEmbedding (TopPair.Hom.fst f)) (x : P.fst)
    (hx : x ∉ Set.range P.map) (hy : TopPair.Hom.fst f x ∉ Set.range Q.map)
    (n : ℕ) (c : relativeModuleHomology k P n) (u : singularModuleHomology k n Q.fst)
    (hc : TopPair.singularHomologyMap f (ModuleCat.of k k) n c =
      Q.singularHomologyπ (ModuleCat.of k k) n u) :
    TopPair.singularHomologyMap (moduleLocalPairMap (TopPair.Hom.fst f).hom hf x)
      (ModuleCat.of k k) n
      (TopPair.singularHomologyMap (relativeLocalPairMap P x hx) (ModuleCat.of k k) n c) =
      (TopPair.ofSubset (X := Q.fst) ({TopPair.Hom.fst f x}ᶜ : Set Q.fst)).singularHomologyπ
        (ModuleCat.of k k) n u := by
  have h := congrArg (fun g => TopPair.singularHomologyMap g (ModuleCat.of k k) n)
    (relativeLocalPairMap_naturality f hf x hx hy)
  rw [TopPair.singularHomologyMap_comp f _ _ n,
    TopPair.singularHomologyMap_comp (relativeLocalPairMap P x hx) _ _ n] at h
  have he := ConcreteCategory.congr_hom h c
  change TopPair.singularHomologyMap (relativeLocalPairMap Q (TopPair.Hom.fst f x) hy)
      (ModuleCat.of k k) n (TopPair.singularHomologyMap f (ModuleCat.of k k) n c) = _ at he
  rw [hc, relativeLocalPairMap_absolute] at he
  exact he.symm

/-- An excision restriction of an actual global local generator is a local generator
at every point of the piece outside the discarded subspace. -/
theorem relativeLocalClass_generator {P Q : TopPair.{0}} [T1Space Q.fst] (f : P ⟶ Q)
    (hf : IsOpenEmbedding (TopPair.Hom.fst f)) (x : P.fst)
    (hx : x ∉ Set.range P.map) (hy : TopPair.Hom.fst f x ∉ Set.range Q.map)
    (n : ℕ) (c : relativeModuleHomology k P n) (u : singularModuleHomology k n Q.fst)
    (hc : TopPair.singularHomologyMap f (ModuleCat.of k k) n c =
      Q.singularHomologyπ (ModuleCat.of k k) n u)
    (hu : Function.Bijective (fun z : k => z •
      (TopPair.ofSubset (X := Q.fst) ({TopPair.Hom.fst f x}ᶜ : Set Q.fst)).singularHomologyπ
        (ModuleCat.of k k) n u)) :
    Function.Bijective (fun z : k => z •
      TopPair.singularHomologyMap (relativeLocalPairMap P x hx) (ModuleCat.of k k) n c) := by
  let := moduleLocalPairMap_isIso k (TopPair.Hom.fst f).hom hf x n
  let E := (asIso (TopPair.singularHomologyMap
    (moduleLocalPairMap (TopPair.Hom.fst f).hom hf x) (ModuleCat.of k k) n)).toLinearEquiv
  have he := relativeLocalClass_map k f hf x hx hy n c u hc
  have hg : TopPair.singularHomologyMap (relativeLocalPairMap P x hx) (ModuleCat.of k k) n c =
      E.symm ((TopPair.ofSubset (X := Q.fst)
        ({TopPair.Hom.fst f x}ᶜ : Set Q.fst)).singularHomologyπ (ModuleCat.of k k) n u) :=
    E.eq_symm_apply.mpr he
  rw [hg]
  simpa only [Function.comp_def, map_smul] using E.symm.bijective.comp hu

/-- An excision restriction of an actual global local generator is a local generator
at every point of the piece outside the discarded subspace. -/
theorem relativeLocalClass_integer_generator {P Q : TopPair.{0}} [T1Space Q.fst] (f : P ⟶ Q)
    (hf : IsOpenEmbedding (TopPair.Hom.fst f)) (x : P.fst)
    (hx : x ∉ Set.range P.map) (hy : TopPair.Hom.fst f x ∉ Set.range Q.map)
    (n : ℕ) (c : relativeModuleHomology ℤ P n) (u : singularModuleHomology ℤ n Q.fst)
    (hc : TopPair.singularHomologyMap f (ModuleCat.of ℤ ℤ) n c =
      Q.singularHomologyπ (ModuleCat.of ℤ ℤ) n u)
    (hu : Function.Bijective (fun z : ℤ => z •
      (TopPair.ofSubset (X := Q.fst) ({TopPair.Hom.fst f x}ᶜ : Set Q.fst)).singularHomologyπ
        (ModuleCat.of ℤ ℤ) n u)) :
    Function.Bijective (fun z : ℤ => z •
      TopPair.singularHomologyMap (relativeLocalPairMap P x hx) (ModuleCat.of ℤ ℤ) n c) := by
  let := moduleLocalPairMap_isIso ℤ (TopPair.Hom.fst f).hom hf x n
  let E := (asIso (TopPair.singularHomologyMap
    (moduleLocalPairMap (TopPair.Hom.fst f).hom hf x) (ModuleCat.of ℤ ℤ) n)).toLinearEquiv
  have he := relativeLocalClass_map ℤ f hf x hx hy n c u hc
  have hg : TopPair.singularHomologyMap (relativeLocalPairMap P x hx) (ModuleCat.of ℤ ℤ) n c =
      E.symm ((TopPair.ofSubset (X := Q.fst)
        ({TopPair.Hom.fst f x}ᶜ : Set Q.fst)).singularHomologyπ (ModuleCat.of ℤ ℤ) n u) :=
    E.eq_symm_apply.mpr he
  rw [hg]
  simpa only [Function.comp_def, map_zsmul] using E.symm.bijective.comp hu

end Smoothability
