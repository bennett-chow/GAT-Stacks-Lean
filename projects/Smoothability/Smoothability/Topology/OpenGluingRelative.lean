/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.OpenGluing
public import Smoothability.Topology.RelativeIntersection
public import TauCeti.AlgebraicTopology.Singular.Excision

/-! # Actual relative classes of the pieces of an open gluing -/

public section
noncomputable section

open CategoryTheory Topology TopologicalSpace AlgebraicTopology

namespace Smoothability.OpenGluing

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {U : Opens X} {V : Opens Y} (e : U ≃ₜ V)

/-- The original left piece relative to its overlap. -/
abbrev leftRelativePair (U : Opens X) : TopPair := TopPair.ofSubset (X := TopCat.of X) (U : Set X)

/-- The original right piece relative to its overlap. -/
abbrev rightRelativePair (V : Opens Y) : TopPair := TopPair.ofSubset (X := TopCat.of Y) (V : Set Y)

/-- The glued space relative to the original right piece. -/
abbrev relativeToRight : TopPair :=
  TopPair.of (TopCat.ofHom (right e)) (isOpenEmbedding_right e).isEmbedding

/-- The glued space relative to the original left piece. -/
abbrev relativeToLeft : TopPair :=
  TopPair.of (TopCat.ofHom (left e)) (isOpenEmbedding_left e).isEmbedding

/-- The actual inclusion of the left piece is a map of the original pairs. -/
@[expose] def leftExcisionMap : leftRelativePair U ⟶ relativeToRight e :=
  TopPair.ofHom (TopCat.ofHom (left e))
    (TopCat.ofHom ((ContinuousMap.subtypeVal (V : Set Y)).comp (ContinuousMap.ofClass e)))
    (by ext x; exact (left_overlap e x).symm)

/-- The actual inclusion of the right piece is a map of the original pairs. -/
@[expose] def rightExcisionMap : rightRelativePair V ⟶ relativeToLeft e :=
  TopPair.ofHom (TopCat.ofHom (right e))
    (TopCat.ofHom ((ContinuousMap.subtypeVal (U : Set X)).comp (ContinuousMap.ofClass e.symm)))
    (by
      ext y
      exact (left_overlap e (e.symm y)).trans
        (congrArg (fun z : V => right e z) (e.apply_symm_apply y)))

variable (k : Type) [CommRing k]

/-- Excision identifies actual relative homology of the left piece with that of the gluing. -/
theorem leftExcisionMap_isIso (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (leftExcisionMap e) (ModuleCat.of k k) n) := by
  refine TopPair.isIso_singularHomologyMap_of_open_cover (ModuleCat.of k k)
    (leftExcisionMap e) (isOpenEmbedding_left e).isEmbedding ?_
    (fun b : Bool => cond b (Set.range (left e)) (Set.range (right e))) ?_ ?_ ?_ n
  · rintro x ⟨y, hy⟩
    obtain ⟨z, hz, _⟩ := (left_eq_right_iff e x y).mp hy.symm
    exact ⟨z, hz⟩
  · intro b
    cases b
    · exact (isOpenEmbedding_right e).isOpen_range
    · exact (isOpenEmbedding_left e).isOpen_range
  · rw [← Set.union_eq_iUnion]
    exact range_left_union_range_right e
  · intro b
    cases b
    · exact Or.inl (Set.Subset.refl _)
    · exact Or.inr (Set.Subset.refl _)

/-- Excision identifies actual relative homology of the right piece with that of the gluing. -/
theorem rightExcisionMap_isIso (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (rightExcisionMap e) (ModuleCat.of k k) n) := by
  refine TopPair.isIso_singularHomologyMap_of_open_cover (ModuleCat.of k k)
    (rightExcisionMap e) (isOpenEmbedding_right e).isEmbedding ?_
    (fun b : Bool => cond b (Set.range (right e)) (Set.range (left e))) ?_ ?_ ?_ n
  · rintro y ⟨x, hx⟩
    obtain ⟨z, _, hz⟩ := (left_eq_right_iff e x y).mp hx
    exact ⟨e z, hz⟩
  · intro b
    cases b
    · exact (isOpenEmbedding_left e).isOpen_range
    · exact (isOpenEmbedding_right e).isOpen_range
  · rw [← Set.union_eq_iUnion, Set.union_comm]
    exact range_left_union_range_right e
  · intro b
    cases b
    · exact Or.inl (Set.Subset.refl _)
    · exact Or.inr (Set.Subset.refl _)

/-- Restrict a global cycle to the left piece by the original quotient and inverse excision. -/
@[expose] def leftRelativeClass (n : ℕ) (u : singularModuleHomology k n (OpenGluing e)) :
    relativeModuleHomology k (leftRelativePair U) n := by
  let := leftExcisionMap_isIso e k n
  exact (asIso (TopPair.singularHomologyMap (leftExcisionMap e) (ModuleCat.of k k) n)).inv
    ((relativeToRight e).singularHomologyπ (ModuleCat.of k k) n u)

/-- Restrict a global cycle to the right piece by the original quotient and inverse excision. -/
@[expose] def rightRelativeClass (n : ℕ) (u : singularModuleHomology k n (OpenGluing e)) :
    relativeModuleHomology k (rightRelativePair V) n := by
  let := rightExcisionMap_isIso e k n
  exact (asIso (TopPair.singularHomologyMap (rightExcisionMap e) (ModuleCat.of k k) n)).inv
    ((relativeToLeft e).singularHomologyπ (ModuleCat.of k k) n u)

theorem leftRelativeClass_map (n : ℕ) (u : singularModuleHomology k n (OpenGluing e)) :
    TopPair.singularHomologyMap (leftExcisionMap e) (ModuleCat.of k k) n
      (leftRelativeClass e k n u) =
    (relativeToRight e).singularHomologyπ (ModuleCat.of k k) n u := by
  let := leftExcisionMap_isIso e k n
  exact (asIso (TopPair.singularHomologyMap (leftExcisionMap e)
    (ModuleCat.of k k) n)).toLinearEquiv.apply_symm_apply _

theorem rightRelativeClass_map (n : ℕ) (u : singularModuleHomology k n (OpenGluing e)) :
    TopPair.singularHomologyMap (rightExcisionMap e) (ModuleCat.of k k) n
      (rightRelativeClass e k n u) =
    (relativeToLeft e).singularHomologyπ (ModuleCat.of k k) n u := by
  let := rightExcisionMap_isIso e k n
  exact (asIso (TopPair.singularHomologyMap (rightExcisionMap e)
    (ModuleCat.of k k) n)).toLinearEquiv.apply_symm_apply _

section Left
variable [Subsingleton (singularModuleCohomology k 1 U)]
  [Subsingleton (singularModuleCohomology k 2 U)]

local instance leftRelativeCohomologyOne :
    Subsingleton (singularModuleCohomology k 1 (leftRelativePair U).snd) :=
  inferInstanceAs (Subsingleton (singularModuleCohomology k 1 U))

local instance leftRelativeCohomologyTwo :
    Subsingleton (singularModuleCohomology k 2 (leftRelativePair U).snd) :=
  inferInstanceAs (Subsingleton (singularModuleCohomology k 2 U))

/-- The actual relative form of the left piece and the excision restriction of a global class. -/
@[expose] def leftRelativeForm (u : singularModuleHomology k 4 (OpenGluing e)) :
    LinearMap.BilinForm k (singularModuleCohomology k 2 X) :=
  relativeIntersectionForm k (leftRelativePair U) (leftRelativeClass e k 4 u)

/-- Localization of a global cup value on the original left piece. -/
theorem leftRelativeForm_localization (u : singularModuleHomology k 4 (OpenGluing e))
    (a b : singularModuleCohomology k 2 (OpenGluing e))
    (ha : singularModuleCohomologyMap k 2 (right e) a = 0) :
    leftRelativeForm e k u (singularModuleCohomologyMap k 2 (left e) a)
      (singularModuleCohomologyMap k 2 (left e) b) = singularModuleIntersection k u a b :=
  relativeIntersectionForm_localization k (leftRelativePair U) (leftExcisionMap e)
    (leftRelativeClass e k 4 u) u (leftRelativeClass_map e k 4 u) a b ha
end Left

section Right
variable [Subsingleton (singularModuleCohomology k 1 V)]
  [Subsingleton (singularModuleCohomology k 2 V)]

local instance rightRelativeCohomologyOne :
    Subsingleton (singularModuleCohomology k 1 (rightRelativePair V).snd) :=
  inferInstanceAs (Subsingleton (singularModuleCohomology k 1 V))

local instance rightRelativeCohomologyTwo :
    Subsingleton (singularModuleCohomology k 2 (rightRelativePair V).snd) :=
  inferInstanceAs (Subsingleton (singularModuleCohomology k 2 V))

/-- The actual relative form of the right piece and the excision restriction of a global class. -/
@[expose] def rightRelativeForm (u : singularModuleHomology k 4 (OpenGluing e)) :
    LinearMap.BilinForm k (singularModuleCohomology k 2 Y) :=
  relativeIntersectionForm k (rightRelativePair V) (rightRelativeClass e k 4 u)

/-- Localization of a global cup value on the original right piece. -/
theorem rightRelativeForm_localization (u : singularModuleHomology k 4 (OpenGluing e))
    (a b : singularModuleCohomology k 2 (OpenGluing e))
    (ha : singularModuleCohomologyMap k 2 (left e) a = 0) :
    rightRelativeForm e k u (singularModuleCohomologyMap k 2 (right e) a)
      (singularModuleCohomologyMap k 2 (right e) b) = singularModuleIntersection k u a b :=
  relativeIntersectionForm_localization k (rightRelativePair V) (rightExcisionMap e)
    (rightRelativeClass e k 4 u) u (rightRelativeClass_map e k 4 u) a b ha
end Right

end Smoothability.OpenGluing
