/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleCupSupport
public import Mathlib.LinearAlgebra.BilinearForm.Basic

/-! # Actual cup evaluation and orthogonality for an open cover -/

public section
noncomputable section

open scoped ContinuousMap

namespace Smoothability

variable (k : Type) [CommRing k]
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A class vanishing on an embedded piece vanishes on its actual range. -/
theorem singularModuleCohomologyMap_range_eq_zero (n : ℕ) (f : C(Y, X))
    (hf : Topology.IsOpenEmbedding f) (a : singularModuleCohomology k n X)
    (ha : singularModuleCohomologyMap k n f a = 0) :
    singularModuleCohomologyMap k n (ContinuousMap.subtypeVal (Set.range f)) a = 0 := by
  let e := hf.isEmbedding.toHomeomorph
  apply singularModuleCohomologyMap_homeomorph_injective k n e
  rw [map_zero]
  have he : (ContinuousMap.subtypeVal (Set.range f)).comp (ContinuousMap.ofClass e) = f := by
    ext x
    rfl
  have h := LinearMap.congr_fun
    (singularModuleCohomologyMap_comp k n (ContinuousMap.ofClass e)
      (ContinuousMap.subtypeVal (Set.range f))) a
  rw [he] at h
  exact h.symm.trans ha

/-- Vanishing holds for the original maps of any two-piece open embedding cover. -/
theorem singularModuleCup_eq_zero_of_embedding_cover
    (f : C(Y, X)) (hf : Topology.IsOpenEmbedding f)
    (g : C(Z, X)) (hg : Topology.IsOpenEmbedding g)
    (hcover : Set.range f ∪ Set.range g = Set.univ)
    (p q n : ℕ) (h : p + q = n)
    (a : singularModuleCohomology k p X) (b : singularModuleCohomology k q X)
    (ha : singularModuleCohomologyMap k p g a = 0)
    (hb : singularModuleCohomologyMap k q f b = 0) :
    singularModuleCup k p q n h a b = 0 :=
  singularModuleCup_eq_zero_of_cover k (Set.range f) (Set.range g)
    hf.isOpen_range hg.isOpen_range hcover p q n h a b
    (singularModuleCohomologyMap_range_eq_zero k p g hg a ha)
    (singularModuleCohomologyMap_range_eq_zero k q f hf b hb)

/-- The degree-two cup product evaluated on the displayed actual four-dimensional cycle class.
No fundamental-class property is assumed by this definition. -/
@[expose] def singularModuleIntersection (u : singularModuleHomology k 4 X) :
    LinearMap.BilinForm k (singularModuleCohomology k 2 X) :=
  (singularModuleCup k 2 2 4 rfl).compr₂
    ((LinearMap.applyₗ u).comp (singularModuleEvaluation k 4))

@[simp]
theorem singularModuleIntersection_apply (u : singularModuleHomology k 4 X)
    (a b : singularModuleCohomology k 2 X) :
    singularModuleIntersection k u a b =
      singularModuleEvaluation k 4 (singularModuleCup k 2 2 4 rfl a b) u := rfl

/-- Orthogonality is a consequence of the actual cup product and is valid for every cycle class. -/
theorem singularModuleIntersection_eq_zero_of_embedding_cover
    (f : C(Y, X)) (hf : Topology.IsOpenEmbedding f)
    (g : C(Z, X)) (hg : Topology.IsOpenEmbedding g)
    (hcover : Set.range f ∪ Set.range g = Set.univ)
    (a b : singularModuleCohomology k 2 X)
    (ha : singularModuleCohomologyMap k 2 g a = 0)
    (hb : singularModuleCohomologyMap k 2 f b = 0)
    (u : singularModuleHomology k 4 X) : singularModuleIntersection k u a b = 0 := by
  rw [singularModuleIntersection_apply,
    singularModuleCup_eq_zero_of_embedding_cover k f hf g hg hcover 2 2 4 rfl a b ha hb,
    map_zero, LinearMap.zero_apply]

end Smoothability
