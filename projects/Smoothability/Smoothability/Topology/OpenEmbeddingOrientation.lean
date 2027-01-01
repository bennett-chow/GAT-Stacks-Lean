/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.LocalHomologyFamilies
public import Smoothability.Topology.LocalDegree

/-! # Actual local orientation families pulled back along open embeddings -/

public section
noncomputable section

open Set Topology DifferentialGeometry.Topology
open scoped Topology

namespace Smoothability.TopOrientation

universe u
section Pointwise
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]

/-- Pull an actual absolute class back to local homology through the original
local excision isomorphisms of an open embedding. -/
@[expose] def localHomologyPullback (n : ℕ) (f : C(X, Y)) (hf : IsOpenEmbedding f)
    (u : integralSingularHomology n Y) (x : X) : integralLocalHomology n x :=
  (LinearEquiv.ofBijective (integralRelativeHomologyMap n f
    (show MapsTo f ({x}ᶜ : Set X) ({f x}ᶜ : Set Y) from fun _ hx => hf.injective.ne hx))
      (integralLocalHomologyMap_bijective_of_openEmbedding n f hf x)).symm
        (integralAbsoluteToRelative n ({f x}ᶜ : Set Y) u)

/-- The pullback family is tied to the original absolute-to-local and embedding maps. -/
@[simp] theorem localHomologyMap_localHomologyPullback
    (n : ℕ) (f : C(X, Y)) (hf : IsOpenEmbedding f)
    (u : integralSingularHomology n Y) (x : X) :
    integralRelativeHomologyMap n f
      (show MapsTo f ({x}ᶜ : Set X) ({f x}ᶜ : Set Y) from fun _ hx => hf.injective.ne hx)
      (localHomologyPullback n f hf u x) = integralAbsoluteToRelative n ({f x}ᶜ : Set Y) u := by
  exact (LinearEquiv.ofBijective _
    (integralLocalHomologyMap_bijective_of_openEmbedding n f hf x)).apply_symm_apply _

/-- The local pullback is characterized by the original induced local map. -/
theorem localHomologyPullback_eq_iff
    (n : ℕ) (f : C(X, Y)) (hf : IsOpenEmbedding f)
    (u : integralSingularHomology n Y) (x : X) (a : integralLocalHomology n x) :
    localHomologyPullback n f hf u x = a ↔
      integralRelativeHomologyMap n f
        (show MapsTo f ({x}ᶜ : Set X) ({f x}ᶜ : Set Y) from fun _ hx => hf.injective.ne hx) a =
        integralAbsoluteToRelative n ({f x}ᶜ : Set Y) u := by
  constructor
  · intro h
    rw [← h]
    exact localHomologyMap_localHomologyPullback n f hf u x
  · intro h
    apply (integralLocalHomologyMap_bijective_of_openEmbedding n f hf x).injective
    rw [localHomologyMap_localHomologyPullback]
    exact h.symm

/-- Characterize a local pullback at an explicitly identified image point. -/
theorem localHomologyPullback_eq_iff_at
    (n : ℕ) (f : C(X, Y)) (hf : IsOpenEmbedding f)
    (u : integralSingularHomology n Y) (x : X) (y : Y) (hy : f x = y)
    (a : integralLocalHomology n x) :
    localHomologyPullback n f hf u x = a ↔
      integralRelativeHomologyMap n f
        (show MapsTo f ({x}ᶜ : Set X) ({y}ᶜ : Set Y) from
          fun _ hx h => hx (hf.injective (h.trans hy.symm))) a =
        integralAbsoluteToRelative n ({y}ᶜ : Set Y) u := by
  subst y
  exact localHomologyPullback_eq_iff n f hf u x a

/-- An absolute local generator pulls back to an actual local generator. -/
theorem localHomologyPullback_generator
    (n : ℕ) (f : C(X, Y)) (hf : IsOpenEmbedding f)
    (u : integralSingularHomology n Y) (x : X)
    (hu : Function.Bijective (fun k : ℤ => k • integralAbsoluteToRelative n ({f x}ᶜ : Set Y) u)) :
    Function.Bijective (fun k : ℤ => k • localHomologyPullback n f hf u x) := by
  let e := LinearEquiv.ofBijective (integralRelativeHomologyMap n f
    (show MapsTo f ({x}ᶜ : Set X) ({f x}ᶜ : Set Y) from fun _ hx => hf.injective.ne hx))
      (integralLocalHomologyMap_bijective_of_openEmbedding n f hf x)
  change Function.Bijective (fun k : ℤ => k •
    e.symm (integralAbsoluteToRelative n ({f x}ᶜ : Set Y) u))
  simpa only [Function.comp_def, map_zsmul] using e.symm.bijective.comp hu

omit [T1Space Y] in
/-- Pullback of local orientations is compatible with composition of the original
open embeddings. The displayed map is the actual local map of the inner embedding. -/
theorem localHomologyMap_pullback_comp
    {Z : Type u} [TopologicalSpace Z] [T1Space Z]
    (n : ℕ) (g : C(X, Y)) (hg : IsOpenEmbedding g)
    (f : C(Y, Z)) (hf : IsOpenEmbedding f) (u : integralSingularHomology n Z) (x : X) :
    integralRelativeHomologyMap n g
      (show MapsTo g ({x}ᶜ : Set X) ({g x}ᶜ : Set Y) from fun _ hx => hg.injective.ne hx)
      (localHomologyPullback n (f.comp g) (hf.comp hg) u x) =
        localHomologyPullback n f hf u (g x) := by
  apply (integralLocalHomologyMap_bijective_of_openEmbedding n f hf (g x)).injective
  rw [localHomologyMap_localHomologyPullback]
  rw [← LinearMap.comp_apply, ← integralRelativeHomologyMap_comp]
  exact localHomologyMap_localHomologyPullback n (f.comp g) (hf.comp hg) u x

omit [T1Space Y] in
/-- The composition law with an explicitly identified image point, retaining
canonical local-group instances at that point. -/
theorem localHomologyMap_pullback_comp_at
    {Z : Type u} [TopologicalSpace Z] [T1Space Z]
    (n : ℕ) (g : C(X, Y)) (hg : IsOpenEmbedding g)
    (f : C(Y, Z)) (hf : IsOpenEmbedding f) (u : integralSingularHomology n Z)
    (x : X) (y : Y) (hy : g x = y) :
    integralRelativeHomologyMap n g
      (show MapsTo g ({x}ᶜ : Set X) ({y}ᶜ : Set Y) from
        fun _ hx h => hx (hg.injective (h.trans hy.symm)))
      (localHomologyPullback n (f.comp g) (hf.comp hg) u x) =
        localHomologyPullback n f hf u y := by
  subst y
  exact localHomologyMap_pullback_comp n g hg f hf u x

/-- A continuous map with a unique fiber and an actual open section preserves
these pulled-back local classes at the section point. -/
theorem localHomologyPullback_eq_of_open_section [T1Space X]
    {U : Type u} [TopologicalSpace U]
    (n : ℕ) (f : C(X, Y)) (i : C(U, X)) (hi : IsOpenEmbedding i)
    (j : C(U, Y)) (hj : IsOpenEmbedding j) (hij : f.comp i = j) (x : U)
    (hfiber : ∀ z, f z = j x → z = i x) (u : integralSingularHomology n X) :
    localHomologyPullback n i hi u x =
      localHomologyPullback n j hj (integralSingularHomologyMap n f u) x := by
  let hF : MapsTo f ({i x}ᶜ : Set X) ({j x}ᶜ : Set Y) := fun z hz h => hz (hfiber z h)
  let hI : MapsTo i ({x}ᶜ : Set U) ({i x}ᶜ : Set X) := fun _ hz => hi.injective.ne hz
  let hJ : MapsTo j ({x}ᶜ : Set U) ({j x}ᶜ : Set Y) := fun _ hz => hj.injective.ne hz
  have hcomp : (integralRelativeHomologyMap n f hF).comp
      (integralRelativeHomologyMap n i hI) = integralRelativeHomologyMap n j hJ := by
    rw [← integralRelativeHomologyMap_comp]
    subst j
    rfl
  apply (integralLocalHomologyMap_bijective_of_openEmbedding n j hj x).injective
  rw [localHomologyMap_localHomologyPullback]
  rw [← hcomp, LinearMap.comp_apply, localHomologyMap_localHomologyPullback]
  exact (LinearMap.congr_fun (integralAbsoluteToRelative_natural n f hF) u).symm

end Pointwise

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Local excision pulls an absolute class back to a consistent family of actual
relative germs on the source of an open embedding. -/
theorem isLocallyRepresented_localHomologyPullback [LocallyCompactSpace X]
    [T2Space Y] (n : ℕ) (f : C(X, Y)) (hf : IsOpenEmbedding f)
    (u : integralSingularHomology n Y) :
    IsLocallyRepresented n (localHomologyPullback n f hf u) := by
  intro p
  obtain ⟨K, hK, hpK⟩ := exists_compact_mem_nhds p
  let hm : MapsTo f Kᶜ (f '' K)ᶜ := mapsTo_iff_image_subset.mpr (image_compl_subset hf.injective)
  obtain ⟨a, ha⟩ :=
    (integralRelativeHomologyMap_bijective_of_isOpenEmbedding_of_isClosed_image
      n f hf K (hK.image f.continuous).isClosed).surjective
        (integralAbsoluteToRelative n (f '' K)ᶜ u)
  refine ⟨K, hK, mem_interior_iff_mem_nhds.mpr hpK, a, ?_⟩
  intro x hx
  apply (integralLocalHomologyMap_bijective_of_openEmbedding n f hf x).injective
  rw [localHomologyMap_localHomologyPullback]
  have hcomm : integralRelativeHomologyMap n f
      (show MapsTo f ({x}ᶜ : Set X) ({f x}ᶜ : Set Y) from fun _ hy => hf.injective.ne hy)
        (pointRestriction n K x hx a) =
    pointRestriction n (f '' K) (f x) (mem_image_of_mem f hx)
      (integralRelativeHomologyMap n f hm a) := by
    change ((integralRelativeHomologyMap n f _).comp
      (integralRelativeHomologyMap n (ContinuousMap.id X) _)) a =
      ((integralRelativeHomologyMap n (ContinuousMap.id Y) _).comp
        (integralRelativeHomologyMap n f hm)) a
    rw [← integralRelativeHomologyMap_comp, ← integralRelativeHomologyMap_comp]
    rfl
  rw [hcomm, ha, pointRestriction_absolute]

end Smoothability.TopOrientation
