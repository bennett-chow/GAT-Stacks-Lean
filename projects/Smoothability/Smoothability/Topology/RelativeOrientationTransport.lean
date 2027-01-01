/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeLocalOrientation
public import Smoothability.Topology.LocalHomologyConstancy

/-! # Transporting actual local generators between the integral relative models -/

public section
noncomputable section

open CategoryTheory Topology DifferentialGeometry.Topology

namespace Smoothability

/-- An open embedding preserves the integral local generator of a pushed relative class. -/
theorem relativeIntegerLocalGenerator_pushforward {P Q : TopPair.{0}} [T1Space Q.fst]
    (f : P ⟶ Q) (hf : IsOpenEmbedding (TopPair.Hom.fst f)) (x : P.fst)
    (hx : x ∉ Set.range P.map) (hy : TopPair.Hom.fst f x ∉ Set.range Q.map)
    (n : ℕ) (c : relativeModuleHomology ℤ P n)
    (hc : Function.Bijective (fun z : ℤ => z •
      TopPair.singularHomologyMap (relativeLocalPairMap P x hx) (ModuleCat.of ℤ ℤ) n c)) :
    Function.Bijective (fun z : ℤ => z •
      TopPair.singularHomologyMap (relativeLocalPairMap Q (TopPair.Hom.fst f x) hy)
        (ModuleCat.of ℤ ℤ) n (TopPair.singularHomologyMap f (ModuleCat.of ℤ ℤ) n c)) := by
  let := moduleLocalPairMap_isIso ℤ (TopPair.Hom.fst f).hom hf x n
  let e := (asIso (TopPair.singularHomologyMap
    (moduleLocalPairMap (TopPair.Hom.fst f).hom hf x) (ModuleCat.of ℤ ℤ) n)).toLinearEquiv
  have h := congrArg (fun g => TopPair.singularHomologyMap g (ModuleCat.of ℤ ℤ) n)
    (relativeLocalPairMap_naturality f hf x hx hy)
  rw [TopPair.singularHomologyMap_comp f _ _ n,
    TopPair.singularHomologyMap_comp (relativeLocalPairMap P x hx) _ _ n] at h
  have he := ConcreteCategory.congr_hom h c
  change TopPair.singularHomologyMap (relativeLocalPairMap Q (TopPair.Hom.fst f x) hy)
    (ModuleCat.of ℤ ℤ) n (TopPair.singularHomologyMap f (ModuleCat.of ℤ ℤ) n c) =
      e (TopPair.singularHomologyMap (relativeLocalPairMap P x hx) (ModuleCat.of ℤ ℤ) n c) at he
  rw [he]
  simpa only [Function.comp_def, map_zsmul] using e.bijective.comp hc

/-- Pointwise transport to a specified target point uses the original local pairs. -/
theorem relativeIntegerLocalGenerator_pushforward_at {P Q : TopPair.{0}} [T1Space Q.fst]
    (f : P ⟶ Q) (hf : IsOpenEmbedding (TopPair.Hom.fst f)) (x : P.fst) (y : Q.fst)
    (he : TopPair.Hom.fst f x = y)
    (hx : x ∉ Set.range P.map) (hy : y ∉ Set.range Q.map)
    (n : ℕ) (c : relativeModuleHomology ℤ P n)
    (hc : Function.Bijective (fun z : ℤ => z •
      TopPair.singularHomologyMap (relativeLocalPairMap P x hx) (ModuleCat.of ℤ ℤ) n c)) :
    Function.Bijective (fun z : ℤ => z •
      TopPair.singularHomologyMap (relativeLocalPairMap Q y hy)
        (ModuleCat.of ℤ ℤ) n (TopPair.singularHomologyMap f (ModuleCat.of ℤ ℤ) n c)) := by
  subst y
  exact relativeIntegerLocalGenerator_pushforward f hf x hx hy n c hc

variable {X : Type} [TopologicalSpace X]

/-- A support point lies outside the range of the complement inclusion. -/
theorem point_not_mem_range_complement (K : Set X) (x : X) (hx : x ∈ K) :
    x ∉ Set.range (TopPair.ofSubset (X := TopCat.of X) Kᶜ).map := by
  rintro ⟨y, hy⟩
  change y.1 = x at hy
  exact y.property (hy.symm ▸ hx)

/-- Original point restriction commutes with the actual relative coefficient comparison. -/
theorem integralRelativeHomologyModuleEquiv_pointRestriction (n : ℕ) (K : Set X)
    (x : X) (hx : x ∈ K) (c : integralRelativeHomology n Kᶜ) :
    integralRelativeHomologyModuleEquiv n ({x}ᶜ : Set X)
      (TopOrientation.pointRestriction n K x hx c) =
      TopPair.singularHomologyMap
        (relativeLocalPairMap (TopPair.ofSubset (X := TopCat.of X) Kᶜ) x
          (point_not_mem_range_complement K x hx)) (ModuleCat.of ℤ ℤ) n
        (integralRelativeHomologyModuleEquiv n Kᶜ c) := by
  let hm : Set.MapsTo (ContinuousMap.id X) Kᶜ ({x}ᶜ : Set X) :=
    Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx)
  have he : TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.id X)) hm =
      relativeLocalPairMap (TopPair.ofSubset (X := TopCat.of X) Kᶜ) x
        (point_not_mem_range_complement K x hx) := by
    apply TopPair.hom_ext_of_fst
    rw [TopPair.ofSubsetMap_fst]
    rfl
  have h := integralRelativeHomologyModuleEquiv_naturality n (ContinuousMap.id X) hm c
  rw [he] at h
  exact h

/-- A local generator in ordinary integer homology is a generator in the original integral model. -/
theorem integralRelative_localGenerator_of_module (n : ℕ) (K : Set X)
    (x : X) (hx : x ∈ K) (c : integralRelativeHomology n Kᶜ)
    (hc : Function.Bijective (fun z : ℤ => z • TopPair.singularHomologyMap
      (relativeLocalPairMap (TopPair.ofSubset (X := TopCat.of X) Kᶜ) x
        (point_not_mem_range_complement K x hx)) (ModuleCat.of ℤ ℤ) n
      (integralRelativeHomologyModuleEquiv n Kᶜ c))) :
    Function.Bijective (fun z : ℤ => z • TopOrientation.pointRestriction n K x hx c) := by
  let e : integralLocalHomology n x ≃ₗ[ℤ]
      relativeModuleHomology ℤ (TopPair.ofSubset (X := TopCat.of X) ({x}ᶜ : Set X)) n :=
    integralRelativeHomologyModuleEquiv n ({x}ᶜ : Set X)
  have he := e.symm_apply_eq.mpr (integralRelativeHomologyModuleEquiv_pointRestriction
    n K x hx c).symm
  rw [← he]
  have hcomp := e.symm.bijective.comp hc
  let v := TopPair.singularHomologyMap
    (relativeLocalPairMap (TopPair.ofSubset (X := TopCat.of X) Kᶜ) x
      (point_not_mem_range_complement K x hx)) (ModuleCat.of ℤ ℤ) n
    (integralRelativeHomologyModuleEquiv n Kᶜ c)
  have hmap (z : ℤ) : e.symm (z • v) = z • e.symm v := map_zsmul e.symm z v
  change Function.Bijective (fun z : ℤ => e.symm (z • v)) at hcomp
  simp only [hmap] at hcomp
  exact hcomp

end Smoothability
