/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.LocalHomologySymmetry
public import Smoothability.Topology.RelativeLocalOrientation

/-! # Detecting the sign of an actual relative symmetry from one local action -/

public section
noncomputable section

open CategoryTheory DifferentialGeometry.Topology

namespace Smoothability

/-- A fixed-point homeomorphism induces the actual map of its local pair. -/
@[expose] def localPairHomeomorphMap {X : Type} [TopologicalSpace X]
    (e : X ≃ₜ X) (x : X) (hx : e x = x) :
    TopPair.ofSubset (X := TopCat.of X) ({x}ᶜ : Set X) ⟶
      TopPair.ofSubset (X := TopCat.of X) ({x}ᶜ : Set X) :=
  TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.ofClass e))
    (fun _ hz h => hz (e.injective (h.trans hx.symm)))

/-- The original integral local degree agrees with its ordinary integer-coefficient action. -/
theorem localPairHomeomorphMap_homology_neg {X : Type} [TopologicalSpace X]
    (n : ℕ) (e : X ≃ₜ X) (x : X) (hx : e x = x)
    (hn : ∀ a, localHomologyHomeomorphMap n e x hx a = -a)
    (b : relativeModuleHomology ℤ (TopPair.ofSubset (X := TopCat.of X) ({x}ᶜ : Set X)) n) :
    TopPair.singularHomologyMap (localPairHomeomorphMap e x hx) (ModuleCat.of ℤ ℤ) n b = -b := by
  obtain ⟨a, rfl⟩ := (integralRelativeHomologyModuleEquiv n ({x}ᶜ : Set X)).surjective b
  have h := integralRelativeHomologyModuleEquiv_naturality n (ContinuousMap.ofClass e)
    (show Set.MapsTo e ({x}ᶜ : Set X) ({x}ᶜ : Set X) from
      fun _ hz h => hz (e.injective (h.trans hx.symm))) a
  change integralRelativeHomologyModuleEquiv n ({x}ᶜ : Set X)
    (localHomologyHomeomorphMap n e x hx a) = _ at h
  rw [hn, map_neg] at h
  exact h.symm

/-- Localization intertwines an actual pair symmetry with its fixed-point local action. -/
theorem relativeLocalPairMap_fixed_naturality (P : TopPair.{0}) (f : P ⟶ P)
    (e : P.fst ≃ₜ P.fst) (he : TopPair.Hom.fst f = TopCat.ofHom (ContinuousMap.ofClass e))
    (x : P.fst) (hx : x ∉ Set.range P.map) (hfix : e x = x) :
    f ≫ relativeLocalPairMap P x hx =
      relativeLocalPairMap P x hx ≫ localPairHomeomorphMap e x hfix := by
  ext a
  · apply Subtype.ext
    change P.map (TopPair.Hom.snd f a) =
      (TopPair.Hom.snd (localPairHomeomorphMap e x hfix) ⟨P.map a, _⟩).1
    erw [localPairHomeomorphMap, TopPair.ofSubsetMap_snd_apply, TopPair.Hom.w_apply, he]
  · change TopPair.Hom.fst f a = TopPair.Hom.fst (localPairHomeomorphMap e x hfix) a
    erw [localPairHomeomorphMap, TopPair.ofSubsetMap_fst, he]
    rfl

/-- If one local value detects relative classes, a local degree of minus one negates the whole
actual relative homology group. -/
theorem relativeHomologyMap_neg_of_local_detection (P : TopPair.{0}) (f : P ⟶ P)
    (e : P.fst ≃ₜ P.fst) (he : TopPair.Hom.fst f = TopCat.ofHom (ContinuousMap.ofClass e))
    (x : P.fst) (hx : x ∉ Set.range P.map) (hfix : e x = x) (n : ℕ)
    (hi : Function.Injective
      (TopPair.singularHomologyMap (relativeLocalPairMap P x hx) (ModuleCat.of ℤ ℤ) n))
    (hn : ∀ a, localHomologyHomeomorphMap n e x hfix a = -a)
    (c : relativeModuleHomology ℤ P n) :
    TopPair.singularHomologyMap f (ModuleCat.of ℤ ℤ) n c = -c := by
  have h := congrArg (fun g => TopPair.singularHomologyMap g (ModuleCat.of ℤ ℤ) n)
    (relativeLocalPairMap_fixed_naturality P f e he x hx hfix)
  rw [TopPair.singularHomologyMap_comp f _ _ n,
    TopPair.singularHomologyMap_comp (relativeLocalPairMap P x hx) _ _ n] at h
  have hv := ConcreteCategory.congr_hom h c
  change TopPair.singularHomologyMap (relativeLocalPairMap P x hx) (ModuleCat.of ℤ ℤ) n
    (TopPair.singularHomologyMap f (ModuleCat.of ℤ ℤ) n c) =
    TopPair.singularHomologyMap (localPairHomeomorphMap e x hfix) (ModuleCat.of ℤ ℤ) n
      (TopPair.singularHomologyMap (relativeLocalPairMap P x hx) (ModuleCat.of ℤ ℤ) n c) at hv
  rw [localPairHomeomorphMap_homology_neg n e x hfix hn] at hv
  apply hi
  exact hv.trans (map_neg
    (TopPair.singularHomologyMap (relativeLocalPairMap P x hx) (ModuleCat.of ℤ ℤ) n).hom c).symm

end Smoothability
