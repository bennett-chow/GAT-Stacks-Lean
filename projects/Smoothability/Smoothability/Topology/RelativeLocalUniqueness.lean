/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeLocalOrientation
public import Smoothability.Topology.TopFundamentalClass

/-! # Uniqueness of relative top classes from an actual local restriction -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicTopology
open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability

/-- The ordinary integer local restriction is bijective on a closed oriented connected TOP
four-manifold, using the original local-generator definition of fundamental class. -/
theorem singularModuleHomology_local_bijective
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace Model4 X] [PreconnectedSpace X]
    (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u) (x : X) :
    Function.Bijective
      ((TopPair.ofSubset (X := TopCat.of X) ({x}ᶜ : Set X)).singularHomologyπ
        (ModuleCat.of ℤ ℤ) 4) := by
  have h := (integralRelativeHomologyModuleEquiv 4 ({x}ᶜ : Set X)).bijective.comp
    ((integralAbsoluteToRelative_bijective_of_local_generators
      (E := Model4) 4 (by simp [Model4]) u hu x).comp
        (integralSingularHomologyModuleEquiv 4 X).symm.bijective)
  have he : (fun a : singularModuleHomology ℤ 4 X =>
      integralRelativeHomologyModuleEquiv 4 ({x}ᶜ : Set X)
        (integralAbsoluteToRelative 4 ({x}ᶜ : Set X)
          ((integralSingularHomologyModuleEquiv 4 X).symm a))) =
      (TopPair.ofSubset (X := TopCat.of X) ({x}ᶜ : Set X)).singularHomologyπ
        (ModuleCat.of ℤ ℤ) 4 := by
    funext a
    rw [integralRelativeHomologyModuleEquiv_absolute, LinearEquiv.apply_symm_apply]
  exact he ▸ h

variable (k : Type) [CommRing k]

/-- Subspace homology vanishing makes the actual absolute-to-relative map surjective. -/
theorem singularHomologyπ_surjective_of_subsingleton (P : TopPair.{0}) (n m : ℕ)
    (h : m + 1 = n) [Subsingleton (singularModuleHomology k m P.snd)] :
    Function.Surjective (P.singularHomologyπ (ModuleCat.of k k) n) := by
  have he : Epi (P.singularHomologyπ (ModuleCat.of k k) n) :=
    (P.singularHomology_exact_relative (ModuleCat.of k k) n m h).epi_f
      ((ModuleCat.isZero_of_subsingleton (singularModuleHomology k m P.snd)).eq_of_tgt _ _)
  exact (ModuleCat.epi_iff_surjective _).mp he

/-- A local value determines the entire relative class when it comes by excision from global
top homology and global classes are detected at that same point. -/
theorem relativeLocalPairMap_homology_injective {P Q : TopPair.{0}} (f : P ⟶ Q)
    (hf : Topology.IsOpenEmbedding (TopPair.Hom.fst f)) (x : P.fst)
    (hx : x ∉ Set.range P.map) (hy : TopPair.Hom.fst f x ∉ Set.range Q.map) (n : ℕ)
    [IsIso (TopPair.singularHomologyMap f (ModuleCat.of k k) n)]
    (hs : Function.Surjective (Q.singularHomologyπ (ModuleCat.of k k) n))
    (hi : Function.Injective
      ((TopPair.ofSubset (X := Q.fst) ({TopPair.Hom.fst f x}ᶜ : Set Q.fst)).singularHomologyπ
        (ModuleCat.of k k) n)) :
    Function.Injective
      (TopPair.singularHomologyMap (relativeLocalPairMap P x hx) (ModuleCat.of k k) n) := by
  intro a b hab
  obtain ⟨u, hu⟩ := hs (TopPair.singularHomologyMap f (ModuleCat.of k k) n a)
  obtain ⟨v, hv⟩ := hs (TopPair.singularHomologyMap f (ModuleCat.of k k) n b)
  have he : u = v := hi <| (relativeLocalClass_map k f hf x hx hy n a u hu.symm).symm.trans
    ((congrArg (TopPair.singularHomologyMap
      (moduleLocalPairMap (TopPair.Hom.fst f).hom hf x) (ModuleCat.of k k) n) hab).trans
      (relativeLocalClass_map k f hf x hx hy n b v hv.symm))
  apply (asIso (TopPair.singularHomologyMap f (ModuleCat.of k k) n)).toLinearEquiv.injective
  exact hu.symm.trans ((congrArg (Q.singularHomologyπ (ModuleCat.of k k) n) he).trans hv)

end Smoothability
