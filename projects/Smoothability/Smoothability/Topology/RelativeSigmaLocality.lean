/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeHomologySigma
public import Smoothability.Topology.RelativeLocalOrientation

/-! # Local generators of the actual component classes in a disjoint union -/

public section
noncomputable section

open CategoryTheory Topology

namespace Smoothability

variable {ι : Type} (P : ι → TopPair.{0}) (i : ι) (x : (P i).fst)

/-- A core point of a component is a core point of the actual disjoint-union pair. -/
theorem sigmaPair_point_not_mem_range (hx : x ∉ Set.range (P i).map) :
    Sigma.mk (β := fun l => (P l).fst) i x ∉ Set.range (TopPair.sigma P).map := by
  rintro ⟨⟨j, a⟩, h⟩
  change Sigma.mk (β := fun l => (P l).fst) j ((P j).map a) =
    Sigma.mk (β := fun l => (P l).fst) i x at h
  rcases Sigma.mk.inj_iff.mp h with ⟨rfl, h⟩
  exact hx ⟨a, eq_of_heq h⟩

variable (k : Type) [CommRing k] (n : ℕ)

/-- A different component contributes zero to local homology at the chosen component point. -/
theorem relativeLocalPairMap_sigma_other_zero (hx : x ∉ Set.range (P i).map)
    (j : ι) (hji : j ≠ i) :
    TopPair.singularHomologyMap
      (TopPair.sigmaι P j ≫ relativeLocalPairMap (TopPair.sigma P)
        (Sigma.mk (β := fun l => (P l).fst) i x)
        (sigmaPair_point_not_mem_range P i x hx)) (ModuleCat.of k k) n = 0 := by
  let g : (P j).fst ⟶ TopCat.of
      ({Sigma.mk (β := fun l => (P l).fst) i x}ᶜ : Set (Σ l, (P l).fst)) :=
    TopCat.ofHom ⟨fun y => ⟨Sigma.mk (β := fun l => (P l).fst) j y,
      fun h => hji (congrArg Sigma.fst h)⟩,
      by
        apply Continuous.subtype_mk
        exact continuous_sigmaMk⟩
  exact TopPair.singularHomologyMap_eq_zero_of_fac _ (ModuleCat.of k k) g (by ext y; rfl) n

variable [Fintype ι]

/-- Localization of a relative class depends exactly on its original component projection. -/
theorem relativeLocalPairMap_sigma_component (hx : x ∉ Set.range (P i).map)
    (c : relativeModuleHomology k (TopPair.sigma P) n) :
    TopPair.singularHomologyMap
      (relativeLocalPairMap (TopPair.sigma P) (Sigma.mk (β := fun l => (P l).fst) i x)
        (sigmaPair_point_not_mem_range P i x hx)) (ModuleCat.of k k) n c =
      TopPair.singularHomologyMap
        (moduleLocalPairMap (ContinuousMap.sigmaMk (X := fun l => (P l).fst) i)
          IsOpenEmbedding.sigmaMk x) (ModuleCat.of k k) n
        (TopPair.singularHomologyMap (relativeLocalPairMap (P i) x hx) (ModuleCat.of k k) n
          (relativeModuleHomologySigmaProjection k n P c i)) := by
  classical
  let f := relativeLocalPairMap (TopPair.sigma P) (Sigma.mk (β := fun l => (P l).fst) i x)
    (sigmaPair_point_not_mem_range P i x hx)
  let ci := relativeModuleHomologySigmaProjection k n P c
  have hc : ∑ j, TopPair.singularHomologyMap (TopPair.sigmaι P j)
      (ModuleCat.of k k) n (ci j) = c :=
    (relativeModuleHomologySigmaSum_apply k n P ci).symm.trans
      (relativeModuleHomologySigmaSum_projection k n P c)
  have hs : TopPair.singularHomologyMap f (ModuleCat.of k k) n c =
      TopPair.singularHomologyMap f (ModuleCat.of k k) n
        (TopPair.singularHomologyMap (TopPair.sigmaι P i) (ModuleCat.of k k) n (ci i)) := by
    calc
      _ = TopPair.singularHomologyMap f (ModuleCat.of k k) n
          (∑ j, TopPair.singularHomologyMap (TopPair.sigmaι P j) (ModuleCat.of k k) n (ci j)) :=
        congrArg (TopPair.singularHomologyMap f (ModuleCat.of k k) n) hc.symm
      _ = _ := by
        rw [map_sum, Finset.sum_eq_single i]
        · intro j _ hji
          have h := TopPair.singularHomologyMap_comp
            (R := ModuleCat.of k k) (TopPair.sigmaι P j) f n
          rw [relativeLocalPairMap_sigma_other_zero P i x k n hx j hji] at h
          exact (ConcreteCategory.congr_hom h (ci j)).symm
        · simp
  have hn := congrArg (fun q => TopPair.singularHomologyMap q (ModuleCat.of k k) n)
    (relativeLocalPairMap_naturality (TopPair.sigmaι P i) IsOpenEmbedding.sigmaMk x hx
      (sigmaPair_point_not_mem_range P i x hx))
  rw [TopPair.singularHomologyMap_comp (TopPair.sigmaι P i) _ _ n,
    TopPair.singularHomologyMap_comp (relativeLocalPairMap (P i) x hx) _ _ n] at hn
  exact hs.trans (ConcreteCategory.congr_hom hn (ci i))

/-- An actual integer local generator induces an actual local generator in its component. -/
theorem relativeModuleHomologySigmaProjection_integer_local_generator
    [T1Space (Σ j, (P j).fst)] (hx : x ∉ Set.range (P i).map)
    (c : relativeModuleHomology ℤ (TopPair.sigma P) n)
    (hc : Function.Bijective (fun z : ℤ => z •
      TopPair.singularHomologyMap
        (relativeLocalPairMap (TopPair.sigma P) (Sigma.mk (β := fun l => (P l).fst) i x)
          (sigmaPair_point_not_mem_range P i x hx)) (ModuleCat.of ℤ ℤ) n c)) :
    Function.Bijective (fun z : ℤ => z •
      TopPair.singularHomologyMap (relativeLocalPairMap (P i) x hx) (ModuleCat.of ℤ ℤ) n
        (relativeModuleHomologySigmaProjection ℤ n P c i)) := by
  let f := ContinuousMap.sigmaMk (X := fun j => (P j).fst) i
  let := moduleLocalPairMap_isIso ℤ f IsOpenEmbedding.sigmaMk x n
  let E := (asIso (TopPair.singularHomologyMap
    (moduleLocalPairMap f IsOpenEmbedding.sigmaMk x) (ModuleCat.of ℤ ℤ) n)).toLinearEquiv
  have h := relativeLocalPairMap_sigma_component P i x ℤ n hx c
  have he : TopPair.singularHomologyMap (relativeLocalPairMap (P i) x hx) (ModuleCat.of ℤ ℤ) n
      (relativeModuleHomologySigmaProjection ℤ n P c i) =
      E.symm (TopPair.singularHomologyMap
        (relativeLocalPairMap (TopPair.sigma P) (Sigma.mk (β := fun l => (P l).fst) i x)
          (sigmaPair_point_not_mem_range P i x hx)) (ModuleCat.of ℤ ℤ) n c) :=
    E.eq_symm_apply.mpr h.symm
  rw [he]
  have hcomp := E.symm.bijective.comp hc
  change Function.Bijective (fun z : ℤ => E.symm (z • _)) at hcomp
  convert hcomp using 1
  ext z
  exact (map_zsmul E.symm z _).symm

end Smoothability
