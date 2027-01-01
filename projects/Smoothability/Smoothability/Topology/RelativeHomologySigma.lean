/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeCupEvaluation
public import Smoothability.Topology.ModuleHomologySigma

/-! # Actual relative homology decomposition of a finite disjoint union of pairs -/

public section
noncomputable section

open CategoryTheory Limits

namespace Smoothability

variable (k : Type) [CommRing k] (n : ℕ) {ι : Type} [Fintype ι]
variable (P : ι → TopPair.{0})

/-- The component map is obtained from the actual inclusion cofan of relative homology. -/
@[expose] def relativeModuleHomologySigmaProjection :
    relativeModuleHomology k (TopPair.sigma P) n →ₗ[k]
      (∀ i, relativeModuleHomology k (P i) n) := by
  classical
  exact ((TopPair.isColimitCofanSingularHomology P (ModuleCat.{0} k)
    (ModuleCat.of k k) n).desc
      (Cofan.mk (ModuleCat.of k (∀ i, relativeModuleHomology k (P i) n))
        (fun i => ModuleCat.ofHom
          (LinearMap.single k (fun j => relativeModuleHomology k (P j) n) i)))).hom

open Classical in
/-- A class included from one pair has exactly that component. -/
theorem relativeModuleHomologySigmaProjection_inclusion (i : ι)
    (c : relativeModuleHomology k (P i) n) :
    relativeModuleHomologySigmaProjection k n P
      (TopPair.singularHomologyMap (TopPair.sigmaι P i) (ModuleCat.of k k) n c) =
      Pi.single i c := by
  classical
  have h := (TopPair.isColimitCofanSingularHomology P (ModuleCat.{0} k)
    (ModuleCat.of k k) n).fac
      (Cofan.mk (ModuleCat.of k (∀ i, relativeModuleHomology k (P i) n))
        (fun i => ModuleCat.ofHom
          (LinearMap.single k (fun j => relativeModuleHomology k (P j) n) i))) ⟨i⟩
  change TopPair.singularHomologyMap (TopPair.sigmaι P i) (ModuleCat.of k k) n ≫
    ModuleCat.ofHom (relativeModuleHomologySigmaProjection k n P) =
      ModuleCat.ofHom (LinearMap.single k (fun j => relativeModuleHomology k (P j) n) i) at h
  exact ConcreteCategory.congr_hom h c

/-- Reconstruction uses the original pair inclusions. -/
@[expose] def relativeModuleHomologySigmaSum :
    (∀ i, relativeModuleHomology k (P i) n) →ₗ[k]
      relativeModuleHomology k (TopPair.sigma P) n :=
  ∑ i, (TopPair.singularHomologyMap (TopPair.sigmaι P i) (ModuleCat.of k k) n).hom.comp
    (LinearMap.proj i)

@[simp]
theorem relativeModuleHomologySigmaSum_apply
    (c : ∀ i, relativeModuleHomology k (P i) n) :
    relativeModuleHomologySigmaSum k n P c =
      ∑ i, TopPair.singularHomologyMap (TopPair.sigmaι P i) (ModuleCat.of k k) n (c i) := by
  simp only [relativeModuleHomologySigmaSum, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]

open Classical in
theorem relativeModuleHomologySigmaSum_single (i : ι)
    (c : relativeModuleHomology k (P i) n) :
    relativeModuleHomologySigmaSum k n P (Pi.single i c) =
      TopPair.singularHomologyMap (TopPair.sigmaι P i) (ModuleCat.of k k) n c := by
  classical
  rw [relativeModuleHomologySigmaSum_apply]
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, map_zero]
  · simp

/-- Projection and reconstruction retain the original relative class. -/
theorem relativeModuleHomologySigmaSum_projection
    (c : relativeModuleHomology k (TopPair.sigma P) n) :
    relativeModuleHomologySigmaSum k n P
      (relativeModuleHomologySigmaProjection k n P c) = c := by
  classical
  have he : ModuleCat.ofHom ((relativeModuleHomologySigmaSum k n P).comp
      (relativeModuleHomologySigmaProjection k n P)) =
      𝟙 (relativeModuleHomology k (TopPair.sigma P) n) := by
    apply (TopPair.isColimitCofanSingularHomology P (ModuleCat.{0} k)
      (ModuleCat.of k k) n).hom_ext
    rintro ⟨i⟩
    ext a
    change relativeModuleHomologySigmaSum k n P
      (relativeModuleHomologySigmaProjection k n P
        (TopPair.singularHomologyMap (TopPair.sigmaι P i) (ModuleCat.of k k) n a)) = _
    rw [relativeModuleHomologySigmaProjection_inclusion, relativeModuleHomologySigmaSum_single]
    rfl
  exact ConcreteCategory.congr_hom he c

/-- Reconstruction and projection retain every prescribed component. -/
theorem relativeModuleHomologySigmaProjection_sum
    (c : ∀ i, relativeModuleHomology k (P i) n) :
    relativeModuleHomologySigmaProjection k n P
      (relativeModuleHomologySigmaSum k n P c) = c := by
  classical
  rw [relativeModuleHomologySigmaSum_apply, map_sum]
  simp only [relativeModuleHomologySigmaProjection_inclusion]
  exact Finset.univ_sum_single c

/-- The actual relative-homology decomposition, with the original inclusions as inverse. -/
@[expose] def relativeModuleHomologySigmaEquiv :
    relativeModuleHomology k (TopPair.sigma P) n ≃ₗ[k]
      (∀ i, relativeModuleHomology k (P i) n) :=
  LinearEquiv.ofLinearMap (relativeModuleHomologySigmaProjection k n P)
    (relativeModuleHomologySigmaSum k n P)
    (LinearMap.ext (relativeModuleHomologySigmaProjection_sum k n P))
    (LinearMap.ext (relativeModuleHomologySigmaSum_projection k n P))

end Smoothability
