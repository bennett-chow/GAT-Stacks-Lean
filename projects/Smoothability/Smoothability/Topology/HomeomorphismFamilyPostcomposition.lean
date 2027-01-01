/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.HomeomorphismFamilyCompactOpen

/-! # Postcomposition by original ambient homeomorphism families

The original compact-open family retains its exact maps, images, origin,
and open-embedding properties. Bijections fixing a support complement preserve
every containing set, independently of topology or a separate invariance grant.
-/

public section
noncomputable section

open Set Topology

namespace Smoothability

section SetPreservation

variable {E : Type*}

/-- An actual bijection fixing the complement of `K` preserves
every set containing `K`. No separate invariance premise is required. -/
theorem image_eq_of_bijective_of_fixed_complement (e : E → E)
    (he : Function.Bijective e) (K S : Set E)
    (hfix : Set.EqOn e id Kᶜ) (hKS : K ⊆ S) : e '' S = S := by
  have heq : Set.EqOn e id Sᶜ := by
    intro y hy
    exact hfix (fun hyK => hy (hKS hyK))
  have hcompl := heq.image_eq_self
  rw [Set.image_compl_eq he] at hcompl
  exact compl_injective hcompl

end SetPreservation

namespace TopologicalHomeomorphismFamily

section Postcomposition

variable {Q E : Type*} [TopologicalSpace Q] [TopologicalSpace E]
  [Zero E] [LocallyCompactSpace E]

/-- Postcomposition of original continuous maps by an actual ambient family,
with the original compact-open topologies on both mapping spaces. -/
@[expose] def postcompose (Φ : TopologicalHomeomorphismFamily Q E)
    (h : C(Q, C(E, E))) : C(Q, C(E, E)) :=
  ⟨fun q => ⟨fun x => Φ.fiberHomeomorph q (h q x),
      (Φ.fiberHomeomorph q).continuous.comp (h q).continuous⟩,
    ContinuousMap.continuous_of_continuous_uncurry _
      (Φ.continuous_evaluation.comp
        (continuous_fst.prodMk
          (ContinuousMap.continuous_uncurry_of_continuous h)))⟩

/-- The postcomposition retains the original pointwise maps. -/
theorem postcompose_apply (Φ : TopologicalHomeomorphismFamily Q E)
    (h : C(Q, C(E, E))) (q : Q) (x : E) :
    postcompose Φ h q x = Φ.fiberHomeomorph q (h q x) := rfl

/-- Postcomposition by the actual ambient homeomorphism preserves open
embedding of each original fibre map. -/
theorem postcompose_isOpenEmbedding (Φ : TopologicalHomeomorphismFamily Q E)
    (h : C(Q, C(E, E))) (hh : ∀ q, IsOpenEmbedding (h q)) (q : Q) :
    IsOpenEmbedding (postcompose Φ h q) :=
  (Φ.fiberHomeomorph q).isOpenEmbedding.comp (hh q)

/-- The original zero remains fixed. -/
theorem postcompose_zero (Φ : TopologicalHomeomorphismFamily Q E)
    (h : C(Q, C(E, E))) (hhzero : ∀ q, h q 0 = 0) (q : Q) :
    postcompose Φ h q 0 = 0 := by
  change (Φ.homeomorph (q, h q 0)).2 = 0
  rw [hhzero q]
  exact congrArg Prod.snd (Φ.zeroSection q)

/-- Every original source-set image is the actual ambient image of its
original embedding image. -/
theorem postcompose_image (Φ : TopologicalHomeomorphismFamily Q E)
    (h : C(Q, C(E, E))) (q : Q) (S : Set E) :
    postcompose Φ h q '' S = Φ.fiberHomeomorph q '' (h q '' S) := by
  change (fun x => Φ.fiberHomeomorph q (h q x)) '' S = _
  exact (Set.image_image _ _ _).symm

end Postcomposition

end TopologicalHomeomorphismFamily

end Smoothability
