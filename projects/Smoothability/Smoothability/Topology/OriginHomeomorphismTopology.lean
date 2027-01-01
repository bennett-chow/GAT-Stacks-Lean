/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.OpenEmbeddingFamilyInverse
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Topology.Algebra.Group.Defs

/-! # The original compact-open group of homeomorphisms fixing zero

The topology is induced by the forward continuous map into the ORIGINAL
compact-open mapping space. Inverse continuity is proved from the compact
image-control argument, not added to the topology or assumed as a premise.
This realizes the group TOP(E) used in the topological microbundle route;
no universal bundle or classifying-space theorem is asserted.
Reference: Friedl--Nagel--Orson--Powell, *A survey of the foundations of
four-manifold theory in the topological category*, Definition 6.3, p.44,
`work/ks-references/GuideTopMfd.pdf`,
https://www.maths.gla.ac.uk/~mpowell/GuideTopMfd.pdf.
The compact-control input is Kister, *Microbundles are Fibre Bundles*,
Proposition 1, pp.191--192, `work/ks-references/Kister1964Microbundles.pdf`.

-/

public section
noncomputable section

open Set Topology

namespace Smoothability

variable (E : Type*) [TopologicalSpace E] [Zero E]

/-- Actual self-homeomorphisms fixing the original origin. -/
@[expose] def originHomeomorphismSubgroup : Subgroup (E ≃ₜ E) where
  carrier := {e | e 0 = 0}
  one_mem' := rfl
  mul_mem' := by
    intro e d he hd
    change e (d 0) = 0
    rw [hd, he]
  inv_mem' := by
    intro e he
    change e.symm 0 = 0
    exact e.injective ((e.apply_symm_apply 0).trans he.symm)

/-- The original group of homeomorphisms fixing zero. -/
abbrev OriginHomeomorphism := ↥(originHomeomorphismSubgroup E)

namespace OriginHomeomorphism

variable {E}

/-- Forget to the original continuous forward map. -/
@[expose] def toContinuousMap (e : OriginHomeomorphism E) : C(E, E) :=
  ⟨e.val, e.val.continuous⟩

/-- The topology is exactly the topology induced from forward compact-open maps. -/
instance instTopologicalSpace : TopologicalSpace (OriginHomeomorphism E) :=
  TopologicalSpace.induced toContinuousMap ContinuousMap.compactOpen

theorem isInducing_toContinuousMap :
    IsInducing (toContinuousMap : OriginHomeomorphism E → C(E, E)) := ⟨rfl⟩

theorem isEmbedding_toContinuousMap :
    IsEmbedding (toContinuousMap : OriginHomeomorphism E → C(E, E)) :=
  ⟨isInducing_toContinuousMap, fun _ _ h =>
    Subtype.ext (Homeomorph.ext fun x => congrArg (fun f : C(E, E) => f x) h)⟩

theorem continuous_toContinuousMap :
    Continuous (toContinuousMap : OriginHomeomorphism E → C(E, E)) :=
  isInducing_toContinuousMap.continuous

theorem toContinuousMap_zero (e : OriginHomeomorphism E) : e.toContinuousMap 0 = 0 :=
  e.property

variable [LocallyCompactSpace E]

theorem continuous_evaluation :
    Continuous fun z : OriginHomeomorphism E × E => z.1.toContinuousMap z.2 :=
  continuous_eval.comp (continuous_toContinuousMap.prodMap continuous_id)

theorem continuous_multiplication :
    Continuous fun z : OriginHomeomorphism E × OriginHomeomorphism E => z.1 * z.2 :=
  isInducing_toContinuousMap.continuous_iff.mpr
    (ContinuousMap.continuous_comp'.comp
      ((continuous_toContinuousMap.comp continuous_snd).prodMk
        (continuous_toContinuousMap.comp continuous_fst)))

end OriginHomeomorphism

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

namespace OriginHomeomorphism

/-- Inverse evaluation is jointly continuous in the forward compact-open topology.
The finite-dimensional model itself need not be compact or have positive rank. -/
theorem continuous_inverse_evaluation :
    Continuous fun z : OriginHomeomorphism E × E => z.1.val.symm z.2 := by
  let f : OriginHomeomorphism E → C(E, E) := toContinuousMap
  have hf : ∀ e, IsOpenEmbedding (f e) := fun e => e.val.isOpenEmbedding
  let j : OriginHomeomorphism E × E → OpenEmbeddingFamily.incidence f :=
    fun z => ⟨z, ⟨z.1.val.symm z.2, z.1.val.apply_symm_apply z.2⟩⟩
  have hj : Continuous j := continuous_id.subtype_mk _
  have hc := (OpenEmbeddingFamily.continuous_inverseCoordinate f hf
    continuous_toContinuousMap (fun e => e.property)).comp hj
  have heq : (OpenEmbeddingFamily.inverseCoordinate f hf ∘ j) =
      fun z : OriginHomeomorphism E × E => z.1.val.symm z.2 := by
    funext z
    apply z.1.val.injective
    exact (OpenEmbeddingFamily.apply_inverseCoordinate f hf (j z)).trans
      (z.1.val.apply_symm_apply z.2).symm
  exact heq ▸ hc

/-- Group inversion is continuous without strengthening the compact-open topology. -/
theorem continuous_inversion : Continuous (Inv.inv : OriginHomeomorphism E →
    OriginHomeomorphism E) :=
  isInducing_toContinuousMap.continuous_iff.mpr
    (ContinuousMap.continuous_of_continuous_uncurry _ continuous_inverse_evaluation)

/-- TOP(E) is a topological group in the actual forward compact-open topology. -/
instance instIsTopologicalGroup : IsTopologicalGroup (OriginHomeomorphism E) where
  continuous_mul := continuous_multiplication
  continuous_inv := continuous_inversion

end OriginHomeomorphism

end Normed

end Smoothability
