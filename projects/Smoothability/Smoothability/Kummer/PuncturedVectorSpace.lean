/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.TorusQuotient
public import Smoothability.Topology.DiscretePuncturing

/-! # The actual simply connected cover candidate for the regular Kummer quotient -/

public section
noncomputable section

open Set Topology

namespace Smoothability.Kummer

/-- The actual preimage of the sixteen torus fixed points in the original vector space. -/
@[expose] def singularVectorSet : Set (ℂ × ℂ) :=
  torusProjection ⁻¹' range torusFixedPoint

theorem isClosed_singularVectorSet : IsClosed singularVectorSet :=
  (finite_range torusFixedPoint).isClosed.preimage continuous_torusProjection

theorem isDiscrete_singularVectorSet : IsDiscrete singularVectorSet := by
  apply (isLocalHomeomorph_torusProjection.isLocalHomeomorphOn
    (s := singularVectorSet)).isDiscrete_of_image
  exact (finite_range torusFixedPoint).isDiscrete.mono (image_preimage_subset _ _)

/-- The original complex vector space with precisely the half-period lifts removed. -/
abbrev PuncturedVectorSpace := ↥(singularVectorSetᶜ)

/-- The actual punctured vector-space carrier is simply connected. -/
instance puncturedVectorSpace_simplyConnectedSpace : SimplyConnectedSpace PuncturedVectorSpace :=
  isSimplyConnected_compl_closedDiscrete
    (by norm_num [← Module.finrank_eq_rank, Module.finrank_prod])
    isClosed_singularVectorSet isDiscrete_singularVectorSet

/-- The restricted original torus projection lands in its actual free locus. -/
@[expose] def puncturedTorusProjection : C(PuncturedVectorSpace, FreeTorus) where
  toFun z := ⟨torusProjection z.1, by
    apply (mem_freeTorus_iff _).mpr
    intro h
    obtain ⟨i, hi⟩ := exists_torusFixedPoint _ h
    exact z.property ⟨i, hi⟩⟩
  continuous_toFun := by fun_prop

/-- The restricted map is surjective onto the original free locus. -/
theorem puncturedTorusProjection_surjective : Function.Surjective puncturedTorusProjection := by
  intro x
  obtain ⟨z, hz⟩ := torusProjection_surjective x.1
  have hfree : z ∉ singularVectorSet := by
    rintro ⟨i, hi⟩
    apply (mem_freeTorus_iff x.1).mp x.property
    rw [← hz, ← hi]
    exact torusFixedPoint_fixed i
  exact ⟨⟨z, hfree⟩, Subtype.ext hz⟩

/-- The regular torus and its quotient are path connected by the actual quotient maps. -/
instance freeTorus_pathConnectedSpace : PathConnectedSpace FreeTorus :=
  Function.Surjective.pathConnectedSpace puncturedTorusProjection_surjective
    puncturedTorusProjection.continuous

instance freeTorusQuotient_pathConnectedSpace : PathConnectedSpace FreeTorusQuotient :=
  Function.Surjective.pathConnectedSpace Quotient.mk_surjective continuous_quotient_mk'

end Smoothability.Kummer
