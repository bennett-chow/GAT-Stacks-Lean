/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Covering.Quotient
import Mathlib.Algebra.Group.Action.TransferInstance

/-! # Transporting a regular cover along its source homeomorphism -/

open Topology
namespace IsQuotientCoveringMap
variable {E X Y G : Type*} [TopologicalSpace E] [TopologicalSpace X]
  [TopologicalSpace Y] [Group G] [MulAction G E] {f : E → X}

/-- Precomposition by an actual source homeomorphism preserves a regular
cover, with the genuine conjugated deck action on the new source. -/
theorem comp_homeomorph (hf : IsQuotientCoveringMap f G) (e : Y ≃ₜ E) :
    let : MulAction G Y := e.toEquiv.mulAction G
    IsQuotientCoveringMap (f ∘ e) G := by
  let : MulAction G Y := e.toEquiv.mulAction G
  have hsmul (g : G) (y : Y) : e (g • y) = g • e y :=
    e.apply_symm_apply _
  refine {
    toIsQuotientMap := hf.toIsQuotientMap.comp e.isQuotientMap
    continuous_const_smul := fun g =>
      e.symm.continuous.comp ((hf.continuous_const_smul g).comp e.continuous)
    apply_eq_iff_mem_orbit := ?_
    disjoint := ?_ }
  · intro y z
    change f (e y) = f (e z) ↔ _
    rw [hf.apply_eq_iff_mem_orbit]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨g, e.injective ((hsmul g z).trans hg)⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g, (hsmul g z).symm⟩
  · intro y
    obtain ⟨U, hU, hdis⟩ := hf.disjoint (e y)
    refine ⟨e ⁻¹' U, e.continuous.continuousAt.preimage_mem_nhds hU, ?_⟩
    intro g hg
    obtain ⟨z, ⟨w, hw, rfl⟩, hz⟩ := hg
    exact hdis g ⟨e (g • w), ⟨e w, hw, (hsmul g w).symm⟩, hz⟩

end IsQuotientCoveringMap
