/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.Covering.Basic

/-! # Finite compact fibers and localization of inverse branches -/
set_option autoImplicit false
open Set
namespace RicciFlow.Topology
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A local homeomorphism has finitely many preimages of a point in a compact
set. Local invertibility is only required on that compact set. -/
theorem finite_compact_fiber [T1Space Y] {F : X → Y} (hF : Continuous F)
    {K : Set X} (hK : IsCompact K) (hloc : IsLocalHomeomorphOn F K) (y : Y) :
    (K ∩ F ⁻¹' {y}).Finite := by
  have hc : IsCompact (K ∩ F ⁻¹' {y}) :=
    hK.inter_right (isClosed_singleton.preimage hF)
  apply hc.finite
  apply IsDiscrete.of_openPartialHomeomorph F inter_subset_right
  intro x hx
  obtain ⟨e, he, hFe⟩ := hloc x hx.1
  exact ⟨e, he, hFe.symm⟩

/-- Every open neighborhood of a compact fiber contains all compact-set
preimages of sufficiently nearby target points. This rules out extra branches
appearing from outside the chosen inverse neighborhoods. -/
theorem exists_open_preimage_subset_of_compact_fiber [T2Space Y]
    {F : X → Y} (hF : Continuous F) {K V : Set X} (hK : IsCompact K)
    (hV : IsOpen V) (y : Y) (hcover : K ∩ F ⁻¹' {y} ⊆ V) :
    ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ K ∩ F ⁻¹' U ⊆ V := by
  let U := (F '' (K \ V))ᶜ
  have hU : IsOpen U := ((hK.diff hV).image hF).isClosed.isOpen_compl
  refine ⟨U, hU, ?_, ?_⟩
  · rintro ⟨x, hx, hxy⟩
    exact hx.2 (hcover ⟨hx.1, hxy⟩)
  · intro x hx
    by_contra hxV
    exact hx.2 ⟨x, ⟨hx.1, hxV⟩, rfl⟩

end RicciFlow.Topology
