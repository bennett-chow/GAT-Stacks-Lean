/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.Covering.DoubleCoverComponents
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.SetTheory.Cardinal.Finite

/-! # Actual connected components of finite closed covers

Restricting a closed finite covering to a clopen part still gives a covering.
Over a connected base, every connected component of a locally connected total
space projects onto the base and its actual fiber cardinality only decreases.
-/

open Set Function
namespace IsCoveringMap
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
  {p : X → Y}

/-- Restriction to an actual clopen part of a finite closed cover remains
a covering map. -/
theorem restrict_clopen (hp : IsCoveringMap p) (hclosed : IsClosedMap p)
    (hfin : ∀ y, (p ⁻¹' {y}).Finite) {C : Set X} (hC : IsClopen C) :
    IsCoveringMap (fun x : C => p x) := by
  have hcl : IsClosedMap (fun x : C => p x) :=
    hclosed.comp hC.isClosed.isClosedMap_subtype_val
  have hloc : IsLocalHomeomorph (fun x : C => p x) :=
    hp.isLocalHomeomorph.comp hC.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  apply hcl.isCoveringMapOn_of_isLocalHomeomorphOn
  · intro y _
    change (Subtype.val ⁻¹' (p ⁻¹' {y}) : Set C).Finite
    exact (hfin y).preimage Subtype.val_injective.injOn
  · simpa only [preimage_univ] using
      (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mp hloc)

/-- Every actual connected component of a locally connected finite closed
cover of a connected base is a surjective cover, with no increase of degree. -/
theorem connectedComponent_cover [LocallyConnectedSpace X] [ConnectedSpace Y]
    (hp : IsCoveringMap p) (hclosed : IsClosedMap p)
    (hfin : ∀ y, (p ⁻¹' {y}).Finite) (x₀ : X) :
    IsCoveringMap (fun x : connectedComponent x₀ => p x) ∧
      Surjective (fun x : connectedComponent x₀ => p x) ∧
      ∀ y, Nat.card ((fun x : connectedComponent x₀ => p x) ⁻¹' {y}) ≤
        Nat.card (p ⁻¹' {y}) := by
  have hC : IsClopen (connectedComponent x₀) := isClopen_connectedComponent
  refine ⟨hp.restrict_clopen hclosed hfin hC, ?_, ?_⟩
  · intro y
    have himg := DifferentialGeometry.Topology.Covering.clopen_image_eq_univ
      hp hclosed hC (⟨x₀, mem_connectedComponent⟩ : (connectedComponent x₀).Nonempty)
    obtain ⟨x, hx, hpx⟩ := himg.symm ▸ mem_univ y
    exact ⟨⟨x, hx⟩, hpx⟩
  · intro y
    let := (hfin y).to_subtype
    exact Nat.card_le_card_of_injective
      (fun x : ((fun x : connectedComponent x₀ => p x) ⁻¹' {y}) =>
        (⟨x.1.1, x.2⟩ : p ⁻¹' {y}))
      (fun x z h => by
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun t : p ⁻¹' {y} => (t : X)) h)

end IsCoveringMap
