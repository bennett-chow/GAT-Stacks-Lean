/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Maps.Proper.Basic

/-! # A quotient by a finite group is proper

This applies to the actual quotient topology and orbit fibers. Freeness is not
required: finite orbits are compact, and finite saturation preserves closed sets.
-/

open Set Topology
variable {G X Y : Type*} [Group G] [Finite G] [MulAction G X]
  [TopologicalSpace X] [TopologicalSpace Y] [ContinuousConstSMul G X]

/-- A topological quotient by the actual orbits of a finite continuous group action
is a proper map. -/
theorem Topology.IsQuotientMap.isProperMap_of_finite_group {f : X → Y}
    (hf : IsQuotientMap f)
    (horbit : ∀ x y, f x = f y ↔ x ∈ MulAction.orbit G y) : IsProperMap f := by
  apply isProperMap_iff_isClosedMap_and_compact_fibers.mpr
  refine ⟨hf.continuous, ?_, ?_⟩
  · intro C hC
    apply hf.isCoinducing.isClosed_preimage.mp
    have heq : f ⁻¹' (f '' C) = ⋃ g : G, (g • ·) '' C := by
      ext x
      constructor
      · rintro ⟨y, hy, hxy⟩
        obtain ⟨g, hg⟩ := (horbit x y).mp hxy.symm
        exact mem_iUnion.mpr ⟨g, y, hy, hg⟩
      · intro hx
        obtain ⟨g, y, hy, rfl⟩ := mem_iUnion.mp hx
        exact ⟨y, hy, ((horbit (g • y) y).mpr ⟨g, rfl⟩).symm⟩
    rw [heq]
    exact isClosed_iUnion_of_finite (fun g => isClosedMap_smul g C hC)
  · intro y
    obtain ⟨x, rfl⟩ := hf.surjective y
    have heq : f ⁻¹' {f x} = MulAction.orbit G x := by
      ext z
      exact horbit z x
    rw [heq]
    exact (Set.finite_range (fun g : G => g • x)).isCompact

/-- A finite-group quotient with compact target has compact total space. -/
theorem Topology.IsQuotientMap.compactSpace_of_finite_group [CompactSpace Y] {f : X → Y}
    (hf : IsQuotientMap f)
    (horbit : ∀ x y, f x = f y ↔ x ∈ MulAction.orbit G y) : CompactSpace X := by
  apply isCompact_univ_iff.mp
  simpa only [preimage_univ] using
    (hf.isProperMap_of_finite_group horbit).isCompact_preimage isCompact_univ
