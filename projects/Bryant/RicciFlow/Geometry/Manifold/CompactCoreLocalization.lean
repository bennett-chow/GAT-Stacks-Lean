/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Compactness.LocallyCompact

/-! # Compact capture from estimates in connected coordinate neighborhoods -/
open Set Filter Topology TopologicalSpace
namespace RicciFlow.Geometry.Manifold
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [LocallyPathConnectedSpace X]

/-- An eventual estimate on each compact core with interior in a relatively
compact path-connected open set gives the same estimate on any compact set.
No connectedness assumption on the compact set or the whole space is needed. -/
theorem eventually_on_compact_of_connected_cores {P : ℕ → X → Prop}
    (h : ∀ (V : Opens X) [PathConnectedSpace V], IsCompact (closure (V : Set X)) →
      ∀ (L : Set V), IsCompact L → (interior (Subtype.val '' L : Set X)).Nonempty →
        ∀ᶠ n in atTop, ∀ x : V, x ∈ L → P n x)
    {K : Set X} (hK : IsCompact K) : ∀ᶠ n in atTop, ∀ x ∈ K, P n x := by
  classical
  have hlocal (x : X) : ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
      ∀ᶠ n in atTop, ∀ z ∈ O, P n z := by
    obtain ⟨Z, hZ, hxZ, _⟩ := exists_compact_subset isOpen_univ (mem_univ x)
    obtain ⟨V, ⟨hV, hxV, hpV⟩, hVZ⟩ := (isOpen_isPathConnected_basis x).mem_iff.mp
      (isOpen_interior.mem_nhds hxZ)
    let O : Opens X := ⟨V, hV⟩
    let : PathConnectedSpace O := isPathConnected_iff_pathConnectedSpace.mp hpV
    obtain ⟨D, hD, hxD, hDV⟩ := exists_compact_subset hV hxV
    let L : Set O := Subtype.val ⁻¹' D
    have hL : IsCompact L := Topology.IsInducing.subtypeVal.isCompact_preimage' hD
      (fun z hz => ⟨⟨z, hDV hz⟩, rfl⟩)
    have him : Subtype.val '' L = D := image_preimage_eq_of_subset
      (fun z hz => ⟨⟨z, hDV hz⟩, rfl⟩)
    have hc : IsCompact (closure (O : Set X)) :=
      hZ.of_isClosed_subset isClosed_closure
        (closure_minimal (hVZ.trans interior_subset) hZ.isClosed)
    have hh := h O hc L hL (him.symm ▸ ⟨x, hxD⟩)
    refine ⟨interior D, isOpen_interior, hxD, hh.mono fun n hn z hz =>
      hn ⟨z, hDV (interior_subset hz)⟩ (show z ∈ D from interior_subset hz)⟩
  choose O hO hzO he using hlocal
  obtain ⟨J, hJ⟩ := hK.elim_finite_subcover O hO
    (fun z _ => mem_iUnion.mpr ⟨z, hzO z⟩)
  filter_upwards [(eventually_all_finset J).mpr (fun j _ => he j)] with n hn
  intro x hx
  obtain ⟨j, hj, hz⟩ := mem_iUnion₂.mp (hJ hx)
  exact hn j hj x hz

end RicciFlow.Geometry.Manifold
