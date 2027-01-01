/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Topology.Connected.ComponentIn
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Compactness.Compact

/-! # Components of a relatively compact set with connected local pieces -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Topology
namespace RicciFlow.Topology
variable {X : Type*} [TopologicalSpace X]

/-- A preconnected local piece meeting the closure of a component lies in that
component. This uses the actual component, not a chosen abstract decomposition. -/
theorem inter_subset_connectedComponentIn_of_mem_closure {U V : Set X} {x p : X}
    (hV : V ∈ 𝓝 x) (hc : IsPreconnected (V ∩ U))
    (hx : x ∈ closure (connectedComponentIn U p)) :
    V ∩ U ⊆ connectedComponentIn U p := by
  obtain ⟨y, hyV, hyp⟩ := mem_closure_iff_nhds.mp hx V hV
  rw [connectedComponentIn_eq hyp]
  exact hc.subset_connectedComponentIn
    ⟨hyV, connectedComponentIn_subset U p hyp⟩ inter_subset_right

/-- Compact closure and a preconnected intersection near each closure point
force only finitely many nonempty connected components. -/
theorem finite_connectedComponentIn_image {U : Set X} (hK : IsCompact (closure U))
    (hlocal : ∀ x ∈ closure U, ∃ V : Set X,
      IsOpen V ∧ x ∈ V ∧ IsPreconnected (V ∩ U)) :
    (connectedComponentIn U '' U).Finite := by
  classical
  choose V hVo hxV hVc using fun x : closure U => hlocal x.val x.property
  have hne (x : closure U) : (V x ∩ U).Nonempty := by
    obtain ⟨y, hyV, hyU⟩ := mem_closure_iff_nhds.mp x.property (V x)
      ((hVo x).mem_nhds (hxV x))
    exact ⟨y, hyV, hyU⟩
  choose p hpV hpU using hne
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hVo (fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  apply (s.finite_toSet.image (fun x => connectedComponentIn U (p x))).subset
  rintro C ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs (subset_closure hx))
  refine ⟨y, hy, ?_⟩
  exact connectedComponentIn_eq
    ((hVc y).subset_connectedComponentIn ⟨hpV y, hpU y⟩ inter_subset_right ⟨hxy, hx⟩)

/-- Frontiers add as sets for a finite open family with disjoint closures. -/
theorem frontier_biUnion_eq_of_pairwise_disjoint_closure {ι : Type*}
    (s : Finset ι) (U : ι → Set X) (ho : ∀ i ∈ s, IsOpen (U i))
    (hd : (s : Set ι).PairwiseDisjoint (fun i => closure (U i))) :
    frontier (⋃ i ∈ s, U i) = ⋃ i ∈ s, frontier (U i) := by
  apply Subset.antisymm (s.frontier_biUnion_subset U)
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
  have hOpen : IsOpen (⋃ i ∈ s, U i) :=
    isOpen_iUnion fun i => isOpen_iUnion fun hi => ho i hi
  rw [hOpen.frontier_eq]
  rw [(ho i hi).frontier_eq] at hxi
  refine ⟨closure_mono (subset_iUnion₂_of_subset i hi subset_rfl) hxi.1, ?_⟩
  intro hxU
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxU
  by_cases hij : i = j
  · subst j
    exact hxi.2 hxj
  · exact Set.disjoint_left.mp (hd hi hj hij) hxi.1 (subset_closure hxj)

end RicciFlow.Topology
