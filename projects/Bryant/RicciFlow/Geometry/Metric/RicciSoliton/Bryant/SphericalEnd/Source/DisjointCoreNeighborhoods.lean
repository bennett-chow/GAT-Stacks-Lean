/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Order.Filter.Bases.Finite

/-! # Simultaneous compact enlargements within disjoint Euclidean chart neighborhoods -/
open Set Filter Metric Topology
open scoped Function Topology
namespace BryantBlueprint.SphericalEnd

/-- Each of finitely many disjoint compact sets can be buffered inside its
own open chart while the enlarged compact sets stay pairwise disjoint. -/
theorem exists_disjoint_compact_core_neighborhoods {X ι : Type*} [MetricSpace X]
    [ProperSpace X] [Finite ι] (K U : ι → Set X) (hc : ∀ i, IsCompact (K i))
    (hu : ∀ i, IsOpen (U i)) (hku : ∀ i, K i ⊆ U i) (hd : Pairwise (Disjoint on K)) :
    ∃ D : ι → Set X, (∀ i, IsCompact (D i) ∧ K i ⊆ interior (D i) ∧ D i ⊆ U i) ∧
      Pairwise (Disjoint on D) := by
  classical
  have hsep : Pairwise (Disjoint on fun i => 𝓝ˢ (K i)) := by
    intro i j hij
    apply (hc i).disjoint_nhdsSet_left.mpr
    intro x hx
    apply (hc j).disjoint_nhdsSet_right.mpr
    intro y hy
    exact disjoint_nhds_nhds.mpr (fun he => Set.disjoint_left.mp (hd hij) hx (he ▸ hy))
  obtain ⟨δ,hδ,hbuffer⟩ := hsep.exists_mem_filter_basis_of_disjoint
    (fun i => hasBasis_nhdsSet_cthickening (hc i))
  choose e he hsub using fun i => (hc i).exists_cthickening_subset_open (hu i) (hku i)
  let r (i : ι) := min (δ i) (e i)
  refine ⟨fun i => cthickening (r i) (K i),?_,?_⟩
  · intro i
    have hr := lt_min (hδ i) (he i)
    exact ⟨(hc i).cthickening, (self_subset_thickening hr _).trans
      (interior_maximal (thickening_subset_cthickening _ _) isOpen_thickening),
      (cthickening_mono (min_le_right ..) _).trans (hsub i)⟩
  · intro i j hij
    exact (hbuffer hij).mono (cthickening_mono (min_le_left ..) _)
      (cthickening_mono (min_le_left ..) _)

end BryantBlueprint.SphericalEnd
