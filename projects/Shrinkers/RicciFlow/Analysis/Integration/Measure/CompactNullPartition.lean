/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.NullFrontierCover
import Mathlib.Order.Disjointed

/-! # Compact pieces subordinate to a finite cover with negligible overlaps -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace RicciFlow.Analysis.Integration.Measure

/-- Closing the successive differences of a finite open cover preserves total
measure if the cover frontiers are null on the compact set. The pieces are
compact and remain inside the closures of the prescribed cover members. -/
theorem exists_compact_null_overlap_partition
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) {K : Set X} (hK : IsCompact K) {N : ℕ}
    (U : Fin N → Set X) (hU : ∀ i, IsOpen (U i))
    (hnull : ∀ i, μ (frontier (U i) ∩ K) = 0)
    (hcover : K ⊆ ⋃ i, U i) :
    ∃ C : Fin N → Set X,
      (∀ i, IsCompact (C i) ∧ C i ⊆ K ∧ C i ⊆ closure (U i)) ∧
      (⋃ i, C i) = K ∧ Pairwise (fun i j => AEDisjoint μ (C i) (C j)) ∧
      ∑ i, μ (C i) = μ K := by
  classical
  let C : Fin N → Set X := fun i => K ∩
    (closure (U i) \ ⋃ j, ⋃ (_ : j < i), U j)
  have hc (i) : IsCompact (C i) := by
    apply hK.inter_right
    exact isClosed_closure.sdiff (isOpen_iUnion fun j => isOpen_iUnion fun _ => hU j)
  have hck (i) : C i ⊆ K := inter_subset_left
  have hcu (i) : C i ⊆ closure (U i) := fun _ hx => hx.2.1
  have heq : (⋃ i, C i) = K := by
    apply Subset.antisymm (iUnion_subset hck)
    intro x hx
    have hx' : x ∈ ⋃ i, disjointed U i := by
      rw [iUnion_disjointed]
      exact hcover hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
    rw [disjointed_eq_inter_compl] at hi
    refine mem_iUnion.mpr ⟨i, hx, subset_closure hi.1, ?_⟩
    simpa only [mem_compl_iff, mem_iUnion, mem_iInter, not_exists] using hi.2
  have hpair : Pairwise (fun i j => AEDisjoint μ (C i) (C j)) := by
    have hord (i j : Fin N) (hij : i < j) : AEDisjoint μ (C i) (C j) := by
      apply measure_mono_null _ (hnull i)
      intro x hx
      refine ⟨?_, hx.1.1⟩
      rw [frontier, (hU i).interior_eq]
      refine ⟨hx.1.2.1, ?_⟩
      intro hxi
      exact hx.2.2.2 (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hij, hxi⟩⟩)
    intro i j hij
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact hord i j hij
    · exact (hord j i hij).symm
  refine ⟨C, fun i => ⟨hc i, hck i, hcu i⟩, heq, hpair, ?_⟩
  simpa only [tsum_fintype, heq] using
    (measure_iUnion₀ hpair (fun i => (hc i).measurableSet.nullMeasurableSet)).symm

end RicciFlow.Analysis.Integration.Measure
