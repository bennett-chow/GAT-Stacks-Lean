/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Compactness.Lindelof

/-! # Local comparison of measures on a second countable open set -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal Topology
namespace BryantOrbifold

/-- A measure bound checked in open neighborhoods of each point of a measurable set
holds globally on that set. The proof disjointifies a countable subcover. -/
theorem restrict_le_of_locally_le {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ ν : Measure X} {U : Set X}
    (hU : MeasurableSet U) (h : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ s : Set X, MeasurableSet s → s ⊆ W → μ s ≤ ν s) : μ.restrict U ≤ ν := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | hne
  · rw [Measure.restrict_empty]
    exact bot_le
  have : Nonempty U := hne.to_subtype
  choose W ho hx hle using fun x : U => h x x.property
  have hcover : U ⊆ ⋃ x, W x := fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hx _⟩
  obtain ⟨j, hj⟩ := (HereditarilyLindelofSpace.isLindelof U).indexed_countable_subcover W ho hcover
  apply Measure.le_iff.mpr
  intro S hS
  let B n := (S ∩ U) ∩ W (j n)
  have hB (n : ℕ) : MeasurableSet (B n) := (hS.inter hU).inter (ho _).measurableSet
  have he : ⋃ n, disjointed B n = S ∩ U := by
    rw [iUnion_disjointed]
    apply Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
    intro x hxu
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hj hxu.2)
    exact mem_iUnion.mpr ⟨n, hxu, hn⟩
  rw [Measure.restrict_apply hS, ← he, measure_iUnion (disjoint_disjointed B)
    (MeasurableSet.disjointed hB)]
  calc
    _ ≤ ∑' n, ν (disjointed B n) := ENNReal.tsum_le_tsum fun n =>
      hle (j n) _ (MeasurableSet.disjointed hB n) ((disjointed_le B n).trans inter_subset_right)
    _ = ν (S ∩ U) := by rw [← measure_iUnion (disjoint_disjointed B)
      (MeasurableSet.disjointed hB), he]
    _ ≤ ν S := measure_mono inter_subset_left

end BryantOrbifold
