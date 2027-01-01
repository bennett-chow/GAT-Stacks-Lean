/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CoordinateBall

/-! # Finite disjoint coordinate-ball complements and their center complements -/

public section

noncomputable section

open Set Metric ContinuousMap

namespace Smoothability

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace X] [T2Space X]

private def HasInclusionHomotopyEquiv (A B : Set X) : Prop :=
  ∃ e : A ≃ₕ B, ∀ x, (e x : X) = x

omit [T2Space X] in
private theorem hasInclusionHomotopyEquiv_refl (A : Set X) :
    HasInclusionHomotopyEquiv A A := ⟨HomotopyEquiv.refl A, fun _ => rfl⟩

omit [T2Space X] in
private theorem hasInclusionHomotopyEquiv_trans {A B C : Set X}
    (hAB : HasInclusionHomotopyEquiv A B) (hBC : HasInclusionHomotopyEquiv B C) :
    HasInclusionHomotopyEquiv A C := by
  obtain ⟨e, he⟩ := hAB
  obtain ⟨f, hf⟩ := hBC
  exact ⟨e.trans f, fun x => (hf (e x)).trans (he x)⟩

private theorem hasInclusionHomotopyEquiv_finiteBalls_away
    (B : ι → CoordinateBall X E) (s : Finset ι)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i).closedSet (B j).closedSet)
    {K F : Set X} (hKF : K ⊆ F) (hF : IsClosed F)
    (hBF : ∀ i ∈ s, Disjoint (B i).closedSet F) :
    HasInclusionHomotopyEquiv (K ∪ ⋃ i ∈ s, (B i).interior)ᶜ
      (K ∪ ⋃ i ∈ s, {(B i).center})ᶜ := by
  classical
  induction s using Finset.induction_on generalizing K F with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty]
    exact hasInclusionHomotopyEquiv_refl _
  | @insert i s hi ih =>
    have hsi : ∀ j ∈ s, j ≠ i := fun j hj he => hi (he ▸ hj)
    have hclosed : IsClosed (⋃ j ∈ s, (B j).closedSet) :=
      isClosed_biUnion_finset fun j _ => (B j).isClosed_closedSet
    have hsub : K ∪ ⋃ j ∈ s, (B j).interior ⊆ F ∪ ⋃ j ∈ s, (B j).closedSet := by
      apply union_subset_union hKF
      exact iUnion₂_mono fun j _ => (B j).interior_subset_closedSet
    have hd : Disjoint (B i).closedSet (F ∪ ⋃ j ∈ s, (B j).closedSet) := by
      rw [disjoint_union_right, disjoint_iUnion₂_right]
      exact ⟨hBF i (Finset.mem_insert_self _ _), fun j hj =>
        hdisj i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) (hsi j hj).symm⟩
    have hfirst : HasInclusionHomotopyEquiv
        ((K ∪ ⋃ j ∈ s, (B j).interior) ∪ (B i).interior)ᶜ
        ((K ∪ ⋃ j ∈ s, (B j).interior) ∪ {(B i).center})ᶜ :=
      (B i).exists_complement_homotopyEquiv_away hsub (hF.union hclosed) hd
    have hrest : HasInclusionHomotopyEquiv
        ((K ∪ {(B i).center}) ∪ ⋃ j ∈ s, (B j).interior)ᶜ
        ((K ∪ {(B i).center}) ∪ ⋃ j ∈ s, {(B j).center})ᶜ := by
      apply ih (fun j hj k hk hne => hdisj j (Finset.mem_insert_of_mem hj)
        k (Finset.mem_insert_of_mem hk) hne)
        (F := F ∪ (B i).closedSet)
      · exact union_subset_union hKF (singleton_subset_iff.mpr (B i).center_mem_closedSet)
      · exact hF.union (B i).isClosed_closedSet
      · intro j hj
        exact disjoint_union_right.mpr ⟨hBF j (Finset.mem_insert_of_mem hj),
          hdisj j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self _ _) (hsi j hj)⟩
    have hmiddle : ((K ∪ ⋃ j ∈ s, (B j).interior) ∪ {(B i).center}) =
        ((K ∪ {(B i).center}) ∪ ⋃ j ∈ s, (B j).interior) := by
      rw [union_assoc, union_comm (⋃ j ∈ s, (B j).interior), ← union_assoc]
    rw [hmiddle] at hfirst
    have h := hasInclusionHomotopyEquiv_trans hfirst hrest
    simpa only [Finset.mem_insert, iUnion_iUnion_eq_or_left, iUnion_iUnion_eq_left,
      union_assoc, union_left_comm, union_comm] using h

/-- Finitely many pairwise disjoint closed coordinate balls may simultaneously be
replaced by their centers. The forward homotopy-equivalence map is the actual inclusion. -/
theorem exists_finiteChartBall_complement_homotopyEquiv
    (B : ι → CoordinateBall X E) (s : Finset ι)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i).closedSet (B j).closedSet) :
    ∃ e : ↥((⋃ i ∈ s, (B i).interior)ᶜ) ≃ₕ ↥((⋃ i ∈ s, {(B i).center})ᶜ),
      ∀ x, (e x : X) = x := by
  have h := hasInclusionHomotopyEquiv_finiteBalls_away B s hdisj
    (K := ∅) (F := ∅) (by simp) isClosed_empty (by simp)
  change HasInclusionHomotopyEquiv _ _
  simpa only [empty_union] using h

end Smoothability
