/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Data.Nat.SuccPred

/-!
# Finite covers from bounded disjoint packings

A uniform cardinal bound for every finite disjoint packing produces a
realized maximum. An intersection-recentering rule then turns that maximum
into a finite enlarged cover with centers in the original arbitrary set.
No topology, measurability or initially finite maximal packing is assumed.
-/

set_option autoImplicit false

namespace Set

/-- Bounded finite disjoint packings yield a finite enlarged cover. The
original set may be empty or arbitrary. Intersection recentering replaces
any assumption that the neighborhoods themselves arise from a metric. -/
theorem exists_finset_pairwiseDisjoint_cover_of_card_le
    {α : Type*} (X : Set α) (U V : α → Set α) (N : ℕ)
    (hself : ∀ x ∈ X, x ∈ U x)
    (hinter : ∀ x ∈ X, ∀ y ∈ X, (U x ∩ U y).Nonempty → U x ⊆ V y)
    (hcard : ∀ F : Finset α, (F : Set α) ⊆ X →
      Set.PairwiseDisjoint (F : Set α) U → F.card ≤ N) :
    ∃ F : Finset α, (F : Set α) ⊆ X ∧
      Set.PairwiseDisjoint (F : Set α) U ∧ F.card ≤ N ∧
      X ⊆ ⋃ y ∈ F, V y := by
  classical
  let C : Set ℕ := {n | ∃ F : Finset α, (F : Set α) ⊆ X ∧
    Set.PairwiseDisjoint (F : Set α) U ∧ F.card = n}
  have hzero : 0 ∈ C := by
    refine ⟨∅, ?_, ?_, rfl⟩ <;> simp
  have hbounded : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro n ⟨F, hFX, hFD, hFn⟩
    simpa only [hFn] using hcard F hFX hFD
  obtain ⟨n, hn, hmax⟩ := hbounded.exists_isGreatest_of_nonempty ⟨0, hzero⟩
  obtain ⟨F, hFX, hFD, hFn⟩ := hn
  refine ⟨F, hFX, hFD, hcard F hFX hFD, ?_⟩
  intro x hx
  by_contra hnotCover
  have hnot (y : α) (hy : y ∈ F) : x ∉ V y := by
    intro hxy
    exact hnotCover (mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hy, hxy⟩⟩)
  have hxnot : x ∉ F := by
    intro hxF
    have hxx : (U x ∩ U x).Nonempty := ⟨x, hself x hx, hself x hx⟩
    exact hnot x hxF (hinter x hx x hx hxx (hself x hx))
  have hnewX : ((insert x F : Finset α) : Set α) ⊆ X := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hx
    · exact hFX hy
  have hnewD : Set.PairwiseDisjoint (((insert x F : Finset α) : Set α)) U := by
    rw [Finset.coe_insert]
    apply hFD.insert_of_notMem hxnot
    intro y hy
    by_contra hxy
    exact hnot y hy (hinter x hx y (hFX hy)
      (not_disjoint_iff_nonempty_inter.mp hxy) (hself x hx))
  have hbound : (insert x F).card ≤ n := hmax ⟨insert x F, hnewX, hnewD, rfl⟩
  rw [Finset.card_insert_of_notMem hxnot, hFn] at hbound
  exact Nat.not_succ_le_self n hbound

end Set
