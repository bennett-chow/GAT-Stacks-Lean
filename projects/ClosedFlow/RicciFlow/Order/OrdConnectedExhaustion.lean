/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Set.Countable
import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Increasing compact interval exhaustions of an interval -/

open Set Filter

/-- Every order-connected set of reals is exhausted by an increasing sequence of
compact intervals contained in it, so that every compact interval contained in the
set is eventually contained in one of them. Empty intervals are allowed. -/
theorem Set.OrdConnected.exists_Icc_exhaustion {K : Set ℝ} (hK : K.OrdConnected) :
    ∃ a b : ℕ → ℝ, Antitone a ∧ Monotone b ∧ (∀ m, Icc (a m) (b m) ⊆ K) ∧
      ∀ x y : ℝ, Icc x y ⊆ K → ∀ᶠ m in atTop, Icc x y ⊆ Icc (a m) (b m) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨fun _ => 1, fun _ => 0, antitone_const, monotone_const, fun m => ?_,
      fun x y hxy => Eventually.of_forall fun m => ?_⟩
    · simp
    · simp [subset_empty_iff.1 hxy]
  let S : Set ℝ := K ∩ (range ((↑) : ℚ → ℝ) ∪ {x | IsLeast K x} ∪ {x | IsGreatest K x})
  have hSK : S ⊆ K := inter_subset_left
  have hScount : S.Countable := by
    refine (Countable.union (Countable.union (countable_range _) ?_) ?_).mono inter_subset_right
    · exact Subsingleton.countable fun x hx y hy => IsLeast.unique hx hy
    · exact Subsingleton.countable fun x hx y hy => IsGreatest.unique hx hy
  have hlow : ∀ x ∈ K, ∃ p ∈ S, p ≤ x := by
    intro x hx
    by_cases h : IsLeast K x
    · exact ⟨x, ⟨hx, Or.inl (Or.inr h)⟩, le_rfl⟩
    · obtain ⟨z, hz, hzx⟩ : ∃ z ∈ K, z < x := by
        by_contra hc
        exact h ⟨hx, fun z hz => not_lt.1 fun hzx => hc ⟨z, hz, hzx⟩⟩
      obtain ⟨q, hzq, hqx⟩ := exists_rat_btwn hzx
      exact ⟨q, ⟨hK.out hz hx ⟨hzq.le, hqx.le⟩, Or.inl (Or.inl ⟨q, rfl⟩)⟩, hqx.le⟩
  have hhigh : ∀ x ∈ K, ∃ p ∈ S, x ≤ p := by
    intro x hx
    by_cases h : IsGreatest K x
    · exact ⟨x, ⟨hx, Or.inr h⟩, le_rfl⟩
    · obtain ⟨z, hz, hxz⟩ : ∃ z ∈ K, x < z := by
        by_contra hc
        exact h ⟨hx, fun z hz => not_lt.1 fun hxz => hc ⟨z, hz, hxz⟩⟩
      obtain ⟨q, hxq, hqz⟩ := exists_rat_btwn hxz
      exact ⟨q, ⟨hK.out hx hz ⟨hxq.le, hqz.le⟩, Or.inl (Or.inl ⟨q, rfl⟩)⟩, hxq.le⟩
  have hSne : S.Nonempty := by
    obtain ⟨p, hp, -⟩ := hlow x₀ hx₀
    exact ⟨p, hp⟩
  obtain ⟨s, hs⟩ := hScount.exists_eq_range hSne
  have hsK : ∀ j, s j ∈ K := fun j => hSK (hs ▸ mem_range_self j)
  have hne : ∀ m, (Finset.range (m + 1)).Nonempty := fun m => ⟨0, by simp⟩
  refine ⟨fun m => (Finset.range (m + 1)).inf' (hne m) s,
    fun m => (Finset.range (m + 1)).sup' (hne m) s, ?_, ?_, ?_, ?_⟩
  · intro m n hmn
    exact Finset.inf'_mono s (Finset.range_subset_range.2 (by omega)) (hne m)
  · intro m n hmn
    exact Finset.sup'_mono s (Finset.range_subset_range.2 (by omega)) (hne m)
  · intro m
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' (hne m) s
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (hne m) s
    simp only [hi, hj]
    exact hK.out (hsK i) (hsK j)
  · intro x y hxy
    rcases lt_or_ge y x with h | h
    · exact Eventually.of_forall fun m => by simp [Icc_eq_empty_of_lt h]
    · obtain ⟨p, hpS, hpx⟩ := hlow x (hxy ⟨le_rfl, h⟩)
      obtain ⟨q, hqS, hyq⟩ := hhigh y (hxy ⟨h, le_rfl⟩)
      rw [hs] at hpS hqS
      obtain ⟨i, rfl⟩ := hpS
      obtain ⟨j, rfl⟩ := hqS
      filter_upwards [eventually_ge_atTop i, eventually_ge_atTop j] with m hi hj
      exact Icc_subset_Icc
        ((Finset.inf'_le s (Finset.mem_range.2 (by omega))).trans hpx)
        (hyq.trans (Finset.le_sup' s (Finset.mem_range.2 (by omega))))
