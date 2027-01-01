/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! # Bounding a finite family by its short time clusters -/

set_option autoImplicit false
open Set
open scoped BigOperators

namespace Finset

/-- If a finite family has all its times in [a,b] and every subfamily
of time diameter at most h has cardinality at most B, then its cardinality
is at most ((b-a)/h+1)*B. Floor bins include both interval endpoints;
the family may be empty and its times need not be distinct. -/
theorem card_le_of_interval_cluster_bound
    {ι : Type*} (s : Finset ι) (f : ι → ℝ) {a b h B : ℝ}
    (hab : a ≤ b) (hh : 0 < h) (htime : ∀ i ∈ s, f i ∈ Icc a b)
    (hcluster : ∀ v : Finset ι, v ⊆ s →
      (∀ i ∈ v, ∀ j ∈ v, |f i - f j| ≤ h) → (v.card : ℝ) ≤ B) :
    (s.card : ℝ) ≤ ((b - a) / h + 1) * B := by
  classical
  let bin := fun i => Nat.floor ((f i - a) / h)
  let N := Nat.floor ((b - a) / h) + 1
  have hB : 0 ≤ B := by
    simpa only [card_empty, Nat.cast_zero] using
      hcluster ∅ (empty_subset s) (by simp)
  have hmaps : ∀ i ∈ s, bin i ∈ range N := by
    intro i hi
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (sub_le_sub_right (htime i hi).2 a) hh.le))
  have hfiber (m : ℕ) : ((s.filter (fun i => bin i = m)).card : ℝ) ≤ B := by
    apply hcluster _ (filter_subset _ s)
    intro i hi j hj
    obtain ⟨his, hi⟩ := mem_filter.mp hi
    obtain ⟨hjs, hj⟩ := mem_filter.mp hj
    have hil := Nat.floor_le (div_nonneg (sub_nonneg.mpr (htime i his).1) hh.le)
    have hih := Nat.lt_floor_add_one ((f i - a) / h)
    have hjl := Nat.floor_le (div_nonneg (sub_nonneg.mpr (htime j hjs).1) hh.le)
    have hjh := Nat.lt_floor_add_one ((f j - a) / h)
    change Nat.floor ((f i - a) / h) = m at hi
    change Nat.floor ((f j - a) / h) = m at hj
    rw [hi] at hil hih
    rw [hj] at hjl hjh
    have hil' := (le_div_iff₀ hh).mp hil
    have hih' := (div_lt_iff₀ hh).mp hih
    have hjl' := (le_div_iff₀ hh).mp hjl
    have hjh' := (div_lt_iff₀ hh).mp hjh
    apply abs_le.mpr
    constructor <;> linarith only [hil', hih', hjl', hjh']
  have hcard : (s.card : ℝ) = ∑ m ∈ range N, ((s.filter (fun i => bin i = m)).card : ℝ) := by
    exact_mod_cast (card_eq_sum_card_fiberwise hmaps)
  calc
    (s.card : ℝ) = ∑ m ∈ range N, ((s.filter (fun i => bin i = m)).card : ℝ) := hcard
    _ ≤ ∑ _m ∈ range N, B := sum_le_sum (fun m _ => hfiber m)
    _ = ((Nat.floor ((b - a) / h) : ℝ) + 1) * B := by
      simp only [sum_const, card_range, nsmul_eq_mul, N, Nat.cast_add, Nat.cast_one]
    _ ≤ ((b - a) / h + 1) * B :=
      mul_le_mul_of_nonneg_right (add_le_add
        (Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hh.le)) le_rfl) hB

end Finset
