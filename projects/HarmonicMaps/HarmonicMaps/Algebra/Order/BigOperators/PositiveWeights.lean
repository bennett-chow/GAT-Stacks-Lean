/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# An active value below a finite weighted average

Zero weights must be excluded when selecting a geometric center from a
partition: an inactive center need not lie near the evaluation point.
-/
open Finset
variable {ι R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A convex average dominates at least one value with strictly positive weight. -/
theorem Finset.exists_pos_weight_le_sum (s : Finset ι) (w z : ι → R)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1) :
    ∃ i ∈ s, 0 < w i ∧ z i ≤ ∑ j ∈ s, w j * z j := by
  classical
  let t := s.filter fun i => w i ≠ 0
  have ht : ∑ i ∈ t, w i = 1 := by simpa only [t, sum_filter_ne_zero] using hs
  have heq : ∑ i ∈ t, w i * z i = ∑ i ∈ s, w i * z i := by
    apply sum_subset (filter_subset _ _)
    intro i hi hnot
    have hz : w i = 0 := by
      by_contra hn
      exact hnot (mem_filter.mpr ⟨hi, hn⟩)
    rw [hz, zero_mul]
  obtain ⟨i, hi, hle⟩ : ∃ i ∈ t,
      w i * z i ≤ w i * (∑ j ∈ s, w j * z j) := by
    apply exists_le_of_sum_le (nonempty_of_sum_ne_zero (by rw [ht]; norm_num))
    rw [← sum_mul, ht, one_mul, heq]
  obtain ⟨his, hwi⟩ := mem_filter.mp hi
  have hpos : 0 < w i := (hw i his).lt_of_ne' hwi
  exact ⟨i, his, hpos, (mul_le_mul_iff_right₀ hpos).mp hle⟩
