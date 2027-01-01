/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Summable increments, quantitative bad-scale counting, and the finite depth
bound for repeated definite volume gain. These are the order/series steps used
in CJN's entropy telescoping and volume-improvement decomposition. -/

open Finset
open scoped BigOperators

namespace Monotone
variable {f : ℕ → ℝ} (hf : Monotone f) {B : ℝ} (hB : ∀ i, f i ≤ B)
include hf hB

theorem summable_nat_differences : Summable (fun i => f (i + 1) - f i) := by
  apply summable_of_sum_range_le (c := B - f 0)
    (fun i => sub_nonneg.mpr (hf (Nat.le_succ i)))
  intro N
  rw [sum_range_sub]
  exact sub_le_sub_right (hB N) _

theorem tsum_nat_differences_le : (∑' i, (f (i + 1) - f i)) ≤ B - f 0 := by
  apply (hf.summable_nat_differences hB).tsum_le_of_sum_range_le
  intro N
  rw [sum_range_sub]
  exact sub_le_sub_right (hB N) _

/-- Any finite collection of scales with gain at least ε has cardinality at
most the available variation divided by ε. No spacing between those scales is
assumed. This is the quantitative counting estimate, not only finiteness. -/
theorem card_large_differences_le (s : Finset ℕ) {ε : ℝ} (hε : 0 < ε)
    (hs : ∀ i ∈ s, ε ≤ f (i + 1) - f i) :
    (s.card : ℝ) ≤ (B - f 0) / ε := by
  apply (le_div_iff₀ hε).mpr
  calc
    (s.card : ℝ) * ε = ∑ i ∈ s, ε := by simp
    _ ≤ ∑ i ∈ s, (f (i + 1) - f i) := sum_le_sum hs
    _ ≤ ∑' i, (f (i + 1) - f i) :=
      (hf.summable_nat_differences hB).sum_le_tsum s
        (fun i _ => sub_nonneg.mpr (hf (Nat.le_succ i)))
    _ ≤ B - f 0 := hf.tsum_nat_differences_le hB

end Monotone

/-- A chain of N definite gains cannot exceed the available range. Only the
first N steps are assumed, so this applies to a branch of a finite recovery tree. -/
theorem length_mul_le_of_uniform_gain (f : ℕ → ℝ) (N : ℕ) (c B : ℝ)
    (hgain : ∀ i < N, f i + c ≤ f (i + 1)) (hB : f N ≤ B) :
    (N : ℝ) * c ≤ B - f 0 := by
  have hsum : ∑ i ∈ range N, c ≤ ∑ i ∈ range N, (f (i + 1) - f i) := by
    apply sum_le_sum
    intro i hi
    have h := hgain i (mem_range.mp hi)
    linarith
  rw [sum_range_sub] at hsum
  simp only [sum_const, card_range, nsmul_eq_mul] at hsum
  linarith

/-- Once the number of recovery generations exceeds the available volume range
divided by the definite gain, no branch can remain. -/
theorem not_uniform_gain_chain (f : ℕ → ℝ) (N : ℕ) (c B : ℝ)
    (hdepth : B - f 0 < (N : ℝ) * c) :
    ¬ ((∀ i < N, f i + c ≤ f (i + 1)) ∧ f N ≤ B) := by
  rintro ⟨hgain, hB⟩
  exact (not_le_of_gt hdepth) (length_mul_le_of_uniform_gain f N c B hgain hB)
