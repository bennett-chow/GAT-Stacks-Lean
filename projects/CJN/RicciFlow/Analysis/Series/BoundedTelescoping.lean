/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! A nonnegative telescoping bound from a monotone sequence and an actual upper bound.
No value at a missing limiting endpoint is introduced. -/

noncomputable section
open Finset
open scoped ENNReal
namespace ENNReal

/-- The total successive variation of a monotone real sequence is bounded
by any actual upper bound minus its initial value. -/
theorem tsum_ofReal_abs_successive_sub_le {u : ℕ → ℝ} {L : ℝ}
    (hmono : Monotone u) (hbound : ∀ j, u j ≤ L) :
    (∑' j : ℕ, ENNReal.ofReal |u (j + 1) - u j|) ≤ ENNReal.ofReal (L - u 0) := by
  have hsum (m : ℕ) : (∑ j ∈ range m, ENNReal.ofReal |u (j + 1) - u j|) =
      ENNReal.ofReal (u m - u 0) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm : 0 ≤ u m - u 0 := sub_nonneg.mpr (hmono (Nat.zero_le _))
      have hstep : 0 ≤ u (m + 1) - u m := sub_nonneg.mpr (hmono (Nat.le_succ _))
      rw [sum_range_succ, ih, abs_of_nonneg hstep, ← ENNReal.ofReal_add hm hstep]
      congr 1
      ring
  apply ENNReal.tsum_le_of_sum_range_le
  intro m
  rw [hsum m]
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (hbound m) _)

end ENNReal
