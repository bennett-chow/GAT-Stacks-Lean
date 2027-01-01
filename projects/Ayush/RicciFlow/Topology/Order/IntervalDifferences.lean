/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! # Splitting nonnegative differences in real intervals
These generic helpers are kept independent of metric flows.
-/
open Set
open scoped Pointwise

namespace Set.OrdConnected

/-- In an order-connected set of reals, the first part of a nonnegative split difference is
again a difference. -/
theorem left_mem_sub_of_add_mem_sub {I : Set ℝ} (hI : I.OrdConnected) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h : a + b ∈ I - I) : a ∈ I - I := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_sub.mp h
  exact Set.mem_sub.mpr ⟨y + a, hI.out hy hx ⟨by linarith, by linarith⟩, y, hy, by ring⟩

/-- In an order-connected set of reals, the second part of a nonnegative split difference is
again a difference. -/
theorem right_mem_sub_of_add_mem_sub {I : Set ℝ} (hI : I.OrdConnected) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h : a + b ∈ I - I) : b ∈ I - I := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_sub.mp h
  exact Set.mem_sub.mpr ⟨x, hx, x - b, hI.out hy hx ⟨by linarith, by linarith⟩, by ring⟩

end Set.OrdConnected
