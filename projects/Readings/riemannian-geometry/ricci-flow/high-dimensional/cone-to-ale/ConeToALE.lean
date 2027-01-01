/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite estimates for a tree of ALE spaces

The heat estimate, bounds on individual annuli, existence of the tree and
the boundary Gauss–Bonnet formula are inputs from the geometric argument.
-/

namespace RicciFlow.Bamler

open Finset

/-- The numerical gap which prevents the heat evolution from taking a middle value. -/
-- BEGIN READER heat_plateau_gap
theorem heat_plateau_gap {p : ℝ} (h : p * (1 - p) < 1 / 8) :
    p < 1 / 4 ∨ 3 / 4 < p := by
  by_contra! hp
  nlinarith [mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2)]
-- END READER heat_plateau_gap

/-- The energy bound is independent of the number of intervening shells. -/
-- BEGIN READER sum_two_ended_decay
theorem sum_two_ended_decay (n : ℕ) (e : ℕ → ℝ) {a b r s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hr' : r < 1) (hs : 0 ≤ s) (hs' : s < 1)
    (h : ∀ j < n, e j ≤ a * r ^ j + b * s ^ (n - 1 - j)) :
    ∑ j ∈ range n, e j ≤ a / (1 - r) + b / (1 - s) := by
  have bound (x c : ℝ) (hx : 0 ≤ x) (hx' : x < 1) (hc : 0 ≤ c) :
      c * (∑ j ∈ range n, x ^ j) ≤ c / (1 - x) := by
    rw [le_div_iff₀ (sub_pos.mpr hx'), mul_assoc, geom_sum_mul_neg]
    nlinarith [mul_nonneg hc (pow_nonneg hx n)]
  refine (sum_le_sum (s := range n) fun j hj ↦ h j (mem_range.mp hj)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_range_reflect (fun j ↦ s ^ j)]
  exact add_le_add (bound r a hr hr' ha) (bound s b hs hs' hb)
-- END READER sum_two_ended_decay

/-- Every end weight except the first occurs once more as an inward weight.
The value of the parent map on the first vertex is immaterial. -/
-- BEGIN READER sum_vertex_energies
theorem sum_vertex_energies {V : Type*} [Fintype V] [DecidableEq V]
    (first : V) (parent : V → V) (energy euler weight : V → ℝ)
    (h : ∀ v, energy v = euler v - weight v +
      ∑ w : V, if w = first then 0 else if parent w = v then weight w else 0) :
    ∑ v, energy v = (∑ v, euler v) - weight first := by
  have hsum (w : V) :
      (∑ v : V, if w = first then (0 : ℝ) else if parent w = v then weight w else 0) =
        weight w - (if first = w then weight w else 0) := by
    by_cases hw : w = first
    · simp [hw]
    · simp [hw, Ne.symm hw]
  simp_rw [h]
  rw [sum_add_distrib, sum_sub_distrib, sum_comm]
  simp_rw [hsum]
  rw [sum_sub_distrib, sum_ite_eq, ite_eq_left (mem_univ first)]
  ring
-- END READER sum_vertex_energies

end RicciFlow.Bamler
