/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic.Linarith

/-! # A Lipschitz map on a closed period descends to the metric circle

For points separated by more than half the period, use the endpoint
identity and the two short pieces of the arc through the seam.
-/

open Set

namespace AddCircle

variable {p : ℝ} [hp : Fact (0 < p)] {Y : Type*} [PseudoMetricSpace Y]
  {a : ℝ} {f : ℝ → Y} {L : ℝ}

private theorem ordered_arc (seam : f a = f (a + p))
    (bound : ∀ x ∈ Icc a (a + p), ∀ y ∈ Icc a (a + p), dist (f x) (f y) ≤ L * |x - y|)
    {x y : ℝ} (hx : x ∈ Icc a (a + p)) (hy : y ∈ Icc a (a + p)) (h : y ≤ x) :
    dist (f x) (f y) ≤ L * dist (x : AddCircle p) (y : AddCircle p) := by
  have pp := hp.out
  rw [dist_eq_norm, ← coe_sub]
  by_cases near : x - y ≤ p / 2
  · have short : |x - y| ≤ |p| / 2 := by
      rw [abs_of_pos pp, abs_of_nonneg (sub_nonneg.mpr h)]
      exact near
    rw [(norm_coe_eq_abs_iff p pp.ne').mpr short]
    exact bound x hx y hy
  have far : |x - y - p| ≤ |p| / 2 := by
    rw [abs_of_pos pp, abs_le]
    constructor <;> linarith [hx.2, hy.1]
  have eq : ((x - y - p : ℝ) : AddCircle p) = ↑(x - y) := by
    rw [coe_sub, coe_period, sub_zero]
  rw [← eq, (norm_coe_eq_abs_iff p pp.ne').mpr far,
    abs_of_nonpos (show x - y - p ≤ 0 by linarith [hx.2, hy.1])]
  have endpts : a ≤ a + p := by linarith
  have first := bound x hx (a + p) (right_mem_Icc.mpr endpts)
  have last := bound a (left_mem_Icc.mpr endpts) y hy
  rw [abs_of_nonpos (sub_nonpos.mpr hx.2), ← seam] at first
  rw [abs_of_nonpos (sub_nonpos.mpr hy.1)] at last
  linarith [dist_triangle (f x) (f a) (f y)]

/-- Matching endpoint values preserve the Lipschitz bound with respect
to the shorter arc on the quotient. No differentiability at the seam is needed. -/
theorem dist_liftIco_le (seam : f a = f (a + p))
    (bound : ∀ x ∈ Icc a (a + p), ∀ y ∈ Icc a (a + p), dist (f x) (f y) ≤ L * |x - y|)
    (z w : AddCircle p) :
    dist (liftIco p a f z) (liftIco p a f w) ≤ L * dist z w := by
  let x := (equivIco p a z).val
  let y := (equivIco p a w).val
  have hx : x ∈ Ico a (a + p) := (equivIco p a z).property
  have hy : y ∈ Ico a (a + p) := (equivIco p a w).property
  have ex : (x : AddCircle p) = z := coe_equivIco
  have ey : (y : AddCircle p) = w := coe_equivIco
  rw [← ex, ← ey, liftIco_coe_apply hx, liftIco_coe_apply hy]
  rcases le_total y x with e | e
  · exact ordered_arc seam bound (Ico_subset_Icc_self hx) (Ico_subset_Icc_self hy) e
  · rw [dist_comm, dist_comm (x : AddCircle p)]
    exact ordered_arc seam bound (Ico_subset_Icc_self hy) (Ico_subset_Icc_self hx) e

end AddCircle
