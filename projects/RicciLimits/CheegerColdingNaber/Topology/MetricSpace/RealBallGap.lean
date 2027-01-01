/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic

/-! Converting actual real-ball gaps to center separation. -/
noncomputable section
open Set Metric

/-- A positive gap between real open balls forces the centers to be
separated by the sum of the radii plus that gap. -/
theorem Real.add_radii_gap_le_dist {a b r s d : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hd : 0 < d)
    (hgap : ∀ x ∈ ball a r, ∀ y ∈ ball b s, d ≤ dist x y) :
    r + s + d ≤ dist a b := by
  have hfirst : ∀ x ∈ closedBall a r, ∀ y ∈ ball b s, d ≤ dist x y := by
    intro x hx y hy
    have hc : IsClosed {w : ℝ | d ≤ dist w y} :=
      isClosed_le continuous_const (continuous_id.dist continuous_const)
    have hsub := closure_minimal (fun w hw => hgap w hw y hy) hc
    rw [closure_ball a hr.ne'] at hsub
    exact hsub hx
  have hclosed : ∀ x ∈ closedBall a r, ∀ y ∈ closedBall b s, d ≤ dist x y := by
    intro x hx y hy
    have hc : IsClosed {w : ℝ | d ≤ dist x w} :=
      isClosed_le continuous_const (continuous_const.dist continuous_id)
    have hsub := closure_minimal (fun w hw => hfirst x hx w hw) hc
    rw [closure_ball b hs.ne'] at hsub
    exact hsub hy
  have hdis : Disjoint (closedBall a r) (closedBall b s) := by
    apply disjoint_left.mpr
    intro x hx hy
    have hh := hclosed x hx x hy
    rw [dist_self] at hh
    exact (not_le_of_gt hd) hh
  have hrad := (disjoint_closedBall_closedBall_iff hr.le hs.le).mp hdis
  rcases le_total a b with hab | hba
  · have hx : a + r ∈ closedBall a r := by
      rw [Real.closedBall_eq_Icc]
      constructor <;> linarith
    have hy : b - s ∈ closedBall b s := by
      rw [Real.closedBall_eq_Icc]
      constructor <;> linarith
    have hh := hclosed (a + r) hx (b - s) hy
    rw [Real.dist_eq, abs_of_nonpos (by linarith : a - b ≤ 0)] at hrad ⊢
    rw [Real.dist_eq, abs_of_nonpos (by linarith : a + r - (b - s) ≤ 0)] at hh
    linarith
  · have hx : a - r ∈ closedBall a r := by
      rw [Real.closedBall_eq_Icc]
      constructor <;> linarith
    have hy : b + s ∈ closedBall b s := by
      rw [Real.closedBall_eq_Icc]
      constructor <;> linarith
    have hh := hclosed (a - r) hx (b + s) hy
    rw [Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ a - b)] at hrad ⊢
    rw [Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ a - r - (b + s))] at hh
    linarith
