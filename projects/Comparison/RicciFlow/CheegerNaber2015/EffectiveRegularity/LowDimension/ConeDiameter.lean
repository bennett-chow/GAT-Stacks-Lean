/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.CodimensionTwo.LocalRegularity.InteriorBalls
import RicciFlow.CheegerNaber2015.Stratification.Symmetry

/-! An unmarked cone two-ball approximation supplies two distant original points. -/
noncomputable section
open Set Metric WithLp
open scoped NNReal
namespace Metric
universe u
variable {X : Type u} [MetricSpace X] [ProperSpace X]

theorem exists_dist_one_lt_of_cone_twoBall (p : X) {ε : ℝ} (hε : ε ≤ 1 / 8)
    (hs : IsQuantitativelySymmetric 0 ε 2 p)
    (hnc : ∃ x ∈ closedBall p 2, 8 * ε < dist x p) : ∃ x y : X, 1 < dist x y := by
  obtain ⟨Z, dZ, cZ, H⟩ := hs
  rw [ghDistClosedBalls_comm] at H
  obtain ⟨F, hdist, hdense⟩ := exists_closedBall_approximation_of_ghDistClosedBalls_lt H
  let o := (SplitCone.vertex : SplitCone 0 Z)
  let u : closedBall o (2 : ℝ) := ⟨o, mem_closedBall_self (by norm_num)⟩
  rcases isEmpty_or_nonempty Z with hZ | ⟨z⟩
  · have hz (t : SplitCone 0 Z) : t = o := by
      apply WithLp.ofLp_injective
      apply Prod.ext
      · exact Subsingleton.elim _ _
      · change t.snd = EuclideanCone.vertex
        cases t.snd with
        | vertex => rfl
        | ray _ a => exact isEmptyElim a
    obtain ⟨x, hx, hfar⟩ := hnc
    let a : closedBall p (2 : ℝ) := ⟨x, hx⟩
    let b : closedBall p (2 : ℝ) := ⟨p, mem_closedBall_self (by norm_num)⟩
    obtain ⟨i, hi⟩ := hdense a
    obtain ⟨j, hj⟩ := hdense b
    have he : i = j := Subtype.ext ((hz i).trans (hz j).symm)
    rw [he] at hi
    have hh := dist_triangle_left a b (F j)
    change dist (F j).val x ≤ 2 * (ε * 2) at hi
    change dist (F j).val p ≤ 2 * (ε * 2) at hj
    change dist x p ≤ dist (F j).val x + dist (F j).val p at hh
    exact False.elim (by linarith only [hfar, hi, hj, hh])
  · let w : SplitCone 0 Z := toLp 2 (0, EuclideanCone.ray ⟨2, by norm_num⟩ (Classical.choice z))
    have hw : dist w o = 2 := by
      have h := SplitCone.dist_vertex_sq w
      change dist w o ^ 2 = ‖(0 : EuclideanSpace ℝ (Fin 0))‖ ^ 2 + (2 : ℝ) ^ 2 at h
      rw [norm_zero] at h
      nlinarith [dist_nonneg (x := w) (y := o)]
    let v : closedBall o (2 : ℝ) := ⟨w, mem_closedBall.mpr hw.le⟩
    have hv := (abs_le.mp (hdist v u)).1
    change -(2 * (ε * (2 : ℝ))) ≤ dist (F v) (F u) - dist w o at hv
    rw [hw] at hv
    exact ⟨(F v).val, (F u).val, by change 1 < dist (F v) (F u); linarith⟩

end Metric
