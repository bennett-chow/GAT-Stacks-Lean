/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! A radius bound for balls contained in a proper ball of a connected space. -/

open Set

namespace Metric

/-- In a preconnected metric space, a ball contained in a proper radius-R
ball has radius at most 2R. The properness assumption prevents saturation on
bounded spaces; no length-space or completeness hypothesis is needed. -/
theorem radius_le_two_mul_of_ball_subset {X : Type*} [PseudoMetricSpace X]
    [PreconnectedSpace X] {p x : X} {r R : ℝ} (hR : 0 ≤ R)
    (hproper : ball p R ≠ univ) (hsub : ball x r ⊆ ball p R) : r ≤ 2 * R := by
  classical
  by_contra hnot
  have hr : 2 * R < r := lt_of_not_ge hnot
  have hx : dist x p < R := hsub (mem_ball_self (by linarith))
  obtain ⟨q, hq⟩ := (Set.ne_univ_iff_exists_notMem _).mp hproper
  have hqx : r ≤ dist q x := le_of_not_gt (fun h => hq (hsub h))
  obtain ⟨z, hz⟩ := intermediate_value_univ x q
    (continuous_id.dist continuous_const)
    (show 2 * R ∈ Icc (dist x x) (dist q x) from
      ⟨by simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hR,
        hr.le.trans hqx⟩)
  change dist z x = 2 * R at hz
  have hzR : dist z p < R := hsub (show dist z x < r by rwa [hz])
  have htriangle := dist_triangle z p x
  rw [dist_comm p x, hz] at htriangle
  linarith

end Metric
