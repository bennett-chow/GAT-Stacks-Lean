/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.QuadraticDilation

/-! The squared radial law determines a similarity action, including inversion. -/

noncomputable section

namespace Metric.ConeDilations

variable {X : Type*} [MetricSpace X] {p : X} (P : ConeDilations p)

theorem dist_dilate_center {a : ℝ} (ha : 0 < a) (x : X) :
    dist (P.dilate a ha x) p = a * dist x p := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg ha.le dist_nonneg)).mp
  rw [P.dist_sq]
  simp only [dist_self]
  ring

theorem dist_sq_dilates {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : X) :
    dist (P.dilate a ha x) (P.dilate b hb y) ^ 2 =
      a*b*dist x y ^ 2 + a*(a-b)*dist x p ^ 2 + b*(b-a)*dist y p ^ 2 := by
  rw [P.dist_sq, P.dist_dilate_center, dist_comm x (P.dilate b hb y), P.dist_sq, dist_comm y x]
  ring

theorem dist_dilate_dilate {a : ℝ} (ha : 0 < a) (x y : X) :
    dist (P.dilate a ha x) (P.dilate a ha y) = a * dist x y := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg ha.le dist_nonneg)).mp
  rw [P.dist_sq_dilates]
  ring

theorem dilate_one (x : X) : P.dilate 1 zero_lt_one x = x := by
  have h := P.dist_sq 1 zero_lt_one x x
  simpa using h

theorem dilate_dilate {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : X) :
    P.dilate a ha (P.dilate b hb x) = P.dilate (a*b) (mul_pos ha hb) x := by
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [P.dist_sq_dilates, P.dist_sq, P.dist_dilate_center, dist_self]
  ring

theorem dilate_inv {a : ℝ} (ha : 0 < a) (x : X) :
    P.dilate a ha (P.dilate a⁻¹ (inv_pos.mpr ha) x) = x := by
  simp only [P.dilate_dilate, mul_inv_cancel₀ ha.ne', P.dilate_one]

end Metric.ConeDilations
