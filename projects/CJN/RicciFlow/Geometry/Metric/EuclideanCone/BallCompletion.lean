/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.BallCompletion
import RicciFlow.Geometry.Metric.EuclideanCone.Product

/-!+# Completion of vertex-centered cone balls

The compact link in the model cone need not itself be geodesic. Radial dilation
suffices to identify the completed open model ball with the closed model ball.
-/

noncomputable section
open Set WithLp UniformSpace

namespace Metric.EuclideanCone
variable {Z : Type*} [MetricSpace Z]

theorem dist_dilate_self (c : ℝ) (hc : 0 < c) (x : EuclideanCone Z) :
    dist (dilate c hc x) x = |c - 1| * x.radius := by
  cases x with
  | vertex => simp [radius]
  | ray r z =>
    simp only [dilate, dist_ray_ray, coneDistance_same_direction, radius]
    rw [show c * (r : ℝ) - r = (c - 1) * r by ring, abs_mul]
    rw [show |(r : ℝ)| = r from abs_of_pos r.property]

end Metric.EuclideanCone

namespace Metric.SplitCone
variable {k : ℕ} {Z : Type*} [MetricSpace Z]

theorem dist_dilate_self (c : ℝ) (hc : 0 < c) (x : SplitCone k Z) :
    dist (dilate c hc x) x = |c - 1| * dist x vertex := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
  rw [prod_dist_sq_eq_of_L2, mul_pow, dist_vertex_sq]
  have haxis : dist (c • x.fst) x.fst = |c - 1| * ‖x.fst‖ := by
    rw [dist_eq_norm, show c • x.fst - x.fst = (c - 1) • x.fst by
      rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
  change dist (c • x.fst) x.fst ^ 2 +
    dist (EuclideanCone.dilate c hc x.snd) x.snd ^ 2 = _
  rw [haxis, EuclideanCone.dist_dilate_self]
  ring

theorem closure_ball_vertex_eq_closedBall {R : ℝ} (hR : 0 < R) :
    closure (ball (vertex : SplitCone k Z) R) = closedBall vertex R := by
  apply Subset.antisymm (closure_minimal ball_subset_closedBall isClosed_closedBall)
  intro x hx
  apply mem_closure_iff.mpr
  intro ε hε
  let c : ℝ := R / (R + ε)
  have hden : 0 < R + ε := add_pos hR hε
  have hc : 0 < c := div_pos hR hden
  have hc1 : c < 1 := (div_lt_one hden).mpr (by linarith)
  have hscale : c * (R + ε) = R := div_mul_cancel₀ _ hden.ne'
  have hxR : dist x vertex ≤ R := hx
  refine ⟨dilate c hc x, ?_, ?_⟩
  · have hh : dist (dilate c hc x) vertex = c * dist x vertex := by
      simpa only [dilate_vertex] using dist_dilate c hc x (vertex : SplitCone k Z)
    rw [mem_ball, hh]
    exact (mul_le_mul_of_nonneg_left hxR hc.le).trans_lt
      (mul_lt_of_lt_one_left hR hc1)
  · rw [dist_comm, dist_dilate_self, abs_of_neg (sub_neg.mpr hc1)]
    have hmul := mul_lt_mul_of_pos_left hc1 hε
    nlinarith [mul_le_mul_of_nonneg_left hxR (sub_pos.mpr hc1).le]

/-- Vertex-centered model balls have the required compact completion even for
compact links without an additional geodesic-space hypothesis. -/
def openBallCompletionIsometry [CompactSpace Z] {R : ℝ} (hR : 0 < R) :
    Completion (ball (vertex : SplitCone k Z) R) ≃ᵢ closedBall (vertex : SplitCone k Z) R :=
  Metric.openBallCompletionIsometryOfClosure (vertex : SplitCone k Z) R
    (closure_ball_vertex_eq_closedBall hR)

end Metric.SplitCone
