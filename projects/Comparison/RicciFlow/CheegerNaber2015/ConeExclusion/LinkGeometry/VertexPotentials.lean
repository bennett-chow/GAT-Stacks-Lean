/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.DistanceTests
import RicciFlow.Geometry.Metric.EuclideanCone.LocalSplitting

/-! Smooth squared distances to a cone vertex in any genuine Riemannian model chart. -/
noncomputable section
open Metric Manifold Set Filter WithLp
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.RiemannianModelChart

/-- On a metric cone, the squared distance to its vertex is smooth everywhere there
is a smooth distance chart, however far the chart is from the vertex. -/
theorem contDiffAt_sq_dist_coneVertex {n : ℕ} {X : Type*} [MetricSpace X] {p o : X}
    (C : RiemannianModelChart n p) (P : ConeDilations o) :
    ContDiffAt ℝ ∞ (fun y => dist (C.chart.symm y) o ^ 2) (C.chart p) := by
  obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.mp C.eventually_contDiffAt_sq_dist
  let t := ε / (dist p o + 1)
  have ht : 0 < t := div_pos hε (by positivity)
  have hlen : t * (dist p o + 1) = ε := div_mul_cancel₀ _ (by positivity)
  let c := 1 + t
  have hc : 0 < c := by dsimp [c]; positivity
  let a := P.dilate c hc p
  have hdist : dist a p = t * dist p o := by
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg ht.le dist_nonneg)).mp
    rw [show dist a p ^ 2 = _ from P.dist_sq c hc p p, dist_self]
    dsimp [c]
    ring
  have ha : a ∈ ball p ε := by
    rw [mem_ball, hdist]
    linarith
  have hs : ContDiffAt ℝ ∞ (fun y => dist (C.chart.symm y) a ^ 2) (C.chart p) := hB ha
  have hp : ContDiffAt ℝ ∞ (fun y => dist (C.chart.symm y) p ^ 2) (C.chart p) :=
    hB (mem_ball_self hε)
  have H : ContDiffAt ℝ ∞ (fun y => (c * dist (C.chart.symm y) p ^ 2 +
      (c ^ 2 - c) * dist p o ^ 2 - dist (C.chart.symm y) a ^ 2) / t) (C.chart p) :=
    (((contDiffAt_const.mul hp).add contDiffAt_const).sub hs).div_const _
  apply H.congr_of_eventuallyEq
  filter_upwards with y
  apply (eq_div_iff ht.ne').mpr
  have h := P.dist_sq c hc p (C.chart.symm y)
  rw [dist_comm p (C.chart.symm y), ← show a = P.dilate c hc p from rfl,
    dist_comm a (C.chart.symm y)] at h
  dsimp [c] at h ⊢
  linarith

end DifferentialGeometry.RiemannianModelChart
