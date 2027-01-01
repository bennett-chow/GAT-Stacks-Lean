/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.PointSelection
import Mathlib.Topology.Algebra.Order.Field

/-!
# Preserving growth ratios under bounded point displacement

Increasing a positive scale and moving a center by a bounded distance preserve
vanishing distance-squared-to-scale ratios. This is the scalar estimate needed
when selecting CFSZ blowup points from a superquadratic curvature sequence.
-/

open Filter
open scoped Topology
namespace Metric
/-- A bounded change of center and an increased positive scale preserve a
vanishing distance-squared-to-scale ratio. -/
theorem tendsto_distance_sq_div_of_bounded_displacement
    {X : Type*} [PseudoMetricSpace X] (o : X) (p q : ℕ → X)
    (P Q : ℕ → ℝ) (hP : ∀ i, 0 < P i) (hPQ : ∀ i, P i ≤ Q i)
    {a : ℝ} (ha : 0 ≤ a) (hmove : ∀ i, dist (p i) (q i) ≤ a)
    (hbase : Tendsto (fun i => (dist o (q i) + 1) ^ 2 / P i) atTop (𝓝 0)) :
    Tendsto (fun i => (dist o (p i) + 1) ^ 2 / Q i) atTop (𝓝 0) := by
  have hupper (i : ℕ) : (dist o (p i) + 1) ^ 2 / Q i ≤
      (a + 1) ^ 2 * ((dist o (q i) + 1) ^ 2 / P i) := by
    have hd := dist_triangle o (q i) (p i)
    rw [dist_comm (q i) (p i)] at hd
    have hdq := dist_nonneg (x := o) (y := q i)
    have hdp := dist_nonneg (x := o) (y := p i)
    have hlin : dist o (p i) + 1 ≤ (a + 1) * (dist o (q i) + 1) := by
      nlinarith [hmove i]
    have hsq : (dist o (p i) + 1) ^ 2 ≤
        (a + 1) ^ 2 * (dist o (q i) + 1) ^ 2 := by
      nlinarith [sq_nonneg ((a + 1) * (dist o (q i) + 1) - (dist o (p i) + 1))]
    calc
      _ ≤ (dist o (p i) + 1) ^ 2 / P i :=
        div_le_div_of_nonneg_left (sq_nonneg _) (hP i) (hPQ i)
      _ ≤ ((a + 1) ^ 2 * (dist o (q i) + 1) ^ 2) / P i :=
        div_le_div_of_nonneg_right hsq (hP i).le
      _ = _ := by ring
  apply squeeze_zero (fun i => div_nonneg (sq_nonneg _) ((hP i).trans_le (hPQ i)).le) hupper
  simpa only [mul_zero] using hbase.const_mul ((a + 1) ^ 2)
end Metric
