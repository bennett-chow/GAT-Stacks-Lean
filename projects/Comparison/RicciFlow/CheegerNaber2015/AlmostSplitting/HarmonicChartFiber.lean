/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.MetricChartFiber
import RicciFlow.CheegerNaber2015.HarmonicRadius.MiddleBall
import DifferentialGeometry.Geometry.Metric.Distance.Topology

/-!
# Ambient metric charts for exact fiber lifting from harmonic radius

The outer and inner coordinate radii are r and r/2, the covered ambient
radius is rm/2, and the single Lipschitz constant is max(L,4/m).
-/

noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.HarmonicRadius

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [RegularSpace M] [PreconnectedSpace M]
    {g : SmoothRiemannianMetric (𝓡 n) M} {x : M} {φ : OpenPartialHomeomorph (Coordinates n) M}
    {r m L : ℝ}

/-- A uniformly elliptic harmonic chart of arbitrary positive radius supplies
both ambient distance inequalities and covers the ambient ball of radius rm/2. -/
theorem IsChart.admitsEuclideanMetricChart (h : IsChart g x r φ)
    (hE : IsUniformlyEllipticOn g φ (ball 0 r) m L) :
    letI := g.toPseudoMetricSpace
    Metric.AdmitsEuclideanMetricChart n x (r / 2) r (r / 2 * m)
      (Real.toNNReal (max L (4 / m))) := by
  let := g.toPseudoMetricSpace
  let C := Real.toNNReal (max L (4 / m))
  have hC : (C : ℝ) = max L (4 / m) := Real.coe_toNNReal _ (hE.upper_nonneg.trans (le_max_left ..))
  have hr := h.radius_pos
  have hm := hE.lower_pos
  refine ⟨φ, h.center, LipschitzOnWith.of_dist_le_mul ?_, ?_, ?_⟩
  · intro z hz w hw
    have he := h.edist_map_le hE hz hw
    change edist (φ z) (φ w) ≤ ENNReal.ofReal L * edist z w at he
    have hd := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (edist_ne_top z w)) he
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hE.upper_nonneg, ← dist_edist, ← dist_edist] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right (show L ≤ C by rw [hC]; exact le_max_left ..)
      dist_nonneg)
  · intro z hz w hw
    have hz' := mem_closedBall_zero_iff.mp hz
    have hw' := mem_closedBall_zero_iff.mp hw
    have hwS := h.source_subset (mem_ball_zero_iff.mpr (by linarith : ‖w‖ < r))
    by_cases hzw : dist (φ z) (φ w) < r / 4 * m
    · have he := (h.mem_image_and_edist_symm_of_edist_lt hE z (show 0 < r / 4 by positivity)
        (by linarith) (edist_lt_ofReal.mpr hzw)).2
      rw [φ.left_inv hwS, edist_comm w z] at he
      change edist z w ≤ ENNReal.ofReal m⁻¹ * edist (φ z) (φ w) at he
      have hd := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (edist_ne_top (φ z) (φ w))) he
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hm.le),
        ← dist_edist, ← dist_edist] at hd
      apply hd.trans (mul_le_mul_of_nonneg_right _ dist_nonneg)
      change m⁻¹ ≤ (C : ℝ)
      rw [hC]
      apply (le_max_right L (4 / m)).trans'
      rw [← one_div]
      exact div_le_div_of_nonneg_right (by norm_num) hm.le
    · have hd : dist z w ≤ r := by
        rw [dist_eq_norm]
        exact (norm_sub_le z w).trans (by linarith)
      have hrD : r ≤ 4 / m * dist (φ z) (φ w) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm]
        linarith [le_of_not_gt hzw]
      exact hd.trans (hrD.trans (mul_le_mul_of_nonneg_right
        (show 4 / m ≤ C by rw [hC]; exact le_max_right ..) dist_nonneg))
  · intro y hy
    have he : riemannianEDistOf g (φ 0) y < ENNReal.ofReal (r / 2 * m) := by
      rw [h.center]
      change edist x y < ENNReal.ofReal _
      rw [edist_comm, edist_lt_ofReal]
      exact hy
    exact image_mono ball_subset_closedBall
      (h.mem_image_and_edist_symm_of_edist_lt hE 0 (show 0 < r / 2 by positivity)
        (by rw [norm_zero, zero_add]; linarith) he).1

/-- In dimensions below 1000 the printed harmonic radius, strictly exceeding
r, gives the uniform metric-chart data with constants depending only on n and r. -/
theorem admitsEuclideanMetricChart_of_lt_harmonicRadius (hn : n < 1000) (hr : 0 < r)
    (h : ENNReal.ofReal r < harmonicRadius g x) :
    let m := Real.sqrt (1 - (n : ℝ) / 1000)
    let L := Real.sqrt (1 + (n : ℝ) / 1000)
    letI := g.toPseudoMetricSpace
    Metric.AdmitsEuclideanMetricChart n x (r / 2) r (r / 2 * m)
      (Real.toNNReal (max L (4 / m))) := by
  obtain ⟨φ, hφ⟩ := hasChart_of_lt_harmonicRadius hr h
  exact hφ.admitsEuclideanMetricChart (hφ.elliptic_of_dim_lt hn)

end DifferentialGeometry.HarmonicRadius
