/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.ModelCurvatureLimit
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.LocalPowerHausdorff

/-! Exact hyperbolic model estimates feed canonical Hausdorff dimension.
The exponential coefficient is finite at every fixed outer radius. -/

noncomputable section
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open Set MeasureTheory
open scoped ENNReal NNReal

/-- The model ratio has Euclidean power growth with a finite coefficient
depending only on the outer radius and curvature parameter. -/
theorem hyperbolicRadialVolume_ratio_le_power (d : ℕ) {q r s : ℝ}
    (hq : 0 ≤ q) (hr : 0 < r) (hrs : r ≤ s) :
    hyperbolicRadialVolume q d s / hyperbolicRadialVolume q d r ≤
      Real.exp (q * (d : ℝ) * s) * (s / r) ^ (d + 1) := by
  have hr0 := hyperbolicRadialVolume_pos (by norm_num : (0 : ℝ) ≤ 0) hr (d := d)
  have hrq := hyperbolicRadialVolume_pos hq hr (d := d)
  have hsr := hr.trans_le hrs
  have heq : (hyperbolicRadialVolume 0 d s * Real.exp (q * (d : ℝ) * s)) /
      hyperbolicRadialVolume 0 d r = Real.exp (q * (d : ℝ) * s) * (s / r) ^ (d + 1) := by
    rw [hyperbolicRadialVolume_zero, hyperbolicRadialVolume_zero, div_pow]
    have hn : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  calc
    _ ≤ (hyperbolicRadialVolume 0 d s * Real.exp (q * (d : ℝ) * s)) /
        hyperbolicRadialVolume q d r :=
      div_le_div_of_nonneg_right (hyperbolicRadialVolume_euclidean_bounds d hq hsr.le).2 hrq.le
    _ ≤ (hyperbolicRadialVolume 0 d s * Real.exp (q * (d : ℝ) * s)) /
        hyperbolicRadialVolume 0 d r := by
      apply div_le_div_of_nonneg_left
        (mul_nonneg (hyperbolicRadialVolume_pos (by norm_num : (0 : ℝ) ≤ 0) hsr).le
          (Real.exp_pos _).le) hr0
      exact (hyperbolicRadialVolume_euclidean_bounds d hq hr.le).1
    _ = _ := heq

/-- Full-support hyperbolic relative-volume comparison bounds ambient
Hausdorff dimension, including for a fixed negative Ricci lower bound. -/
theorem dimH_univ_le_of_hyperbolic_comparison
    {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    (d : ℕ) {q : ℝ} (hq : 0 ≤ q)
    (hcomp : ∀ x : X, ∀ r s : ℝ, 0 < r → r ≤ s →
      μ (Metric.closedBall x s) ≤ ENNReal.ofReal
        (hyperbolicRadialVolume q d s / hyperbolicRadialVolume q d r) *
          μ (Metric.closedBall x r)) (p : X) :
    dimH (univ : Set X) ≤ (d + 1 : ℕ) := by
  apply MeasureTheory.dimH_univ_le_of_local_power_comparison μ (d + 1)
    (fun s => (Real.exp (q * (d : ℝ) * s)).toNNReal) _ p
  intro x r s hr hrs
  refine (hcomp x r s hr hrs).trans (mul_le_mul' ?_ le_rfl)
  change _ ≤ ENNReal.ofReal (Real.exp (q * (d : ℝ) * s)) * _
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (hyperbolicRadialVolume_ratio_le_power d hq hr hrs)
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
