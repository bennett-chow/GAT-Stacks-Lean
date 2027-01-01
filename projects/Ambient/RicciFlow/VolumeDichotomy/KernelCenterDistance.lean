/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.KernelBufferMoments
import RicciFlow.VolumeDichotomy.HeatScalar

/-! # Recovering centers from positive kernel mass

This proves the metric/probability content of `eq:center-distance` in
`VolumeDichotomy02.tex`. The first-moment integral is the transport cost from
the point mass; no separate Wasserstein infrastructure is introduced here.
-/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- Positive mass in a ball and a second moment about the heat center bound
the distance between that center and the ball center. -/
theorem kernel_center_distance_le
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (x z : X) {r b V : ℝ}
    (hb : 0 < b) (hmass : b ≤ μ.real (ball x r))
    (hi : Integrable (fun y => (dist z y) ^ 2) μ)
    (hV : (∫ y, (dist z y) ^ 2 ∂μ) ≤ V) :
    dist x z ≤ r + Real.sqrt (V / b) := by
  by_cases hnear : dist x z ≤ r
  · exact hnear.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hpos : 0 < dist x z - r := sub_pos.mpr (lt_of_not_ge hnear)
  have hpoint (y : X) (hy : y ∈ ball x r) : (dist x z - r) ^ 2 ≤ (dist z y) ^ 2 := by
    have htri := dist_triangle x y z
    have hxy : dist x y < r := by simpa only [mem_ball, dist_comm] using hy
    have hlow : dist x z - r ≤ dist z y := by rw [dist_comm z y]; linarith
    nlinarith [(dist_nonneg : 0 ≤ dist z y)]
  have hlocal : (dist x z - r) ^ 2 * μ.real (ball x r) ≤ V := by
    calc
      _ = ∫ _y in ball x r, (dist x z - r) ^ 2 ∂μ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ y in ball x r, (dist z y) ^ 2 ∂μ :=
        setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn
          measurableSet_ball hpoint
      _ ≤ ∫ y, (dist z y) ^ 2 ∂μ :=
        setIntegral_le_integral hi (Eventually.of_forall (fun y => sq_nonneg _))
      _ ≤ V := hV
  have hmass' := mul_le_mul_of_nonneg_left hmass (sq_nonneg (dist x z - r))
  have hsq : (dist x z - r) ^ 2 ≤ V / b :=
    (le_div_iff₀ hb).mpr (hmass'.trans hlocal)
  have hVpos : 0 ≤ V := (integral_nonneg (fun y => sq_nonneg _)).trans hV
  nlinarith [Real.sq_sqrt (div_nonneg hVpos hb.le), Real.sqrt_nonneg (V / b)]

/-- The same data bound the actual first transport moment from the original
center, giving the second inequality of `eq:center-distance` in integral form. -/
theorem kernel_center_first_transport_moment_le
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (x z : X) {r b V : ℝ}
    (hb : 0 < b) (hmass : b ≤ μ.real (ball x r))
    (hi : Integrable (fun y => (dist z y) ^ 2) μ)
    (hV : (∫ y, (dist z y) ^ 2 ∂μ) ≤ V) :
    (∫ y, dist x y ∂μ) ≤ r + Real.sqrt (V / b) + Real.sqrt V := by
  have hz : Integrable (fun y => dist z y) μ := by
    apply ((integrable_const (1 : ℝ)).add hi).mono'
      ((continuous_const.dist continuous_id).aestronglyMeasurable)
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
    change dist z y ≤ 1 + (dist z y) ^ 2
    nlinarith [sq_nonneg (dist z y - 1)]
  have hx : Integrable (fun y => dist x y) μ := by
    apply ((integrable_const (dist x z)).add hz).mono'
      ((continuous_const.dist continuous_id).aestronglyMeasurable)
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
    change dist x y ≤ dist x z + dist z y
    exact dist_triangle x z y
  have hsqrt := probability_integral_abs_le_sqrt μ (fun y => dist z y) hz hi hV
  simp only [abs_of_nonneg dist_nonneg] at hsqrt
  have htriangle := integral_mono hx ((integrable_const (dist x z)).add hz)
    (fun y => dist_triangle x z y)
  change (∫ y, dist x y ∂μ) ≤ ∫ y, dist x z + dist z y ∂μ at htriangle
  rw [integral_add (integrable_const _) hz] at htriangle
  simp only [integral_const, probReal_univ, one_smul] at htriangle
  linarith [kernel_center_distance_le μ x z hb hmass hi hV]

end RicciFlow.VolumeDichotomy
