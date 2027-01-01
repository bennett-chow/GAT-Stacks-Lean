/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.MetricVariance.Moments

/-!
# Concentration and distances from second-moment bounds
-/

open Set Filter Metric
open scoped ENNReal
universe u

namespace MeasureTheory
/-- The distance between two centers is bounded by the sum of their root second moments,
with infinite bounds allowed. -/
theorem edist_le_of_metricVariance_dirac_le {X : Type u} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [IsProbabilityMeasure μ]
    {z w : X} {C D : ℝ≥0∞}
    (hz : metricVariance (Measure.dirac z) μ ≤ C)
    (hw : metricVariance (Measure.dirac w) μ ≤ D) :
    edist z w ≤ C ^ (1 / (2 : ℝ)) + D ^ (1 / (2 : ℝ)) := by
  have h := metricVariance_rpow_half_triangle (Measure.dirac z) μ (Measure.dirac w)
  rw [metricVariance_dirac_dirac_rpow_half, metricVariance_comm μ (Measure.dirac w)] at h
  exact h.trans (add_le_add (ENNReal.rpow_le_rpow hz (by norm_num))
    (ENNReal.rpow_le_rpow hw (by norm_num)))
/-- Real distance between two centers is bounded by the sum of the square roots of
nonnegative second-moment bounds. -/
theorem dist_le_of_metricVariance_dirac_le {X : Type u} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [IsProbabilityMeasure μ]
    {z w : X} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hz : metricVariance (Measure.dirac z) μ ≤ ENNReal.ofReal C)
    (hw : metricVariance (Measure.dirac w) μ ≤ ENNReal.ofReal D) :
    dist z w ≤ Real.sqrt C + Real.sqrt D := by
  have h := edist_le_of_metricVariance_dirac_le μ hz hw
  rw [ENNReal.ofReal_rpow_of_nonneg hC (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg hD (by norm_num),
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), edist_dist] at h
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp h

/-- A probability has zero second moment about a point exactly when it is the point mass
there. -/
theorem metricVariance_dirac_eq_zero_iff {X : Type u} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (z : X) :
    metricVariance (Measure.dirac z) μ = 0 ↔ μ = Measure.dirac z := by
  constructor
  · intro h
    rw [metricVariance_dirac_left] at h
    have hae : (fun y : X => y) =ᵐ[μ] (fun _ => z) := by
      filter_upwards [(lintegral_eq_zero_iff (by fun_prop)).mp h] with y hy
      exact (edist_eq_zero.mp (sq_eq_zero_iff.mp hy)).symm
    simpa using Measure.map_congr hae
  · rintro rfl
    simp
/-- A positive centered second-moment bound gives the open-ball estimate at radius
sqrt(A * C). The positivity of C is essential. -/
theorem one_sub_inv_le_measure_ball_of_metricVariance_le
    {X : Type u} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (z : X)
    {C A : ℝ} (hC : 0 < C) (hA : 0 < A)
    (hv : metricVariance (Measure.dirac z) μ ≤ ENNReal.ofReal C) :
    1 - (ENNReal.ofReal A)⁻¹ ≤ μ (ball z (Real.sqrt (A * C))) := by
  apply one_sub_le_measure_ball_of_metricVariance_le μ z
    (Real.sqrt_pos.mpr (mul_pos hA hC))
  calc
    metricVariance (Measure.dirac z) μ ≤ ENNReal.ofReal C := hv
    _ = (ENNReal.ofReal A)⁻¹ * ENNReal.ofReal (Real.sqrt (A * C)) ^ 2 := by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (mul_pos hA hC).le,
        ENNReal.ofReal_mul hA.le, ← mul_assoc,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hA).ne' ENNReal.ofReal_ne_top, one_mul]
/-- The closed-ball estimate at radius sqrt(A * C) remains valid when the second-moment bound
is zero. -/
theorem one_sub_inv_le_measure_closedBall_of_metricVariance_le
    {X : Type u} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (z : X)
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 < A)
    (hv : metricVariance (Measure.dirac z) μ ≤ ENNReal.ofReal C) :
    1 - (ENNReal.ofReal A)⁻¹ ≤ μ (closedBall z (Real.sqrt (A * C))) := by
  rcases hC.eq_or_lt with hzero | hpos
  · have hz : metricVariance (Measure.dirac z) μ = 0 := by
      refine le_antisymm ?_ (show (0 : ℝ≥0∞) ≤
        metricVariance (Measure.dirac z) μ from bot_le)
      simpa only [← hzero, ENNReal.ofReal_zero] using hv
    rw [(metricVariance_dirac_eq_zero_iff μ z).mp hz]
    change _ ≤ Measure.dirac z (closedBall z (Real.sqrt (A * C)))
    rw [Measure.dirac_apply_of_mem (mem_closedBall_self (Real.sqrt_nonneg _))]
    exact tsub_le_self
  · exact (one_sub_inv_le_measure_ball_of_metricVariance_le μ z hpos hA hv).trans
      (measure_mono ball_subset_closedBall)

end MeasureTheory
