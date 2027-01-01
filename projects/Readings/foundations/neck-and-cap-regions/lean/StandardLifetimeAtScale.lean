/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardTerminalBlowup

/-!
# A fixed exterior volume and the clock of a standard surgery model

Before time one, a hypothetical sequence of unbounded-curvature marks forces
the volume of a fixed-radius ball to tend to zero. The same ball contains a
fixed positive amount of volume from the controlled exterior. At physical cap
scale the scalar lower bound uses the remaining lifetime in physical time.
-/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ENNReal ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow

namespace RicciFlow.StandardLifetime

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Before one, on a common existing interval, every sequence of high marks
would give opposite volume conclusions for the same uniform physical radius. -/
theorem fixed_ball_excludes_early_blowup {T : ℝ} (hT : 0 < T) (hT1 : T < 1)
    (hlife : ENNReal.ofReal T ≤ uniformStandardLifetime)
    (S : ℕ → StandardSolution) (t : ℕ → ℝ) (x : ℕ → E3)
    (ht : ∀ i, t i ∈ Ico 0 T) (htend : Tendsto t atTop (𝓝 T)) :
    ¬Tendsto (fun i => metricScalarAt ((S i).val.metric (t i)) (x i)) atTop atTop := by
  intro hscalar
  obtain ⟨R, Q, D, v, _, _, hD, hv, hpatch⟩ :=
    standard_uniform_high_scalar_ball_volume_lower hT hT1 hlife
  have hdom (i : ℕ) : t i ∈ (S i).val.domain :=
    (mem_lifetimeInterval_carrier _ _ _).mpr ⟨(ht i).1,
      ((ENNReal.ofReal_lt_ofReal_iff hT).mpr (ht i).2).trans_le
        (hlife.trans (uniformStandardLifetime_le_lifetime (S i)))⟩
  have hzero := standard_fixed_radius_volume_tendsto_zero_of_time_tendsto
    (fun i => (S i).val) x t hdom hT hT1 htend hscalar hD
  have hpositive : ∀ᶠ i in atTop, ENNReal.ofReal v ≤
      riemannianVolumeMeasure (modelWithCornersSelf ℝ E3) E3 ((S i).val.metric (t i))
        (riemannianBallOf ((S i).val.metric (t i)) (x i) D) := by
    filter_upwards [hscalar (eventually_gt_atTop Q)] with i hi
    exact (hpatch (S i) (t i) (x i) (ht i) hi).2
  exact (not_le_of_gt (ENNReal.ofReal_pos.mpr hv)) (ge_of_tendsto hzero hpositive)

/-- The normalized time belongs to the actual maximal standard flow precisely
on the half-open physical interval from birth through its limiting lifetime. -/
theorem physical_clock_domain (S : StandardSolution) (σ h t : ℝ) (hh : 0 < h) :
    (t - σ) / h ^ 2 ∈ S.val.domain ↔ t ∈ Ico σ (σ + h ^ 2) := by
  rw [mem_lifetimeInterval_carrier, S.lifetime_eq_one, ENNReal.ofReal_lt_one]
  have hsq : 0 < h ^ 2 := sq_pos_of_pos hh
  constructor
  · rintro ⟨hlower, hupper⟩
    have ht := (div_lt_iff₀ hsq).mp hupper
    have hn := (le_div_iff₀ hsq).mp hlower
    exact ⟨sub_nonneg.mp (show 0 ≤ t - σ by simpa using hn), by linarith⟩
  · rintro ⟨hlower, hupper⟩
    exact ⟨div_nonneg (sub_nonneg.mpr hlower) hsq.le,
      (div_lt_iff₀ hsq).mpr (by linarith)⟩

/-- For every standard solution and every physical cap scale there is one
uniform lower bound in terms of physical time remaining until extinction. -/
theorem scalar_floor_in_remaining_time :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : StandardSolution) (x : E3) (σ h t : ℝ) (hh : 0 < h),
      t ∈ Ico σ (σ + h ^ 2) →
      c / (σ + h ^ 2 - t) ≤ metricScalarAt
        (scaleMetric (h ^ 2) (sq_pos_of_pos hh) (S.val.metric ((t - σ) / h ^ 2))) x := by
  obtain ⟨c, hc, hfloor⟩ := exists_standard_scalar_lower_bound
  refine ⟨c, hc, ?_⟩
  intro S x σ h t hh ht
  have hsq : 0 < h ^ 2 := sq_pos_of_pos hh
  have hd : 0 < σ + h ^ 2 - t := sub_pos.mpr ht.2
  have htime : (t - σ) / h ^ 2 ∈ Ico (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hsq.le, (div_lt_iff₀ hsq).mpr (by linarith [ht.2])⟩
  rw [metricScalarAt_scaleMetric]
  calc
    c / (σ + h ^ 2 - t) = (h ^ 2)⁻¹ * (c / (1 - (t - σ) / h ^ 2)) := by
      have hfrac : 1 - (t - σ) / h ^ 2 = (σ + h ^ 2 - t) / h ^ 2 := by
        field_simp
        ring
      rw [hfrac, div_div_eq_mul_div]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hfloor S x _ htime) (inv_nonneg.mpr hsq.le)

end RicciFlow.StandardLifetime

end
