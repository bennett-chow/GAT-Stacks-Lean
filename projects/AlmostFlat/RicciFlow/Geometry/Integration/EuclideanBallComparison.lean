/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricComparison
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean

/-! # Volume comparison for coordinate balls under quadratic metric bounds -/

noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- Two local quadratic comparisons with the Euclidean metric control the ratio
of actual metric volumes of coordinate balls. No volume estimate is assumed. -/
theorem volume_ball_le_mul_volume_ball_of_metric_bounds
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) {s t Q c : ℝ}
    (hQ : 0 < Q) (hc : 0 < c) (ht : t ≤ c * s)
    (hupper : ∀ x ∈ Metric.ball (0 : E) t, ∀ v : E, G.inner x v v ≤ Q * ‖v‖^2)
    (hlower : ∀ x ∈ Metric.ball (0 : E) s, ∀ v : E, ‖v‖^2 ≤ Q * G.inner x v v) :
    riemannianVolumeMeasure 𝓘(ℝ, E) E G (Metric.ball (0 : E) t) ≤
      ENNReal.ofReal ((Q * c) ^ Module.finrank ℝ E) *
        riemannianVolumeMeasure 𝓘(ℝ, E) E G (Metric.ball (0 : E) s) := by
  have hu := Measure.le_iff.mp (volumeMeasure_restrict_le euclideanMetric G hQ
    measurableSet_ball (fun x hx v => by
      change G.inner x v v ≤ Q * inner ℝ (show E from v) (show E from v)
      rw [real_inner_self_eq_norm_sq]
      exact hupper x hx v))
    univ MeasurableSet.univ
  have hl := Measure.le_iff.mp (volumeMeasure_restrict_le G euclideanMetric hQ
    measurableSet_ball (fun x hx v => by
      change inner ℝ (show E from v) (show E from v) ≤ Q * G.inner x v v
      rw [real_inner_self_eq_norm_sq]
      exact hlower x hx v))
    univ MeasurableSet.univ
  simp only [Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul,
    riemannianVolumeMeasure_euclideanMetric] at hu hl
  have he : (volume : Measure E) (Metric.ball (0 : E) t) ≤
      ENNReal.ofReal (c ^ Module.finrank ℝ E) * volume (Metric.ball (0 : E) s) := by
    calc
      _ ≤ volume (Metric.ball (0 : E) (c * s)) := measure_mono (Metric.ball_subset_ball ht)
      _ = _ := Measure.addHaar_ball_mul_of_pos volume (0 : E) hc s
  have hconst : ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E)) *
      (ENNReal.ofReal (c ^ Module.finrank ℝ E) *
        ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E))) =
      ENNReal.ofReal ((Q * c) ^ Module.finrank ℝ E) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hc.le _),
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    congr 1
    rw [mul_left_comm, Real.mul_self_sqrt (pow_nonneg hQ.le _), mul_pow, mul_comm]
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E)) * volume (Metric.ball (0 : E) t) := hu
    _ ≤ ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E)) *
        (ENNReal.ofReal (c ^ Module.finrank ℝ E) *
          (ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E)) *
            riemannianVolumeMeasure 𝓘(ℝ, E) E G (Metric.ball (0 : E) s))) := by
      gcongr
      exact he.trans (mul_le_mul_right hl _)
    _ = _ := by
      simpa only [mul_assoc] using congrArg
        (fun c => c * riemannianVolumeMeasure 𝓘(ℝ, E) E G (Metric.ball (0 : E) s)) hconst

end DifferentialGeometry.Integral.Measure
