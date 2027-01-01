/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.FullSupportProbability
import RicciFlow.MeasureTheory.MetricVariance.Moments
/-! # Full-support finite-variance probability witnesses -/
open Set TopologicalSpace
open scoped ENNReal
namespace MeasureTheory
/-- A nonempty separable metric space carries a full-support probability with finite variance. -/
theorem exists_probabilityMeasure_fullSupport_finiteVariance
    (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SeparableSpace X] [Nonempty X] :
    ∃ μ : ProbabilityMeasure X, (μ : Measure X).IsOpenPosMeasure ∧
      metricVariance (μ : Measure X) μ ≠ ∞ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨μ, hμsupport, hμmoment⟩ :=
    exists_probabilityMeasure_fullSupport_lintegral_lt_top
      (fun x : X => edist x₀ x ^ 2) (by fun_prop)
      (fun x => ENNReal.pow_ne_top (edist_ne_top _ _))
  refine ⟨μ, hμsupport, ?_⟩
  have hmoment : metricVariance (Measure.dirac x₀) (μ : Measure X) ≠ ∞ := by
    rw [metricVariance_dirac_left]
    exact hμmoment.ne
  have hroot := metricVariance_rpow_half_triangle
    (μ : Measure X) (Measure.dirac x₀) (μ : Measure X)
  rw [metricVariance_comm (μ : Measure X) (Measure.dirac x₀)] at hroot
  have hfinite : metricVariance (μ : Measure X) μ ^ (1 / (2 : ℝ)) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.rpow_ne_top_of_nonneg (by norm_num) hmoment,
       ENNReal.rpow_ne_top_of_nonneg (by norm_num) hmoment⟩) hroot
  intro htop
  simp [htop] at hfinite
end MeasureTheory
