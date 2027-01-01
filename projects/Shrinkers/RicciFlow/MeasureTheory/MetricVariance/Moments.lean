/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.MetricVariance.Triangle
import RicciFlow.MeasureTheory.Integral.SecondMoment
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Centered moments of metric probability measures

These lemmas expose finite centered moments, the Lipschitz root-moment function,
and its integral bound. They support variance/transport comparison and compactness.
-/

open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- The second moment about a varying center is measurable. -/
theorem measurable_metricVariance_dirac_left (μ : Measure X) [SFinite μ] :
    Measurable (fun x => metricVariance (Measure.dirac x) μ) := by
  simp only [metricVariance_dirac_left]
  exact (measurable_edist.pow_const 2).lintegral_prod_right

omit [SecondCountableTopology X] in
/-- The square-root variance between two point masses is their distance. -/
theorem metricVariance_dirac_dirac_rpow_half (x y : X) :
    metricVariance (Measure.dirac x) (Measure.dirac y) ^ (1 / (2 : ℝ)) = edist x y := by
  rw [metricVariance_dirac_dirac, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

/-- Finite self-variance gives a finite second moment about every point. -/
theorem metricVariance_dirac_left_ne_top_of_self_ne_top (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : metricVariance μ μ ≠ ∞) (x : X) :
    metricVariance (Measure.dirac x) μ ≠ ∞ := by
  have hfinite := ae_lt_top (measurable_metricVariance_dirac_left μ)
    (by simpa [metricVariance] using hμ)
  obtain ⟨y, hy⟩ := hfinite.exists
  have ht := metricVariance_rpow_half_triangle (Measure.dirac x) (Measure.dirac y) μ
  rw [metricVariance_dirac_dirac_rpow_half] at ht
  have hroot : metricVariance (Measure.dirac x) μ ^ (1 / (2 : ℝ)) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨edist_ne_top _ _,
      ENNReal.rpow_ne_top_of_nonneg (by norm_num : 0 ≤ 1 / (2 : ℝ)) hy.ne⟩) ht
  intro hx
  simp [hx] at hroot

/-- The root second moment is a real-valued 1-Lipschitz function when self-variance
is finite. Its use of `toReal` is justified by the preceding finiteness theorem. -/
theorem lipschitzWith_metricVariance_dirac_rpow_half_toReal
    (μ : Measure X) [IsProbabilityMeasure μ] (hμ : metricVariance μ μ ≠ ∞) :
    LipschitzWith 1
      (fun x => (metricVariance (Measure.dirac x) μ ^ (1 / (2 : ℝ))).toReal) := by
  apply LipschitzWith.of_le_add_mul
  intro x y
  have ht := metricVariance_rpow_half_triangle (Measure.dirac x) (Measure.dirac y) μ
  rw [metricVariance_dirac_dirac_rpow_half] at ht
  have hy := ENNReal.rpow_ne_top_of_nonneg (by norm_num : 0 ≤ 1 / (2 : ℝ))
    (metricVariance_dirac_left_ne_top_of_self_ne_top μ hμ y)
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨edist_ne_top _ _, hy⟩) ht
  rw [ENNReal.toReal_add (edist_ne_top _ _) hy] at hreal
  simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg,
    NNReal.coe_one, one_mul, add_comm] using hreal

/-- The average root second moment is bounded by the root independent-pair
second moment, with no finiteness assumption. -/
theorem lintegral_metricVariance_dirac_rpow_half_le
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (∫⁻ x, metricVariance (Measure.dirac x) μ ^ (1 / (2 : ℝ)) ∂ν) ≤
      metricVariance ν μ ^ (1 / (2 : ℝ)) := by
  have hf : Measurable (fun x => metricVariance (Measure.dirac x) μ ^ (1 / (2 : ℝ))) :=
    (measurable_metricVariance_dirac_left μ).pow_const _
  have h := lintegral_le_lintegral_sq_rpow_half ν hf.aemeasurable
  have hsq (a : ℝ≥0∞) : (a ^ (1 / (2 : ℝ))) ^ 2 = a := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have hv : (∫⁻ x, metricVariance (Measure.dirac x) μ ∂ν) = metricVariance ν μ := by
    simp only [metricVariance_dirac_left]
    rfl
  simpa only [hsq, hv] using h
end MeasureTheory
