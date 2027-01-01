/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryShadowCoarea

/-! # Outer-measure control of the actual bad-segment set -/

noncomputable section
open Set Metric MeasureTheory AffineMap
namespace RicciFlow.VolumeDichotomy.Closing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Endpoints of bounded-length segments which hit after parameter `2η`.
No measurability of this projected existential set is assumed. -/
def lateSegmentShadow (p : E) (L η : ℝ) (S : Set E) : Set E :=
  {q | dist p q ≤ L ∧ ∃ t ∈ Icc (2 * η) 1, lineMap p q t ∈ S}

/-- A genuine tube-volume bound controls the outer measure of the bad-segment
set by occupation, Tonelli, and Markov. Every measure is ordinary spatial Haar
volume or one-dimensional parameter length. -/
theorem lateSegmentShadow_measure_le_tube
    (μ : Measure E) [μ.IsAddHaarMeasure] (p : E) {L η r : ℝ}
    (hL : 0 ≤ L) (hη : 0 < η) (hr : 0 < r)
    (step : r / (L + 1) ≤ η) (S : Set E) :
    μ (lateSegmentShadow p L η S) ≤
      (ENNReal.ofReal ((η ^ Module.finrank ℝ E)⁻¹) * μ (thickening r S)) /
        ENNReal.ofReal (r / (L + 1)) := by
  have hp : 0 < r / (L + 1) := div_pos hr (by linarith)
  have inclusion : lateSegmentShadow p L η S ⊆
      {q | ENNReal.ofReal (r / (L + 1)) ≤ radialTubeOccupation p η r S q} := by
    rintro q ⟨length, t, ht, hit⟩
    exact radialTubeOccupation_hit_lower_bound p q hL length hr step ht hit
  have productBound : ENNReal.ofReal (r / (L + 1)) *
      μ (lateSegmentShadow p L η S) ≤
        ENNReal.ofReal ((η ^ Module.finrank ℝ E)⁻¹) * μ (thickening r S) := by
    calc
      _ ≤ ENNReal.ofReal (r / (L + 1)) *
          μ {q | ENNReal.ofReal (r / (L + 1)) ≤ radialTubeOccupation p η r S q} :=
        mul_le_mul_right (measure_mono inclusion) _
      _ ≤ ∫⁻ q, radialTubeOccupation p η r S q ∂μ :=
        mul_meas_ge_le_lintegral (radialTubeOccupation_measurable p η r S) _
      _ ≤ _ := lintegral_radialTubeOccupation_le μ p hη r S
  apply (ENNReal.le_div_iff_mul_le
    (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr hp)))
    (Or.inl ENNReal.ofReal_ne_top)).2
  simpa only [mul_comm] using productBound

end RicciFlow.VolumeDichotomy.Closing
