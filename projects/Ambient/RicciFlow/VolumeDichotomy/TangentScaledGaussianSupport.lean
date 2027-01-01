/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentProductRescaling

/-! Exact scaling of an already identified Gaussian support product. -/
noncomputable section
open MeasureTheory
open scoped NNReal ENNReal
namespace RicciFlow.VolumeDichotomy

/-- An actual Gaussian product support isometry scales to an actual support
isometry, with its exact pushed probability law. -/
theorem tangent_scaled_gaussian_support_map
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    (α : ProbabilityMeasure X) (β : ProbabilityMeasure Y)
    (e : WithLp 2 (X × ℝ) ≃ᵢ Y) (τ c : ℝ≥0) [NeZero c]
    (he : ProbabilityMeasure.map (tangentProductProbability α (tangentLineGaussian τ)) e = β) :
    ProbabilityMeasure.map
      (tangentProductProbability (ProbabilityMeasure.map α (ScaledMetric.mk (c := c)))
        (tangentLineGaussian (c ^ 2 * τ)))
      (tangentRescaledSplitIsometry c e).symm =
      ProbabilityMeasure.map β (ScaledMetric.mk (c := c)) := by
  apply ProbabilityMeasure.toMeasure_injective
  have he' := congrArg (fun p : ProbabilityMeasure Y => (p : Measure Y)) he
  have hψ : ((β : Measure Y).map (ScaledMetric.mk (c := c))).map
      (tangentRescaledSplitIsometry c e) =
      (tangentProductProbability (ProbabilityMeasure.map α (ScaledMetric.mk (c := c)))
        (tangentLineGaussian (c ^ 2 * τ)) : Measure (WithLp 2 (ScaledMetric c X × ℝ))) := by
    rw [← he', ProbabilityMeasure.toMeasure_map,
      Measure.map_map ScaledMetric.measurable_mk e.continuous.measurable,
      Measure.map_map (tangentRescaledSplitIsometry c e).continuous.measurable
        (ScaledMetric.measurable_mk.comp e.continuous.measurable)]
    have hfun : (tangentRescaledSplitIsometry c e) ∘ (ScaledMetric.mk ∘ e) =
        fun p => tangentScaledProductRealIsometry c X (ScaledMetric.mk p) := by
      funext p
      change tangentScaledProductRealIsometry c X (ScaledMetric.mk (e.symm (e p))) = _
      rw [IsometryEquiv.symm_apply_apply]
    rw [hfun]
    exact tangentScaledProductRealIsometry_map_probability c α τ
  have hh := congrArg (fun m : Measure (WithLp 2 (ScaledMetric c X × ℝ)) =>
    m.map (tangentRescaledSplitIsometry c e).symm) hψ
  rw [Measure.map_map (tangentRescaledSplitIsometry c e).symm.continuous.measurable
    (tangentRescaledSplitIsometry c e).continuous.measurable] at hh
  simpa only [ProbabilityMeasure.toMeasure_map, IsometryEquiv.symm_comp_self,
    Measure.map_id] using hh.symm

end RicciFlow.VolumeDichotomy
