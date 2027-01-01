/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportRestriction
import RicciFlow.Bamler.MetricFlow.ConjugateEvolution
import RicciFlow.Bamler.MetricFlow.ClosedSliceContinuity

/-!
# Conjugate heat flows on intrinsic support

Taking intrinsic support preserves exactly the conjugate heat flows on the same
entire time domain. The equivalence uses the actual subtype inclusions on every
probability measure. At a greatest time intrinsic support is the entire slice;
no terminal full-support condition is imposed on the conjugate probability.
This differs from restricting each slice to the support of one distinguished
probability, which can shrink the terminal slice.
-/

open MeasureTheory ProbabilityTheory Set Filter

universe u

namespace Bamler.MetricFlow
namespace ConjugateHeatFlow

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- Every probability of a conjugate flow is carried by the intrinsic support
on its full time domain, including greatest times. -/
theorem ae_mem_sliceSupport (μ : F.ConjugateHeatFlow) (s : I) :
    ∀ᵐ x ∂(μ.probability s : Measure (F.Slice s)), x ∈ F.sliceSupport s := by
  by_cases h : ∃ t : I, s < t
  · obtain ⟨t, hst⟩ := h
    rw [← ConjugateHeatFlow.support_eq_sliceSupport F μ s t hst]
    exact (μ.probability s : Measure (F.Slice s)).support_mem_ae
  · rw [F.sliceSupport_eq_univ_of_greatest s (fun t => le_of_not_gt (fun hst => h ⟨t, hst⟩))]
    exact Eventually.of_forall (fun _ => mem_univ _)

private noncomputable def intrinsicSupportProbability (μ : F.ConjugateHeatFlow) (s : I) :
    ProbabilityMeasure (F.supportFlow.Slice s) :=
  ⟨(μ.probability s : Measure (F.Slice s)).comap Subtype.val,
    (F.supportFlow_measurableEmbedding s).isProbabilityMeasure_comap (by
      filter_upwards [μ.ae_mem_sliceSupport s] with x hx
      exact ⟨⟨x, hx⟩, rfl⟩)⟩

private theorem map_intrinsicSupportProbability (μ : F.ConjugateHeatFlow) (s : I) :
    (μ.intrinsicSupportProbability s : Measure (F.supportFlow.Slice s)).map Subtype.val =
      (μ.probability s : Measure (F.Slice s)) := by
  change ((μ.probability s : Measure (F.Slice s)).comap Subtype.val).map Subtype.val = _
  rw [map_comap_subtype_coe (F.isClosed_sliceSupport s).measurableSet]
  exact Measure.restrict_eq_self_of_ae_mem (μ.ae_mem_sliceSupport s)

/-- Lift an actual conjugate heat flow to the intrinsic support, retaining its
whole time domain and all of its original probability measures under inclusion. -/
noncomputable def toIntrinsicSupport (μ : F.ConjugateHeatFlow) :
    F.supportFlow.ConjugateHeatFlow where
  probability := μ.intrinsicSupportProbability
  reproduction s t hst :=
    (F.supportFlow_measurableEmbedding s).map_injective
      ((μ.map_intrinsicSupportProbability s).trans ((μ.reproduction s t hst).trans
        ((congrArg (F.kernel s t hst ∘ₘ ·) (μ.map_intrinsicSupportProbability t)).symm.trans
          (F.supportFlow_map_comp s t hst _).symm)))

/-- Inclusion realizes the original probability at every time. -/
theorem toIntrinsicSupport_map_probability (μ : F.ConjugateHeatFlow) (t : I) :
    (μ.toIntrinsicSupport.probability t : Measure (F.supportFlow.Slice t)).map Subtype.val =
      (μ.probability t : Measure (F.Slice t)) :=
  μ.map_intrinsicSupportProbability t

/-- Push a conjugate heat flow on intrinsic support into the ambient flow using
the actual inclusions. Surjectivity of these inclusions is not required. -/
noncomputable def fromIntrinsicSupport (ν : F.supportFlow.ConjugateHeatFlow) :
    F.ConjugateHeatFlow :=
  F.restrictClosedSlicesMapConjugateHeatFlow F.sliceSupport F.isClosed_sliceSupport
    (fun _ => Subset.rfl) Subset.rfl ν

/-- Pushing to the ambient flow has the prescribed pointwise measure map. -/
theorem fromIntrinsicSupport_probability (ν : F.supportFlow.ConjugateHeatFlow) (t : I) :
    ν.fromIntrinsicSupport.probability t = (ν.probability t).map Subtype.val := rfl

/-- Lifting and then including recovers the original conjugate heat flow. -/
theorem fromIntrinsicSupport_toIntrinsicSupport (μ : F.ConjugateHeatFlow) :
    μ.toIntrinsicSupport.fromIntrinsicSupport = μ := by
  apply ConjugateHeatFlow.ext F
  intro t
  exact Subtype.ext (μ.toIntrinsicSupport_map_probability t)

/-- Including and then lifting recovers the original conjugate heat flow on
intrinsic support. Faithfulness comes from the actual measurable inclusion. -/
theorem toIntrinsicSupport_fromIntrinsicSupport (ν : F.supportFlow.ConjugateHeatFlow) :
    ν.fromIntrinsicSupport.toIntrinsicSupport = ν := by
  apply ConjugateHeatFlow.ext F.supportFlow
  intro t
  apply Subtype.ext
  apply (F.supportFlow_measurableEmbedding t).map_injective
  exact ν.fromIntrinsicSupport.toIntrinsicSupport_map_probability t

/-- The lift preserves extended pairwise variance exactly, including infinite
variance; it adds no moment assumption. -/
theorem toIntrinsicSupport_metricVariance (μ ν : F.ConjugateHeatFlow) (t : I) :
    metricVariance (μ.toIntrinsicSupport.probability t).toMeasure
      (ν.toIntrinsicSupport.probability t).toMeasure =
        metricVariance (μ.probability t).toMeasure (ν.probability t).toMeasure :=
  (metricVariance_map_isometry (μ.toIntrinsicSupport.probability t).toMeasure
    (ν.toIntrinsicSupport.probability t).toMeasure (F.supportFlow_isometry t)).symm.trans
      (congrArg₂ metricVariance (μ.toIntrinsicSupport_map_probability t)
        (ν.toIntrinsicSupport_map_probability t))

/-- The lift preserves the actual extended mean distance used in the time
continuity criterion, without converting infinite distances to real numbers. -/
theorem toIntrinsicSupport_metricMeanDistance (μ ν : F.ConjugateHeatFlow) (t : I) :
    metricMeanDistance (μ.toIntrinsicSupport.probability t).toMeasure
      (ν.toIntrinsicSupport.probability t).toMeasure =
        metricMeanDistance (μ.probability t).toMeasure (ν.probability t).toMeasure :=
  (metricMeanDistance_map_isometry (μ.toIntrinsicSupport.probability t).toMeasure
    (ν.toIntrinsicSupport.probability t).toMeasure (F.supportFlow_isometry t)).symm.trans
      (congrArg₂ metricMeanDistance (μ.toIntrinsicSupport_map_probability t)
        (ν.toIntrinsicSupport_map_probability t))

end ConjugateHeatFlow

/-- Intrinsic-support restriction preserves exactly all conjugate heat flows on
the same time domain, via the actual inclusion of every spatial slice. -/
noncomputable def conjugateHeatFlowSupportEquiv {I : Set ℝ} (F : MetricFlow.{u} I) :
    F.ConjugateHeatFlow ≃ F.supportFlow.ConjugateHeatFlow where
  toFun := ConjugateHeatFlow.toIntrinsicSupport
  invFun := ConjugateHeatFlow.fromIntrinsicSupport
  left_inv := ConjugateHeatFlow.fromIntrinsicSupport_toIntrinsicSupport
  right_inv := ConjugateHeatFlow.toIntrinsicSupport_fromIntrinsicSupport

end Bamler.MetricFlow
