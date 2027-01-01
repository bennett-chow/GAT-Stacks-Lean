/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportFutureCompletion
import RicciFlow.Bamler.MetricFlow.SupportConjugateEquivalence
import RicciFlow.Bamler.MetricFlow.ConjugateFutureCompletion

/-!
# Commuting support restriction with extension of conjugate heat flows

The probabilities obtained by first extending to the supplied future completion
and then restricting to intrinsic support agree with those obtained in the
opposite order. The result uses the actual original embeddings and the existing
unique cofinal extension, not an independently chosen probability flow.
-/

open MeasureTheory ProbabilityTheory Set

universe u

namespace Bamler.MetricFlow.FutureCompletion

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- For the arbitrary-time support-completion adapter, lifting and extending an
actual conjugate heat flow commute on the entire completed domain. -/
theorem toIntrinsicSupport_extendConjugate (C : FutureCompletion F)
    (hE : ∀ t : rightLimitClosure I, (t : ℝ) ∉ I →
      (∀ T : I, (t : ℝ) < T → IsEmpty (F.Slice T)) → IsEmpty (C.flow.Slice t))
    (μ : F.ConjugateHeatFlow) :
    (C.extendConjugate μ).toIntrinsicSupport =
      (C.supportFlowOfEmptyNewSlices hE).extendConjugate μ.toIntrinsicSupport := by
  apply (C.supportFlowOfEmptyNewSlices hE).eq_extendConjugate μ.toIntrinsicSupport
  apply ConjugateHeatFlow.ext
  intro t
  apply Subtype.ext
  apply (C.flow.supportFlow_measurableEmbedding
    ⟨t, subset_rightLimitClosure I t.property⟩).map_injective
  change ((C.extendConjugate μ).toIntrinsicSupport.probability
      ⟨t, subset_rightLimitClosure I t.property⟩).toMeasure.map Subtype.val =
    (((μ.toIntrinsicSupport.probability t).toMeasure.map
      ((C.supportFlowOfEmptyNewSlices hE).embedding.slice t)).map Subtype.val)
  rw [(C.extendConjugate μ).toIntrinsicSupport_map_probability,
    C.extendConjugate_probability_old]
  have hm := Measure.map_map
    (C.flow.supportFlow_measurableEmbedding
      ⟨t, subset_rightLimitClosure I t.property⟩).measurable
    ((C.supportFlowOfEmptyNewSlices hE).embedding.slice t).continuous.measurable
    (μ := (μ.toIntrinsicSupport.probability t).toMeasure)
  apply Eq.trans ?_ hm.symm
  change (μ.probability t).toMeasure.map (C.embedding.slice t) =
    (μ.toIntrinsicSupport.probability t).toMeasure.map
      ((C.embedding.slice t) ∘ Subtype.val)
  exact (congrArg (fun η : Measure (F.Slice t) => η.map (C.embedding.slice t))
    (μ.toIntrinsicSupport_map_probability t)).symm.trans
      (Measure.map_map (C.embedding.slice t).continuous.measurable
        (F.supportFlow_measurableEmbedding t).measurable)

end Bamler.MetricFlow.FutureCompletion
