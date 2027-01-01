/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FutureCompletion
import RicciFlow.Bamler.MetricFlow.ConjugateCofinalExtension
import RicciFlow.Topology.Order.RightLimitCofinal
import RicciFlow.MeasureTheory.Measure.SupportClosedEmbedding
/-! # Actual distinguished probabilities on a future completion -/
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.FutureCompletion
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}
/-- Extend an actual conjugate probability flow to a future completion by
first transporting through the old-slice isometries and then evolving backward. -/
noncomputable def extendConjugate (C : FutureCompletion F) (μ : F.ConjugateHeatFlow) :
    C.flow.ConjugateHeatFlow :=
  ConjugateHeatFlow.extendCofinal C.flow (subset_rightLimitClosure I)
    (fun s => exists_ge_of_mem_rightLimitClosure s.property) (C.embedding.mapConjugateHeatFlow μ)
/-- On original times the extension is exactly the transported original flow. -/
theorem extendConjugate_restrict (C : FutureCompletion F) (μ : F.ConjugateHeatFlow) :
    (C.extendConjugate μ).restrict C.flow (subset_rightLimitClosure I) =
      C.embedding.mapConjugateHeatFlow μ :=
  ConjugateHeatFlow.extendCofinal_restrict _ _ _ _
/-- Every old probability has exactly its prescribed isometric pushforward. -/
theorem extendConjugate_probability_old (C : FutureCompletion F)
    (μ : F.ConjugateHeatFlow) (s : I) :
    ((C.extendConjugate μ).probability ⟨s,subset_rightLimitClosure I s.2⟩ :
      Measure (C.flow.Slice ⟨s,subset_rightLimitClosure I s.2⟩)) =
      (μ.probability s : Measure (F.Slice s)).map (C.embedding.slice s) := by
  have h := congrArg (fun ν => ν.probability s) (C.extendConjugate_restrict μ)
  exact congrArg ProbabilityMeasure.toMeasure h |>.trans
    (C.embedding.mapConjugateHeatFlow_probability μ s)
/-- Every newly added time has full distinguished-measure support, even
when the original distinguished probabilities do not have full support. -/
theorem extendConjugate_fullSupport_new (C : FutureCompletion F)
    (μ : F.ConjugateHeatFlow) (s : rightLimitClosure I) (hs : (s : ℝ) ∉ I) :
    ((C.extendConjugate μ).probability s : Measure (C.flow.Slice s)).support = univ := by
  obtain ⟨t,ht,hst,_⟩ := mem_rightLimitClosure_iff.mp s.property 1 zero_lt_one
  have hlt : s < (⟨t,subset_rightLimitClosure I ht⟩ : rightLimitClosure I) :=
    lt_of_le_of_ne hst (fun he => hs (he ▸ ht))
  rw [(C.extendConjugate μ).support_eq_sliceSupport C.flow s _ hlt, C.fullSupport s hs]
/-- Full support of all original distinguished probabilities gives full
support at EVERY completed time, using surjectivity on each old slice. -/
theorem extendConjugate_fullSupport (C : FutureCompletion F)
    (μ : F.ConjugateHeatFlow)
    (hμ : ∀ t, (μ.probability t : Measure (F.Slice t)).support = univ)
    (s : rightLimitClosure I) :
    ((C.extendConjugate μ).probability s : Measure (C.flow.Slice s)).support = univ := by
  by_cases hs : (s : ℝ) ∈ I
  · let t : I := ⟨s,hs⟩
    change ((C.extendConjugate μ).probability ⟨t,subset_rightLimitClosure I t.2⟩ :
      Measure (C.flow.Slice ⟨t,subset_rightLimitClosure I t.2⟩)).support = univ
    let e : F.Slice t ≃ᵢ C.flow.Slice ⟨t,subset_rightLimitClosure I t.2⟩ :=
      C.embedding.slice t
    have hp : ((C.extendConjugate μ).probability ⟨t,subset_rightLimitClosure I t.2⟩ :
        Measure (C.flow.Slice ⟨t,subset_rightLimitClosure I t.2⟩)) =
      (μ.probability t : Measure (F.Slice t)).map e := C.extendConjugate_probability_old μ t
    rw [hp, Measure.support_map_of_isClosedEmbedding _ e.isometry.isClosedEmbedding, hμ]
    exact Set.image_univ_of_surjective e.surjective
  · exact C.extendConjugate_fullSupport_new μ s hs

/-- The original probability flow determines a unique conjugate flow on
the given future completion, without a full-support assumption. -/
theorem eq_extendConjugate (C : FutureCompletion F) (μ : F.ConjugateHeatFlow)
    (ν : C.flow.ConjugateHeatFlow)
    (hν : ν.restrict C.flow (subset_rightLimitClosure I) =
      C.embedding.mapConjugateHeatFlow μ) : ν = C.extendConjugate μ :=
  ConjugateHeatFlow.eq_extendCofinal _ _ _ _ ν hν
end Bamler.MetricFlow.FutureCompletion
