/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairIntrinsicSelf
import Mathlib.Topology.MetricSpace.Gluing
/-! # An actual full-domain binary correspondence for arbitrary pairs -/
open Set Function TopologicalSpace MeasureTheory Filter
open scoped ENNReal Topology
open Set
namespace Bamler.MetricFlowPair
universe u
variable {A : Set ℝ}
/-- Embed two arbitrary actual metric flow pairs in the disjoint sum of
their actual diagonal ambients, on ALL their own actual time domains. No finite
intrinsic distance, common actual domain or comparison is required. -/
noncomputable def BinaryCorrespondence.disjoint (P Q : MetricFlowPair.{u} A) :
    BinaryCorrespondence.{u, u} P Q where
  Space t := (BinaryCorrespondence.refl P).Space t ⊕ (BinaryCorrespondence.refl Q).Space t
  metric _ := Metric.metricSpaceSum
  times b := if b then Q.times else P.times
  subset_domain b := by cases b <;> exact subset_rfl
  subset_ambient b := by
    cases b with
    | false => exact P.subset
    | true => exact Q.subset
  embedding b := by
    cases b with
    | false => exact fun t => Sum.inl ∘ (BinaryCorrespondence.refl P).embedding false t
    | true => exact fun t => Sum.inr ∘ (BinaryCorrespondence.refl Q).embedding true t
  isometry_embedding b := by
    cases b with
    | false =>
      intro t
      let : MetricSpace ((BinaryCorrespondence.refl P).Space ⟨t, P.subset t.property⟩ ⊕
          (BinaryCorrespondence.refl Q).Space ⟨t, P.subset t.property⟩) := Metric.metricSpaceSum
      exact (Metric.isometry_inl
        (X := (BinaryCorrespondence.refl P).Space ⟨t, P.subset t.property⟩)
        (Y := (BinaryCorrespondence.refl Q).Space ⟨t, P.subset t.property⟩)).comp
        ((BinaryCorrespondence.refl P).isometry_embedding false t)
    | true =>
      intro t
      let : MetricSpace ((BinaryCorrespondence.refl P).Space ⟨t, Q.subset t.property⟩ ⊕
          (BinaryCorrespondence.refl Q).Space ⟨t, Q.subset t.property⟩) := Metric.metricSpaceSum
      exact (Metric.isometry_inr
        (X := (BinaryCorrespondence.refl P).Space ⟨t, Q.subset t.property⟩)
        (Y := (BinaryCorrespondence.refl Q).Space ⟨t, Q.subset t.property⟩)).comp
        ((BinaryCorrespondence.refl Q).isometry_embedding true t)
end Bamler.MetricFlowPair
