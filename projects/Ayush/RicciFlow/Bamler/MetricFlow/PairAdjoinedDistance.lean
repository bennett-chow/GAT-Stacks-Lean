/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceAdjoin
import RicciFlow.Bamler.MetricFlow.PairIntrinsicDistance
/-! # Intrinsic distance bounded by an actual adjoined correspondence -/
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology
namespace Bamler.MetricFlowPair
universe u v w
variable {ι : Type w} {A J : Set ℝ} (P : ι → MetricFlowPair.{u} A)

private def binaryWithAdjoined
    (C : MetricFlow.Correspondence.{u, v} (fun i => (P i).flow) A)
    (Q : MetricFlowPair.{u} A)
    (e : ∀ t, Q.flow.Slice t → C.Space ⟨t, Q.subset t.property⟩)
    (he : ∀ t, Isometry (e t)) (i : ι) : BinaryCorrespondence.{u, v} (P i) Q where
  Space := C.Space
  metric := C.metric
  times b := if b then Q.times else C.times i
  subset_domain b := by
    cases b with
    | false => exact C.subset_domain i
    | true => exact subset_rfl
  subset_ambient b := by
    cases b with
    | false => exact C.subset_ambient i
    | true => exact Q.subset
  embedding b := by
    cases b with
    | false => exact C.embedding i
    | true => exact e
  isometry_embedding b := by
    cases b with
    | false => exact C.isometry_embedding i
    | true => exact he

/-- Intrinsic distance from any old pair to an actual adjoined pair is bounded
by its within-correspondence distance. No uniform fully-defined premise is
needed: actual comparisons supply the required retained-time embeddings. -/
theorem fDistance_le_adjoinFlow_within
    (C : MetricFlow.Correspondence.{u, v} (fun i => (P i).flow) A)
    (Q : MetricFlowPair.{u} A)
    (e : ∀ t, Q.flow.Slice t → C.Space ⟨t, Q.subset t.property⟩)
    (he : ∀ t, Isometry (e t)) (i : ι) :
    fDistance (P i) Q J ≤ (C.adjoinFlow Q.subset Q.flow e he).fDistanceWithin
      (some i) none (P i).conjugate Q.conjugate J := by
  apply MetricFlow.Correspondence.le_fDistanceWithin
  intro r B
  exact fDistance_le_of_comparison (P i) Q J (binaryWithAdjoined P C Q e he i)
    ⟨B.positive, B.exceptional, B.measurable_exceptional, B.exceptional_subset,
      B.retained, B.defined, B.coupling, B.isCoupling, B.volume_le, B.kernel_cost_le⟩
end Bamler.MetricFlowPair
