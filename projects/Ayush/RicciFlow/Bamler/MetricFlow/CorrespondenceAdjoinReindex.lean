/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceAdjoin
import RicciFlow.Bamler.MetricFlow.ComparisonReindex
/-! # Exact old-to-new distance under reindexing before adjunction -/
open Set MeasureTheory
open scoped ENNReal
namespace Bamler.MetricFlow.Correspondence
universe u v w w'
variable {ι : Type w} {κ : Type w'} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A L J : Set ℝ}
/-- Reindexing the old flows before adjoining an actual new flow preserves
EXACTLY every selected old-to-new within-distance. Both directions transport
actual comparisons with their original exceptional sets and coupling measures. -/
theorem fDistanceWithin_adjoinFlow_reindex (C : Correspondence.{u, v} F A)
    (φ : κ → ι) (hLA : L ⊆ A) (G : MetricFlow.{u} L)
    (e : ∀ t, G.Slice t → C.Space ⟨t, hLA t.property⟩) (he : ∀ t, Isometry (e t))
    (k : κ) (μ : (F (φ k)).ConjugateHeatFlow) (ν : G.ConjugateHeatFlow) :
    ((C.reindex φ).adjoinFlow hLA G e he).fDistanceWithin (some k) none μ ν J =
      (C.adjoinFlow hLA G e he).fDistanceWithin (some (φ k)) none μ ν J := by
  apply le_antisymm
  · apply le_fDistanceWithin
    intro r B
    exact fDistanceWithin_le_of_comparison
      ⟨B.positive, B.exceptional, B.measurable_exceptional, B.exceptional_subset,
        B.retained, B.defined, B.coupling, B.isCoupling, B.volume_le, B.kernel_cost_le⟩
  · apply le_fDistanceWithin
    intro r B
    exact fDistanceWithin_le_of_comparison
      ⟨B.positive, B.exceptional, B.measurable_exceptional, B.exceptional_subset,
        B.retained, B.defined, B.coupling, B.isCoupling, B.volume_le, B.kernel_cost_le⟩
end Bamler.MetricFlow.Correspondence
