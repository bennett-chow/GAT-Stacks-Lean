/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceDistance
/-! # Reindexing actual comparisons
Reindexing changes only the labels of the two flows. The exceptional set,
original coupling measures, radius and all ordered kernel costs remain the same.
-/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
universe u v w w'
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ}
  {C : Correspondence.{u, v} F A} {κ : Type w'} (f : κ → ι) {a b : κ}
  {μ : (F (f a)).ConjugateHeatFlow} {ν : (F (f b)).ConjugateHeatFlow} {J : Set ℝ} {r : ℝ}
/-- View a comparison through a map of flow indices, retaining its actual data. -/
noncomputable def AdmissibleComparison.reindex
    (B : C.AdmissibleComparison (f a) (f b) μ ν J r) :
    (C.reindex f).AdmissibleComparison a b μ ν J r :=
  ⟨B.positive, B.exceptional, B.measurable_exceptional, B.exceptional_subset,
    B.retained, B.defined, B.coupling, B.isCoupling, B.volume_le, B.kernel_cost_le⟩
/-- View a reindexed comparison at its actual original flow indices. -/
noncomputable def AdmissibleComparison.ofReindex
    (B : (C.reindex f).AdmissibleComparison a b μ ν J r) :
    C.AdmissibleComparison (f a) (f b) μ ν J r :=
  ⟨B.positive, B.exceptional, B.measurable_exceptional, B.exceptional_subset,
    B.retained, B.defined, B.coupling, B.isCoupling, B.volume_le, B.kernel_cost_le⟩
/-- Reindexing retains the exact exceptional set. -/
@[simp] theorem AdmissibleComparison.reindex_exceptional
    (B : C.AdmissibleComparison (f a) (f b) μ ν J r) :
    (B.reindex f).exceptional = B.exceptional := rfl
/-- Returning to the original indices retains the exact exceptional set. -/
@[simp] theorem AdmissibleComparison.ofReindex_exceptional
    (B : (C.reindex f).AdmissibleComparison a b μ ν J r) :
    (B.ofReindex f).exceptional = B.exceptional := rfl
/-- Reindexing retains the original measure at every available terminal time. -/
@[simp] theorem AdmissibleComparison.reindex_coupling
    (B : C.AdmissibleComparison (f a) (f b) μ ν J r) (t : (A \ B.exceptional : Set ℝ)) :
    (B.reindex f).coupling t = B.coupling t := rfl
/-- Returning to the original indices retains every actual coupling measure. -/
@[simp] theorem AdmissibleComparison.ofReindex_coupling
    (B : (C.reindex f).AdmissibleComparison a b μ ν J r) (t : (A \ B.exceptional : Set ℝ)) :
    (B.ofReindex f).coupling t = B.coupling t := rfl

/-- Within-correspondence distance is unchanged by reindexing the two selected flows. -/
theorem fDistanceWithin_reindex :
    (C.reindex f).fDistanceWithin a b μ ν J = C.fDistanceWithin (f a) (f b) μ ν J := by
  apply le_antisymm
  · exact le_fDistanceWithin (fun _ B => fDistanceWithin_le_of_comparison (B.reindex f))
  · exact le_fDistanceWithin (fun _ B => fDistanceWithin_le_of_comparison (B.ofReindex f))
end Bamler.MetricFlow.Correspondence
