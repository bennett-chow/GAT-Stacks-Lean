/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceDistance
/-! # Actual comparison restriction to a conull ambient time set -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
universe u v w
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)}
  {A B J : Set ℝ} {C : Correspondence.{u, v} F A}
  {i j : ι} {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow} {r : ℝ}

/-- Restrict an actual comparison to a conull ambient time subset retaining J.
The exceptional set is exactly its intersection with the new domain, and the
actual coupling measures are unchanged at all surviving terminal times. -/
def AdmissibleComparison.restrictConullTime
    (D : C.AdmissibleComparison i j μ ν J r) (hBA : B ⊆ A) (hJB : J ⊆ B)
    (hnull : volume (A \ B) = 0) :
    (C.restrictTime hBA).AdmissibleComparison i j μ ν J r where
  positive := D.positive
  exceptional := D.exceptional ∩ B
  measurable_exceptional := by
    have he : D.exceptional ∩ B = D.exceptional \ (A \ B) := by
      ext t
      constructor
      · exact fun h => ⟨h.1, fun h' => h'.2 h.2⟩
      · intro h
        exact ⟨h.1, by by_contra ht; exact h.2 ⟨D.exceptional_subset h.1, ht⟩⟩
    rw [he]
    exact D.measurable_exceptional.diff (NullMeasurableSet.of_null hnull)
  exceptional_subset := inter_subset_right
  retained := by
    intro t ht
    exact ⟨hJB ht, fun h => (D.retained ht).2 h.1⟩
  defined t ht := by
    have hgood : (t : ℝ) ∈ A \ D.exceptional :=
      ⟨hBA ht.1, fun he => ht.2 ⟨he, ht.1⟩⟩
    exact ⟨⟨(D.defined hgood).1, ht.1⟩, ⟨(D.defined hgood).2, ht.1⟩⟩
  coupling t := D.coupling ⟨t, hBA t.property.1,
    fun he => t.property.2 ⟨he, t.property.1⟩⟩
  isCoupling t := D.isCoupling ⟨t, hBA t.property.1,
    fun he => t.property.2 ⟨he, t.property.1⟩⟩
  volume_le := (measure_mono inter_subset_left).trans D.volume_le
  kernel_cost_le s t hst := D.kernel_cost_le
    ⟨s, hBA s.property.1, fun he => s.property.2 ⟨he, s.property.1⟩⟩
    ⟨t, hBA t.property.1, fun he => t.property.2 ⟨he, t.property.1⟩⟩ hst

/-- Restricting the ambient time set to a conull subset retaining J cannot increase
the within-correspondence distance. No Borel assumption on either time set is needed. -/
theorem fDistanceWithin_restrictConullTime_le
    (hBA : B ⊆ A) (hJB : J ⊆ B) (hnull : volume (A \ B) = 0) :
    (C.restrictTime hBA).fDistanceWithin i j μ ν J ≤ C.fDistanceWithin i j μ ν J := by
  apply le_fDistanceWithin
  intro r D
  exact fDistanceWithin_le_of_comparison (D.restrictConullTime hBA hJB hnull)
end Bamler.MetricFlow.Correspondence
