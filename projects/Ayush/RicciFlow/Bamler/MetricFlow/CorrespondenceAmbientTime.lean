/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondencePaste
/-! # Exact ambient-time enlargement with unchanged embedding domains -/
open Set Filter TopologicalSpace MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace Bamler.MetricFlow.Correspondence
universe u v w
/-- Enlarge only the ambient time set, preserving the entire old correspondence
by exact equality on restriction and preserving every original embedding domain. -/
theorem exists_exact_ambient_time_extension
    {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A B : Set ℝ}
    (C : Correspondence.{u, v} F B) (hBA : B ⊆ A) :
    ∃ E : Correspondence.{u, v} F A, (∀ i, E.times i = C.times i) ∧
      E.restrictTime hBA = C := by
  let D : Correspondence.{u, v} F (A \ B) := {
    Space := fun _ => PUnit.{v + 1}
    metric := fun _ => inferInstance
    times := fun _ => ∅
    subset_domain := fun _ => empty_subset _
    subset_ambient := fun _ => empty_subset _
    embedding := fun _ t => False.elim t.2
    isometry_embedding := fun _ t => False.elim t.2 }
  obtain ⟨E,hE,hold,_⟩ := C.exists_exact_paste D hBA
  exact ⟨E,fun i => (hE i).trans (union_empty _),hold⟩
end Bamler.MetricFlow.Correspondence
