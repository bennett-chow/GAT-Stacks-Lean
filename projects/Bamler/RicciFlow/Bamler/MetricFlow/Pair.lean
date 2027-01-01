/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.HeatFlow
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Support
/-! # Metric flow pairs and their restrictions -/
open MeasureTheory ProbabilityTheory Set
universe u
noncomputable section
namespace Bamler
/-- A metric flow on a conull subset of an ambient time set, equipped with
a full-support conjugate probability flow (journal Definition5.1).
The definition works for arbitrary ambient subsets, including the source intervals. -/
structure MetricFlowPair (I : Set ℝ) where
  /-- The actual time domain. -/
  times : Set ℝ
  /-- Every actual time belongs to the ambient domain. -/
  subset : times ⊆ I
  /-- Missing ambient times form a Lebesgue-null set. -/
  null_compl : volume (I \ times) = 0
  /-- The actual metric flow on the actual time domain. -/
  flow : MetricFlow.{u} times
  /-- The distinguished compatible probability family. -/
  conjugate : flow.ConjugateHeatFlow
  /-- The distinguished measure has full support on each actual slice. -/
  fullSupport : ∀ t, (conjugate.probability t : Measure (flow.Slice t)).support = univ
namespace MetricFlowPair
open MetricFlow
variable {I J K : Set ℝ}
/-- The pair has every time in the specified set. -/
def IsFullyDefinedOn (P : MetricFlowPair.{u} I) (J : Set ℝ) : Prop := J ⊆ P.times
/-- A full-support conjugate flow gives a pair defined at every ambient time. -/
def ofConjugateHeatFlow (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow)
    (hμ : ∀ t, (μ.probability t : Measure (F.Slice t)).support = univ) :
    MetricFlowPair.{u} I where
  times := I
  subset := Subset.rfl
  null_compl := by simp
  flow := F
  conjugate := μ
  fullSupport := hμ
/-- Every actual slice is nonempty because it carries a probability measure. -/
theorem nonempty_slice (P : MetricFlowPair.{u} I) (t : P.times) :
    Nonempty (P.flow.Slice t) :=
  (P.conjugate.probability t).nonempty
/-- Restrict a pair to any ambient subset, retaining exactly its original times there. -/
def restrict (P : MetricFlowPair.{u} I) (hJI : J ⊆ I) : MetricFlowPair.{u} J where
  times := J ∩ P.times
  subset := inter_subset_left
  null_compl := by
    apply measure_mono_null (t := I \ P.times)
    · exact fun t ht => ⟨hJI ht.1, fun h => ht.2 ⟨ht.1, h⟩⟩
    · exact P.null_compl
  flow := P.flow.restrict inter_subset_right
  conjugate := P.conjugate.restrict _ inter_subset_right
  fullSupport t := P.fullSupport ⟨t, t.2.2⟩
/-- Restriction retains exactly the original times in the smaller ambient domain. -/
@[simp] theorem restrict_times (P : MetricFlowPair.{u} I) (hJI : J ⊆ I) :
    (P.restrict hJI).times = J ∩ P.times := rfl
/-- Restriction retains the original distinguished probabilities pointwise. -/
@[simp] theorem restrict_probability (P : MetricFlowPair.{u} I) (hJI : J ⊆ I)
    (t : (J ∩ P.times : Set ℝ)) :
    (P.restrict hJI).conjugate.probability t = P.conjugate.probability ⟨t, t.2.2⟩ := rfl
/-- A restriction is fully defined on exactly the subsets retained in both domains. -/
theorem isFullyDefinedOn_restrict_iff (P : MetricFlowPair.{u} I) (hJI : J ⊆ I) :
    (P.restrict hJI).IsFullyDefinedOn K ↔ K ⊆ J ∧ P.IsFullyDefinedOn K :=
  subset_inter_iff
end MetricFlowPair
end Bamler
