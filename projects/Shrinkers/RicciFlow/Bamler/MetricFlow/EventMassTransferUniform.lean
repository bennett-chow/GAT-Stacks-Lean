/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Filter.UniformSmallness
import RicciFlow.Bamler.MetricFlow.EventMassTransfer
/-! # Uniform small-event transfer for backward evolution
The positive time gap and terminal probabilities are fixed before choosing the
tolerance; the earlier time and measurable event remain arbitrary.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
  Bamler
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Uniform transfer of small event mass before a fixed common terminal time. -/
theorem exists_pos_comp_event_bound
    (F : MetricFlow.{u} I) (T : I) (ν μ : ProbabilityMeasure (F.Slice T))
    {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (s : I) (hs : s < T), τ ≤ (T : ℝ) - s →
      ∀ A : Set (F.Slice s), MeasurableSet A →
      (F.kernel s T hs.le ∘ₘ (ν : Measure (F.Slice T))) A ≤ ENNReal.ofReal δ →
      (F.kernel s T hs.le ∘ₘ (μ : Measure (F.Slice T))) A < ENNReal.ofReal ε := by
  let E := (s : {s : I // s < T ∧ τ ≤ (T : ℝ) - s}) ×
    {A : Set (F.Slice s.val) // MeasurableSet A}
  let f : E → ℝ≥0∞ := fun e =>
    (F.kernel e.1.val T e.1.property.1.le ∘ₘ (ν : Measure (F.Slice T))) e.2.val
  let g : E → ℝ≥0∞ := fun e =>
    (F.kernel e.1.val T e.1.property.1.le ∘ₘ (μ : Measure (F.Slice T))) e.2.val
  obtain ⟨δ, hδ, hbound⟩ := ENNReal.exists_pos_bound_of_sequence_tendsto_zero f g
    (fun x hx => F.tendsto_comp_event_zero_of_comp T ν μ atTop
      (fun n => (x n).1.val) (fun n => (x n).1.property.1)
      (fun n => (x n).2.val) (fun n => (x n).2.property) hτ
      (Eventually.of_forall fun n => (x n).1.property.2) hx) hε
  exact ⟨δ, hδ, fun s hs hgap A hA hsmall => hbound ⟨⟨s, hs, hgap⟩, A, hA⟩ hsmall⟩

/-- A uniform event-mass tolerance for two actual conjugate heat flows. -/
theorem ConjugateHeatFlow.exists_pos_event_bound_of_other
    (F : MetricFlow.{u} I) (ν μ : F.ConjugateHeatFlow) (T : I)
    {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (s : I), s < T → τ ≤ (T : ℝ) - s →
      ∀ A : Set (F.Slice s), MeasurableSet A →
      (ν.probability s : Measure (F.Slice s)) A ≤ ENNReal.ofReal δ →
      (μ.probability s : Measure (F.Slice s)) A < ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, hb⟩ := F.exists_pos_comp_event_bound T
    (ν.probability T) (μ.probability T) hτ hε
  refine ⟨δ, hδ, ?_⟩
  intro s hs hgap A hA hsmall
  rw [ν.reproduction s T hs.le] at hsmall
  rw [μ.reproduction s T hs.le]
  exact hb s hs hgap A hA hsmall
end Bamler.MetricFlow
