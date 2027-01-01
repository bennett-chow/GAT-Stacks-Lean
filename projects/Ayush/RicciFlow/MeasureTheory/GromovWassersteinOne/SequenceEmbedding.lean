/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.GromovWassersteinOne.CommonEmbedding
import RicciFlow.MeasureTheory.WassersteinOne.Isometry
import RicciFlow.Topology.MetricSpace.SequentialAmalgamation

/-!
# A common ambient space for a sequence of measured embeddings

Countable metric amalgamation realizes all adjacent common-embedding costs
exactly in a single complete separable Borel metric space.
-/

open MeasureTheory ProbabilityMeasure Set Function TopologicalSpace
open scoped ENNReal

universe u

namespace Metric.CommonEmbedding
/-- A chain of common embeddings has one complete separable ambient space
chosen before every probability family, preserving every adjacent cost exactly. -/
theorem exists_sequential_realization_forall
    (X : ℕ → Type u) [∀ n, MetricSpace (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    (e : ∀ n, CommonEmbedding (X n) (X (n + 1))) :
    ∃ (Z : Type u) (_ : MetricSpace Z) (_ : CompleteSpace Z) (_ : SeparableSpace Z)
      (_ : MeasurableSpace Z) (_ : BorelSpace Z) (i : ∀ n, X n → Z),
      (∀ n, Isometry (i n)) ∧ ∀ μ : ∀ n, ProbabilityMeasure (X n), ∀ n,
        wassersteinOnePrimal ((μ n).map (i n)) ((μ (n + 1)).map (i (n + 1))) =
          (e n).cost (μ n) (μ (n + 1)) := by
  obtain ⟨Z, mZ, cZ, sZ, j, hj, hcomm⟩ :=
    Metric.exists_complete_separable_sequential_amalgam
      (fun n => (e n).Space) (fun n => X (n + 1))
      (fun n => (e n).right) (fun n => (e (n + 1)).left)
      (fun n => (e n).isometry_right) (fun n => (e (n + 1)).isometry_left)
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  let i : ∀ n, X n → Z := fun n => j n ∘ (e n).left
  refine ⟨Z, mZ, cZ, sZ, inferInstance, inferInstance, i, ?_, ?_⟩
  · intro n
    exact (hj n).comp (e n).isometry_left
  · intro μ n
    have hn : i (n + 1) = j n ∘ (e n).right := (hcomm n).symm
    have hleft : (μ n).map (i n) = ((μ n).map (e n).left).map (j n) :=
      (ProbabilityMeasure.map_map (μ n) (hj n).continuous.measurable
        (e n).isometry_left.continuous.measurable).symm
    have hright : (μ (n + 1)).map (i (n + 1)) = ((μ (n + 1)).map (e n).right).map (j n) := by
      rw [hn, ProbabilityMeasure.map_map (μ (n + 1)) (hj n).continuous.measurable
        (e n).isometry_right.continuous.measurable]
    rw [hleft, hright, wassersteinOnePrimal_map_eq
      ((μ n).map (e n).left) ((μ (n + 1)).map (e n).right) (hj n)]
    rfl

/-- A chain of common embeddings can be realized in one complete separable
ambient space with every adjacent transport cost preserved exactly. -/
theorem exists_sequential_realization
    (X : ℕ → Type u) [∀ n, MetricSpace (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    (μ : ∀ n, ProbabilityMeasure (X n))
    (e : ∀ n, CommonEmbedding (X n) (X (n + 1))) :
    ∃ (Z : Type u) (_ : MetricSpace Z) (_ : CompleteSpace Z) (_ : SeparableSpace Z)
      (_ : MeasurableSpace Z) (_ : BorelSpace Z) (i : ∀ n, X n → Z),
      (∀ n, Isometry (i n)) ∧ ∀ n,
        wassersteinOnePrimal ((μ n).map (i n)) ((μ (n + 1)).map (i (n + 1))) =
          (e n).cost (μ n) (μ (n + 1)) := by
  obtain ⟨Z, mZ, cZ, sZ, bZ, BZ, i, hi, hcost⟩ :=
    exists_sequential_realization_forall X e
  exact ⟨Z, mZ, cZ, sZ, bZ, BZ, i, hi, hcost μ⟩
end Metric.CommonEmbedding
