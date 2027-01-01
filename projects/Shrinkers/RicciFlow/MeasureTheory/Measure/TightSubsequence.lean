/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Convergent subsequences of tight sequences

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Lemma 2.1(d)
(p. 1127); arXiv 2008.09298v2, `Lem_basic_measure`(d). A tight sequence of probability measures
on a separable metrizable space has a weakly convergent subsequence.

Mathlib's Prokhorov theorem `isCompact_closure_of_isTightMeasureSet` is stated for sets of
probability measures. This file gives the sequence form, using that convergence in distribution
is metrizable on separable Borel spaces (`instMetrizableSpaceProbabilityMeasure`).
-/

open Filter Set
open scoped Topology

namespace MeasureTheory.ProbabilityMeasure

/-- **Prokhorov theorem, sequence form**: a tight sequence of probability measures on a separable
metrizable space has a subsequence converging in distribution. -/
theorem tendsto_subseq_of_isTightMeasureSet
    {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μs : ℕ → ProbabilityMeasure X) (h : IsTightMeasureSet (range fun i => (μs i : Measure X))) :
    ∃ μ : ProbabilityMeasure X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (μs ∘ φ) atTop (𝓝 μ) := by
  have hS : IsTightMeasureSet {((μ : ProbabilityMeasure X) : Measure X) | μ ∈ range μs} := by
    convert h using 1
    ext μ
    simp
  obtain ⟨μ, -, φ, hφ, hlim⟩ :=
    (isCompact_closure_of_isTightMeasureSet hS).tendsto_subseq
      (fun n => subset_closure (mem_range_self n))
  exact ⟨μ, φ, hφ, hlim⟩

end MeasureTheory.ProbabilityMeasure
