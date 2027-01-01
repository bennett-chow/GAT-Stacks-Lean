/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.TightSubsequence
import Mathlib.Topology.Instances.ENNReal.Lemmas
/-! # Simultaneous countable probability compactness -/
universe u v w
open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal Topology
namespace MeasureTheory.ProbabilityMeasure
/-- One subsequence gives weak convergence simultaneously for a countable family
of tight probability sequences, with potentially different state spaces. -/
theorem exists_subseq_tendsto_countable_of_isTightMeasureSet
    {ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MetrizableSpace (X i)]
    [∀ i, SeparableSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    (μ : ℕ → ∀ i, ProbabilityMeasure (X i))
    (ht : ∀ i, IsTightMeasureSet (range fun n => (μ n i : Measure (X i)))) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ ν : ∀ i, ProbabilityMeasure (X i),
      ∀ i, Tendsto (fun n => μ (κ n) i) atTop (𝓝 (ν i)) := by
  have hc (i) : IsCompact (closure (range fun n => μ n i)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert ht i using 1
    ext q
    simp
  have hp := isCompact_pi_infinite hc
  obtain ⟨ν, _, κ, hκ, hlim⟩ := hp.tendsto_subseq (x := μ)
    (fun n i => subset_closure (mem_range_self n))
  exact ⟨κ, hκ, ν, fun i => (continuous_apply i).tendsto ν |>.comp hlim⟩
end MeasureTheory.ProbabilityMeasure
