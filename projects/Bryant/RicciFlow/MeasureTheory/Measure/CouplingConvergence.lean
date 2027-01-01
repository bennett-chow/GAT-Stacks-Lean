/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.CouplingCompactness
import RicciFlow.MeasureTheory.Measure.TightSubsequence

/-!
# Weak limits of couplings with varying marginals
-/

open Filter Set
open scoped Topology

namespace MeasureTheory.ProbabilityMeasure

/-- Marginal equations pass to weak limits, along any nontrivial filter. -/
theorem isCoupling_of_tendsto
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {μs : ι → ProbabilityMeasure X} {νs : ι → ProbabilityMeasure Y}
    {qs : ι → ProbabilityMeasure (X × Y)}
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y} {q : ProbabilityMeasure (X × Y)}
    (hμ : Tendsto μs l (𝓝 μ)) (hν : Tendsto νs l (𝓝 ν)) (hq : Tendsto qs l (𝓝 q))
    (hcouple : ∀ i, (qs i : Measure (X × Y)).IsCoupling (μs i : Measure X) (νs i : Measure Y)) :
    (q : Measure (X × Y)).IsCoupling (μ : Measure X) (ν : Measure Y) := by
  have hf (i) : (qs i).map Prod.fst = μs i := Subtype.ext (hcouple i).fst_eq
  have hs (i) : (qs i).map Prod.snd = νs i := Subtype.ext (hcouple i).snd_eq
  have hflim := tendsto_map_of_tendsto_of_continuous qs q hq continuous_fst
  have hslim := tendsto_map_of_tendsto_of_continuous qs q hq continuous_snd
  simp only [hf] at hflim
  simp only [hs] at hslim
  have hef : q.map Prod.fst = μ := tendsto_nhds_unique hflim hμ
  have hes : q.map Prod.snd = ν := tendsto_nhds_unique hslim hν
  exact ⟨congrArg Subtype.val hef, congrArg Subtype.val hes⟩

/-- A weakly convergent sequence of probabilities on a complete separable
metric space is uniformly tight. -/
theorem isTightMeasureSet_range_of_tendsto
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X]
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) :
    IsTightMeasureSet (range fun n => (μs n : Measure X)) := by
  have hcompact : IsCompact (closure (range μs)) :=
    hμ.isCompact_insert_range.closure_of_subset (subset_insert μ (range μs))
  have h := isTightMeasureSet_of_isCompact_closure hcompact
  change IsTightMeasureSet (Subtype.val '' range μs) at h
  have heq : Subtype.val '' range μs = range (fun n => (μs n : Measure X)) := by
    ext ν
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨μs n, ⟨n, rfl⟩, rfl⟩
  rwa [heq] at h

/-- Couplings whose two marginal sequences converge weakly have a weakly
convergent subsequence, and its limit couples the two limit marginals. -/
theorem exists_subseq_tendsto_of_isCoupling
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [CompleteSpace X] [CompleteSpace Y]
    {μs : ℕ → ProbabilityMeasure X} {νs : ℕ → ProbabilityMeasure Y}
    (qs : ℕ → ProbabilityMeasure (X × Y))
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    (hμ : Tendsto μs atTop (𝓝 μ)) (hν : Tendsto νs atTop (𝓝 ν))
    (hcouple : ∀ i, (qs i : Measure (X × Y)).IsCoupling (μs i : Measure X) (νs i : Measure Y)) :
    ∃ (q : ProbabilityMeasure (X × Y)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (qs ∘ φ) atTop (𝓝 q) ∧
      (q : Measure (X × Y)).IsCoupling (μ : Measure X) (ν : Measure Y) := by
  have hT : IsTightMeasureSet (range fun n => (qs n : Measure (X × Y))) := by
    apply isTightMeasureSet_of_isCoupling
      (isTightMeasureSet_range_of_tendsto hμ)
      (isTightMeasureSet_range_of_tendsto hν)
    rintro _ ⟨n, rfl⟩
    exact ⟨μs n, ⟨n, rfl⟩, νs n, ⟨n, rfl⟩, hcouple n⟩
  obtain ⟨q, φ, hφ, hq⟩ := tendsto_subseq_of_isTightMeasureSet qs hT
  exact ⟨q, φ, hφ, hq, isCoupling_of_tendsto
    (hμ.comp hφ.tendsto_atTop) (hν.comp hφ.tendsto_atTop) hq (fun n => hcouple (φ n))⟩

end MeasureTheory.ProbabilityMeasure
