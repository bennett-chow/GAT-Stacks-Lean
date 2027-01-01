/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.CouplingCompactness
import Mathlib.Topology.Compactness.Compact
/-! # Simultaneous weak coupling limits
Compactness of the full product chooses one limit family before extracting
subsequences for any pair of indices. The index family need not be countable.
-/
open MeasureTheory ProbabilityMeasure Set Filter
open scoped Topology
namespace MeasureTheory.ProbabilityMeasure
variable {ι : Type*} {X Y : ι → Type*}
  [∀ i, MetricSpace (X i)] [∀ i, CompleteSpace (X i)] [∀ i, MeasurableSpace (X i)]
  [∀ i, BorelSpace (X i)] [∀ i, SecondCountableTopology (X i)]
  [∀ i, MetricSpace (Y i)] [∀ i, CompleteSpace (Y i)] [∀ i, MeasurableSpace (Y i)]
  [∀ i, BorelSpace (Y i)] [∀ i, SecondCountableTopology (Y i)]
/-- A family of actual fixed-marginal couplings has one simultaneous product cluster
point, still with the prescribed marginals at every index. -/
theorem exists_simultaneous_coupling_cluster
    (μ : ∀ i, ProbabilityMeasure (X i)) (ν : ∀ i, ProbabilityMeasure (Y i))
    (qs : ℕ → ∀ i, ProbabilityMeasure (X i × Y i))
    (hqs : ∀ n i, (qs n i : Measure (X i × Y i)).IsCoupling (μ i) (ν i)) :
    ∃ q : ∀ i, ProbabilityMeasure (X i × Y i),
      (∀ i, (q i : Measure (X i × Y i)).IsCoupling (μ i) (ν i)) ∧
      MapClusterPt q atTop qs := by
  let S (i : ι) := {q : ProbabilityMeasure (X i × Y i) |
    (q : Measure (X i × Y i)).IsCoupling (μ i) (ν i)}
  have hc : IsCompact (pi univ S) :=
    isCompact_univ_pi fun i => isCompact_setOf_isCoupling (μ i) (ν i)
  obtain ⟨q, hq, hcluster⟩ := hc.exists_mapClusterPt
    (show Filter.map qs atTop ≤ 𝓟 (pi univ S) from
      le_principal_iff.mpr (Filter.eventually_map.mpr
        (Eventually.of_forall fun n i _ => hqs n i)))
  exact ⟨q, fun i => hq i (mem_univ _), hcluster⟩

/-- Choose all limiting couplings simultaneously. Every pair is approached along a
common strictly increasing subsequence, chosen after the entire limit family. -/
theorem exists_simultaneous_coupling_pair_limits
    (μ : ∀ i, ProbabilityMeasure (X i)) (ν : ∀ i, ProbabilityMeasure (Y i))
    (qs : ℕ → ∀ i, ProbabilityMeasure (X i × Y i))
    (hqs : ∀ n i, (qs n i : Measure (X i × Y i)).IsCoupling (μ i) (ν i)) :
    ∃ q : ∀ i, ProbabilityMeasure (X i × Y i),
      (∀ i, (q i : Measure (X i × Y i)).IsCoupling (μ i) (ν i)) ∧
      ∀ i j, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n => qs (φ n) i) atTop (𝓝 (q i)) ∧
        Tendsto (fun n => qs (φ n) j) atTop (𝓝 (q j)) := by
  obtain ⟨q, hq, hc⟩ := exists_simultaneous_coupling_cluster μ ν qs hqs
  refine ⟨q, hq, ?_⟩
  intro i j
  have hp := hc.continuousAt_comp ((continuous_apply i).prodMk (continuous_apply j)).continuousAt
  obtain ⟨φ, hφ, hlim⟩ := hp.tendsto_subseq
  exact ⟨φ, hφ, (continuous_fst.tendsto _).comp hlim,
    (continuous_snd.tendsto _).comp hlim⟩
end MeasureTheory.ProbabilityMeasure
