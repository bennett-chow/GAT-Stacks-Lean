/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.GromovWassersteinOne.Space
import RicciFlow.MeasureTheory.GromovWassersteinOne.SequenceEmbedding
import RicciFlow.MeasureTheory.GromovWassersteinOne.AmbientReduction
import RicciFlow.MeasureTheory.WassersteinOne.Space
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Completeness for Gromov–Wasserstein distance

A sequence of varying complete separable metric probability spaces that is
Cauchy for the common-embedding infimum has a limit of the same kind.
-/

open MeasureTheory ProbabilityMeasure Set Function TopologicalSpace Filter
open scoped ENNReal Topology

universe u

namespace MeasureTheory.MetricProbabilitySpace
/-- Every Gromov–Wasserstein Cauchy sequence has an actual complete separable
metric space carrying a probability measure as a limit. The proof chooses a
summable subsequence, realizes its adjacent costs in one ambient space, and
uses completeness of the fixed-space transport distance. -/
theorem exists_limit_of_cauchy (s : ℕ → MetricProbabilitySpace) (hs : CauchySeq s) :
    ∃ L, Tendsto s atTop (𝓝 L) := by
  classical
  obtain ⟨φ, hφ, hstep⟩ := hs.subseq_mem
    (V := fun n => {p : MetricProbabilitySpace × MetricProbabilitySpace |
      edist p.1 p.2 < 1 / (2 : ℝ≥0∞)^n})
    (fun n => edist_mem_uniformity (ENNReal.div_pos_iff.mpr
      ⟨by norm_num, by finiteness⟩))
  have hclose (n : ℕ) :
      gromovWassersteinOne (s (φ n)).probability (s (φ (n + 1))).probability <
        1 / (2 : ℝ≥0∞)^n := by
    change edist (s (φ n)) (s (φ (n + 1))) < _
    rw [edist_comm]
    exact hstep n
  choose e he using fun n => (gromovWassersteinOne_lt_iff
    (s (φ n)).probability (s (φ (n + 1))).probability).mp (hclose n)
  obtain ⟨Z, mZ, cZ, sZ, bZ, BZ, i, hi, hcost⟩ :=
    Metric.CommonEmbedding.exists_sequential_realization
      (fun n => (s (φ n)).Space) (fun n => (s (φ n)).probability) e
  let ρ : ℕ → WassersteinOne Z := fun n =>
    WassersteinOne.ofProbabilityMeasure ((s (φ n)).probability.map (i n))
  have hρ : CauchySeq ρ := by
    apply cauchySeq_of_edist_le_geometric_two 1 (by norm_num)
    intro n
    change wassersteinOnePrimal ((s (φ n)).probability.map (i n))
      ((s (φ (n + 1))).probability.map (i (n + 1))) ≤ _
    rw [hcost]
    exact (he n).le
  obtain ⟨ρlim, hρlim⟩ := cauchySeq_tendsto_of_complete hρ
  let L : MetricProbabilitySpace :=
    ⟨Z, mZ, cZ, sZ, bZ, BZ, ρlim.toProbabilityMeasure⟩
  have htransport : Tendsto (fun n => wassersteinOnePrimal
      ((s (φ n)).probability.map (i n)) ρlim.toProbabilityMeasure) atTop (𝓝 0) := by
    exact tendsto_iff_edist_tendsto_0.mp hρlim
  have hbound (n : ℕ) :
      gromovWassersteinOne (s (φ n)).probability ρlim.toProbabilityMeasure ≤
        wassersteinOnePrimal ((s (φ n)).probability.map (i n)) ρlim.toProbabilityMeasure := by
    simpa only [ProbabilityMeasure.map_id] using
      gromovWassersteinOne_le_of_isometries (s (φ n)).probability
        ρlim.toProbabilityMeasure (hi n) (isometry_id (α := Z))
  have hsub : Tendsto (s ∘ φ) atTop (𝓝 L) := by
    apply tendsto_iff_edist_tendsto_0.mpr
    change Tendsto (fun n => gromovWassersteinOne (s (φ n)).probability
      ρlim.toProbabilityMeasure) atTop (𝓝 0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htransport
      (fun _ => bot_le) hbound
  exact ⟨L, tendsto_nhds_of_cauchySeq_of_subseq hs hφ.tendsto_atTop hsub⟩
instance instCompleteSpace : CompleteSpace MetricProbabilitySpace :=
  EMetric.complete_of_cauchySeq_tendsto exists_limit_of_cauchy
end MeasureTheory.MetricProbabilitySpace
