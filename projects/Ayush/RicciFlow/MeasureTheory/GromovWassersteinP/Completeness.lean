/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.GromovWassersteinP.Space
import RicciFlow.MeasureTheory.WassersteinP.Space
import RicciFlow.Topology.MetricSpace.SequentialAmalgamation
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Completeness for the Gromov–`W_p`–Wasserstein distance

The completeness part of journal Theorem 2.14 for every real exponent `1 ≤ p`.
A sequence of complete separable metric probability spaces that is Cauchy for
the Gromov–`W_p`–Wasserstein distance has a limit of the same kind.

As in the journal proof, a subsequence with summable adjacent distances is
chosen and its adjacent common embeddings are realized in one complete
separable ambient space by countable metric amalgamation. The pushforwards form
a `p`-transport Cauchy sequence there; completeness of the extended
`p`-transport space (journal Proposition 2.3) gives the limit probability.
Infinite distances are allowed and no finite-moment hypothesis is used.
-/

open MeasureTheory ProbabilityMeasure Set Function TopologicalSpace Filter
open scoped ENNReal Topology

universe u

namespace Metric.CommonEmbedding

/-- A chain of common embeddings has one complete separable ambient space,
chosen before every probability family, preserving every adjacent
`p`-transport cost exactly, for every real exponent. -/
theorem exists_sequential_realization_costP
    (X : ℕ → Type u) [∀ n, MetricSpace (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    (e : ∀ n, CommonEmbedding (X n) (X (n + 1))) :
    ∃ (Z : Type u) (_ : MetricSpace Z) (_ : CompleteSpace Z) (_ : SeparableSpace Z)
      (_ : MeasurableSpace Z) (_ : BorelSpace Z) (i : ∀ n, X n → Z),
      (∀ n, Isometry (i n)) ∧ ∀ (p : ℝ) (μ : ∀ n, ProbabilityMeasure (X n)) (n : ℕ),
        wassersteinPrimal p ((μ n).map (i n)) ((μ (n + 1)).map (i (n + 1))) =
          (e n).costP p (μ n) (μ (n + 1)) := by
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
  · intro p μ n
    have hn : i (n + 1) = j n ∘ (e n).right := (hcomm n).symm
    have hleft : (μ n).map (i n) = ((μ n).map (e n).left).map (j n) :=
      (ProbabilityMeasure.map_map (μ n) (hj n).continuous.measurable
        (e n).isometry_left.continuous.measurable).symm
    have hright : (μ (n + 1)).map (i (n + 1)) = ((μ (n + 1)).map (e n).right).map (j n) := by
      rw [hn, ProbabilityMeasure.map_map (μ (n + 1)) (hj n).continuous.measurable
        (e n).isometry_right.continuous.measurable]
    rw [hleft, hright, wassersteinPrimal_map_eq_of_complete_source p
      ((μ n).map (e n).left) ((μ (n + 1)).map (e n).right) (hj n)]
    rfl

end Metric.CommonEmbedding

namespace MeasureTheory.GromovWassersteinP

variable {p : ℝ} [Fact (1 ≤ p)]

/-- **Journal Theorem 2.14, completeness.** For every real `1 ≤ p`, every
Gromov–`W_p`–Wasserstein Cauchy sequence has an actual complete separable
metric space carrying a probability measure as a limit. The proof chooses a
summable subsequence, realizes its adjacent costs in one ambient space, and
uses completeness of the fixed-space `p`-transport distance. -/
theorem exists_limit_of_cauchy (s : ℕ → GromovWassersteinP.{u} p) (hs : CauchySeq s) :
    ∃ L, Tendsto s atTop (𝓝 L) := by
  classical
  have hp : 1 ≤ p := Fact.out
  obtain ⟨φ, hφ, hstep⟩ := hs.subseq_mem
    (V := fun n => {x : GromovWassersteinP.{u} p × GromovWassersteinP.{u} p |
      edist x.1 x.2 < 1 / (2 : ℝ≥0∞) ^ n})
    (fun n => edist_mem_uniformity (ENNReal.div_pos_iff.mpr
      ⟨by norm_num, by finiteness⟩))
  let M : ℕ → MetricProbabilitySpace.{u} := fun n => (s (φ n)).toMetricProbabilitySpace
  have hclose (n : ℕ) :
      gromovWasserstein p (M n).probability (M (n + 1)).probability < 1 / (2 : ℝ≥0∞) ^ n := by
    change edist (s (φ n)) (s (φ (n + 1))) < _
    rw [edist_comm]
    exact hstep n
  choose e he using fun n =>
    (gromovWasserstein_lt_iff p (M n).probability (M (n + 1)).probability).mp (hclose n)
  obtain ⟨Z, mZ, cZ, sZ, bZ, BZ, i, hi, hcost⟩ :=
    Metric.CommonEmbedding.exists_sequential_realization_costP (fun n => (M n).Space) e
  let ρ : ℕ → WassersteinP p Z := fun n =>
    WassersteinP.ofProbabilityMeasure ((M n).probability.map (i n))
  have hρ : CauchySeq ρ := by
    apply cauchySeq_of_edist_le_geometric_two 1 (by norm_num)
    intro n
    change wassersteinPrimal p ((M n).probability.map (i n))
      ((M (n + 1)).probability.map (i (n + 1))) ≤ _
    rw [hcost p (fun n => (M n).probability) n]
    exact (he n).le
  obtain ⟨ρlim, hρlim⟩ := cauchySeq_tendsto_of_complete hρ
  let L : GromovWassersteinP.{u} p :=
    ofMetricProbabilitySpace ⟨Z, mZ, cZ, sZ, bZ, BZ, ρlim.toProbabilityMeasure⟩
  have htransport : Tendsto (fun n => wassersteinPrimal p
      ((M n).probability.map (i n)) ρlim.toProbabilityMeasure) atTop (𝓝 0) :=
    tendsto_iff_edist_tendsto_0.mp hρlim
  have hbound (n : ℕ) :
      gromovWasserstein p (M n).probability ρlim.toProbabilityMeasure ≤
        wassersteinPrimal p ((M n).probability.map (i n)) ρlim.toProbabilityMeasure := by
    simpa only [ProbabilityMeasure.map_id] using
      gromovWasserstein_le_of_isometries p (M n).probability
        ρlim.toProbabilityMeasure (hi n) (isometry_id (α := Z))
  have hsub : Tendsto (s ∘ φ) atTop (𝓝 L) := by
    apply tendsto_iff_edist_tendsto_0.mpr
    change Tendsto (fun n => gromovWasserstein p (M n).probability
      ρlim.toProbabilityMeasure) atTop (𝓝 0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htransport
      (fun _ => bot_le) hbound
  exact ⟨L, tendsto_nhds_of_cauchySeq_of_subseq hs hφ.tendsto_atTop hsub⟩

/-- **Journal Theorem 2.14, completeness.** For every real `1 ≤ p`, the
Gromov–`W_p`–Wasserstein extended pseudometric space of complete separable
metric probability spaces is complete. -/
instance instCompleteSpace : CompleteSpace (GromovWassersteinP.{u} p) :=
  EMetric.complete_of_cauchySeq_tendsto exists_limit_of_cauchy

end MeasureTheory.GromovWassersteinP
