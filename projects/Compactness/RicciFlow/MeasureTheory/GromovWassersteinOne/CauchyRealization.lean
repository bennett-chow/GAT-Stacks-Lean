/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.GromovWassersteinOne.Space
import RicciFlow.MeasureTheory.GromovWassersteinOne.SequenceEmbedding
import RicciFlow.MeasureTheory.WassersteinOne.Space
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Common ambient realization of a Cauchy subsequence
-/

open MeasureTheory ProbabilityMeasure Set Function TopologicalSpace Filter
open scoped ENNReal Topology

universe u

namespace MeasureTheory.MetricProbabilitySpace
/-- A Gromov–Wasserstein Cauchy sequence has a subsequence isometrically realized
in one complete separable ambient probability space, converging in primal transport. -/
theorem exists_subsequence_realization_of_cauchy
    (s : ℕ → MetricProbabilitySpace.{u}) (hs : CauchySeq s) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L : MetricProbabilitySpace.{u},
      ∃ i : ∀ n, (s (φ n)).Space → L.Space, (∀ n, Isometry (i n)) ∧
        Tendsto (fun n => wassersteinOnePrimal ((s (φ n)).probability.map (i n))
          L.probability) atTop (𝓝 0) := by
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
  refine ⟨φ, hφ, L, i, hi, ?_⟩
  exact tendsto_iff_edist_tendsto_0.mp hρlim
end MeasureTheory.MetricProbabilitySpace
