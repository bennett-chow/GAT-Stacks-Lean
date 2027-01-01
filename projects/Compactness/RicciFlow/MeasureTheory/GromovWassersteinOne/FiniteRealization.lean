/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.GromovWassersteinOne.CauchyRealization
import Mathlib.Topology.EMetricSpace.Pi
/-! # One subsequence for finitely many actual ambient realizations -/
universe u v w q a
open MeasureTheory ProbabilityMeasure Set Function TopologicalSpace Filter
open scoped ENNReal Topology
namespace MeasureTheory.MetricProbabilitySpace
/-- Finitely many coordinatewise Cauchy sequences have ONE subsequence and actual
complete separable ambient realizations converging in transport in every coordinate. -/
theorem exists_subsequence_realization_finite_of_cauchy
    {ι : Type v} [Finite ι] (s : ℕ → ι → MetricProbabilitySpace.{u})
    (hs : ∀ k, CauchySeq (fun n => s n k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L : ι → MetricProbabilitySpace.{u},
      ∃ i : ∀ n k, (s (φ n) k).Space → (L k).Space,
        (∀ n k, Isometry (i n k)) ∧
        ∀ k, Tendsto (fun n => wassersteinOnePrimal
          ((s (φ n) k).probability.map (i n k)) (L k).probability) atTop (𝓝 0) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hc : CauchySeq s := by
    apply (cauchy_pi_iff' (fun _ : ι => MetricProbabilitySpace.{u})).mpr
    intro k
    rw [Filter.map_map]
    exact hs k
  obtain ⟨φ, hφ, hstep⟩ := hc.subseq_mem
    (V := fun n => {p : (ι → MetricProbabilitySpace.{u}) × (ι → MetricProbabilitySpace.{u}) |
      edist p.1 p.2 < 1 / (2 : ℝ≥0∞)^n})
    (fun n => edist_mem_uniformity (ENNReal.div_pos_iff.mpr
      ⟨by norm_num, by finiteness⟩))
  have hclose (k : ι) (n : ℕ) :
      gromovWassersteinOne (s (φ n) k).probability (s (φ (n + 1)) k).probability <
        1 / (2 : ℝ≥0∞)^n := by
    change edist (s (φ n) k) (s (φ (n + 1)) k) < _
    rw [edist_comm]
    exact (edist_le_pi_edist _ _ k).trans_lt (hstep n)
  have hex (k : ι) : ∃ L : MetricProbabilitySpace.{u},
      ∃ i : ∀ n, (s (φ n) k).Space → L.Space, (∀ n, Isometry (i n)) ∧
        Tendsto (fun n => wassersteinOnePrimal ((s (φ n) k).probability.map (i n))
          L.probability) atTop (𝓝 0) := by
    choose e he using fun n => (gromovWassersteinOne_lt_iff
      (s (φ n) k).probability (s (φ (n + 1)) k).probability).mp (hclose k n)
    obtain ⟨Z, mZ, cZ, sZ, bZ, BZ, i, hi, hcost⟩ :=
      Metric.CommonEmbedding.exists_sequential_realization
        (fun n => (s (φ n) k).Space) (fun n => (s (φ n) k).probability) e
    let ρ : ℕ → WassersteinOne Z := fun n =>
      WassersteinOne.ofProbabilityMeasure ((s (φ n) k).probability.map (i n))
    have hρ : CauchySeq ρ := by
      apply cauchySeq_of_edist_le_geometric_two 1 (by norm_num)
      intro n
      change wassersteinOnePrimal ((s (φ n) k).probability.map (i n))
        ((s (φ (n + 1)) k).probability.map (i (n + 1))) ≤ _
      rw [hcost]
      exact (he n).le
    obtain ⟨ρlim, hρlim⟩ := cauchySeq_tendsto_of_complete hρ
    let L : MetricProbabilitySpace := ⟨Z, mZ, cZ, sZ, bZ, BZ, ρlim.toProbabilityMeasure⟩
    exact ⟨L, i, hi, tendsto_iff_edist_tendsto_0.mp hρlim⟩
  choose L i hi hlim using hex
  exact ⟨φ, hφ, L, fun n k => i k n, fun n k => hi k n, hlim⟩
end MeasureTheory.MetricProbabilitySpace
