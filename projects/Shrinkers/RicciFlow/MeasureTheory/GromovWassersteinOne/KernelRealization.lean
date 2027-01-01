/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.GromovWassersteinOne.SimultaneousRealization
import RicciFlow.Probability.Kernel.DenseTransportLimit
import Mathlib.Data.Nat.Pairing
/-! # One ambient for countably many actual limiting Markov kernels -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace Metric.CommonEmbedding
/-- Countably many nonexpansive probability families with separately vanishing
pair costs have one subsequence and one complete separable ambient carrying
actual measurable limiting Markov kernels. Convergence holds at every point
of each nonempty separable source, not only at its selected dense points. -/
theorem exists_simultaneous_kernel_realization
    (X : ℕ → Type u) [∀ n, MetricSpace (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    (D : ℕ → Type v) [∀ k, PseudoEMetricSpace (D k)] [∀ k, SeparableSpace (D k)]
    [∀ k, Nonempty (D k)] [∀ k, MeasurableSpace (D k)] [∀ k, OpensMeasurableSpace (D k)]
    (μ : ∀ k n, D k → ProbabilityMeasure (X n))
    (hμ : ∀ k n x y, wassersteinOnePrimal (μ k n x) (μ k n y) ≤ edist x y)
    (e : ∀ m n, CommonEmbedding (X m) (X n))
    (hcost : ∀ k x, Tendsto (fun p : ℕ × ℕ =>
      (e p.1 p.2).cost (μ k p.1 x) (μ k p.2 x)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Z : Type u) (_ : MetricSpace Z) (_ : CompleteSpace Z) (_ : SeparableSpace Z)
        (_ : MeasurableSpace Z) (_ : BorelSpace Z) (i : ∀ n, X (φ n) → Z),
        (∀ n, Isometry (i n)) ∧
        ∃ (κ : ∀ k, Kernel (D k) Z) (_ : ∀ k, IsMarkovKernel (κ k)), ∀ k,
          LipschitzWith 1 (fun x =>
            WassersteinOne.ofProbabilityMeasure ((κ k) x).toProbabilityMeasure) ∧
          ∀ x, Tendsto (fun n => wassersteinOnePrimal
            ((μ k (φ n) x).map (i n)) ((κ k) x).toProbabilityMeasure) atTop (𝓝 0) := by
  let d (k : ℕ) := denseSeq (D k)
  let q (j n : ℕ) := μ (Nat.unpair j).1 n (d (Nat.unpair j).1 (Nat.unpair j).2)
  obtain ⟨φ, hφ, Z, mZ, cZ, sZ, bZ, BZ, i, hi, ρ, hρ⟩ :=
    exists_subsequence_simultaneous_realization X q e
      (fun j => hcost (Nat.unpair j).1 (d (Nat.unpair j).1 (Nat.unpair j).2))
  have hex : ∀ k, ∃ (κ : Kernel (D k) Z) (_ : IsMarkovKernel κ),
      LipschitzWith 1 (fun x => WassersteinOne.ofProbabilityMeasure (κ x).toProbabilityMeasure) ∧
      ∀ x, Tendsto (fun n => wassersteinOnePrimal ((μ k (φ n) x).map (i n))
        (κ x).toProbabilityMeasure) atTop (𝓝 0) := by
    intro k
    apply Kernel.exists_limit_of_dense_wassersteinOne (denseRange_denseSeq (D k))
      (fun n x => (μ k (φ n) x).map (i n))
    · intro n x y
      change wassersteinOnePrimal ((μ k (φ n) x).map (i n)) ((μ k (φ n) y).map (i n)) ≤
        (1 : ℝ≥0∞) * edist x y
      exact (wassersteinOnePrimal_map_le _ _ (hi n).lipschitzWith).trans
        (mul_le_mul le_rfl (hμ k (φ n) x y) bot_le bot_le)
    · rintro x ⟨j, rfl⟩
      let C (p : ℕ × ℕ) : Prop := Tendsto (fun n => wassersteinOnePrimal
        ((μ p.1 (φ n) (d p.1 p.2)).map (i n)) (ρ (Nat.pair k j))) atTop (𝓝 0)
      have hh : C (Nat.unpair (Nat.pair k j)) := hρ (Nat.pair k j)
      rw [Nat.unpair_pair] at hh
      have hh' : Tendsto (fun n => WassersteinOne.ofProbabilityMeasure
          ((μ k (φ n) (denseSeq (D k) j)).map (i n))) atTop
          (𝓝 (WassersteinOne.ofProbabilityMeasure (ρ (Nat.pair k j)))) :=
        tendsto_iff_edist_tendsto_0.mpr hh
      exact hh'.cauchySeq
  choose κ hκ hlim using hex
  exact ⟨φ, hφ, Z, mZ, cZ, sZ, bZ, BZ, i, hi, κ, hκ, hlim⟩
end Metric.CommonEmbedding
