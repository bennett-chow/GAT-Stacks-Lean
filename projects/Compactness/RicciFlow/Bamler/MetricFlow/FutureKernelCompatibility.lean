/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FutureKernelRealization
import RicciFlow.Bamler.MetricFlow.KernelLimitComposition
/-! # Compatible limiting kernels from countably many old terminal slices -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
/-- The common limiting kernels at a missing time can be chosen with exact
reproduction through every ordered pair of the approaching old terminal slices.
The original spatial contraction, sharp concentration and primal W1 limits remain. -/
theorem ConjugateHeatFlow.exists_compatible_common_future_kernel_limits
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (ν : F.ConjugateHeatFlow)
    (hfin : ∀ t, metricVariance (ν.probability t : Measure (F.Slice t))
      (ν.probability t) ≠ ∞)
    {s : ℕ → I} (hs : Antitone s) {a : ℝ} (haI : a ∉ I)
    (ht : Tendsto (fun n => (s n : ℝ)) atTop (𝓝 a)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Z : Type u) (_ : MetricSpace Z) (_ : CompleteSpace Z) (_ : SeparableSpace Z)
        (_ : MeasurableSpace Z) (_ : BorelSpace Z) (i : ∀ n, F.Slice (s (φ n)) → Z),
        (∀ n, Isometry (i n)) ∧
        ∃ (κ : ∀ k, Kernel (F.Slice (s k)) Z) (_ : ∀ k, IsMarkovKernel (κ k)), (∀ k,
          LipschitzWith 1 (fun x =>
            WassersteinOne.ofProbabilityMeasure ((κ k) x).toProbabilityMeasure) ∧
          (∀ x y, metricVariance ((κ k) x) ((κ k) y) ≤
            edist x y ^ 2 + ENNReal.ofReal ((H : ℝ) * ((s k : ℝ) - a))) ∧
          ∃ (N : ℕ) (hN : ∀ n, N ≤ n → s (φ n) ≤ s k), ∀ x,
            Tendsto (fun n => wassersteinOnePrimal
              ((F.kernelProbability (s (φ (n + N))) (s k)
                (hN (n + N) (Nat.le_add_left N n)) x).map (i (n + N)))
              ((κ k) x).toProbabilityMeasure) atTop (𝓝 0)) ∧
          ∀ j k (hjk : s j ≤ s k), κ j ∘ₖ F.kernel (s j) (s k) hjk = κ k := by
  obtain ⟨φ, hφ, Z, mZ, cZ, sZ, bZ, BZ, i, hi, κ, hκ, hlim⟩ :=
    ν.exists_common_future_kernel_limits F hF hfin hs haI ht
  refine ⟨φ, hφ, Z, mZ, cZ, sZ, bZ, BZ, i, hi, κ, hκ, hlim, fun j k hjk => ?_⟩
  apply F.kernel_limit_comp_of_tails hjk (fun n => s (φ n)) i
    (fun n => (hi n).continuous.measurable) (κ j) (κ k)
  · obtain ⟨N, hN, hj⟩ := (hlim j).2.2
    exact ⟨N, hN, fun x => tendsto_of_wassersteinOnePrimal_tendsto_zero (hj x)⟩
  · obtain ⟨N, hN, hk⟩ := (hlim k).2.2
    exact ⟨N, hN, fun x => tendsto_of_wassersteinOnePrimal_tendsto_zero (hk x)⟩
end Bamler.MetricFlow
