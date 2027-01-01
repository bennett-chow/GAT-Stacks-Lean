/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.AllFutureKernelRealization
import RicciFlow.Bamler.MetricFlow.KernelLimitGaussian
/-! # Actual all-old-terminal limiting kernels with Gaussian regularization
The positive-parameter restricted law is included together with the existing
transport, concentration and reproduction properties. The reference conjugate
flow need only be defined on its own subdomain.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
/-- The same produced common ambient and all-original-terminal kernels satisfy
positive-parameter Gaussian regularization, exact reproduction, spatial
contraction, sharp concentration and primal W1 convergence. -/
theorem ConjugateHeatFlow.exists_all_future_kernel_limits_gaussian_of_restrict
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    {J : Set ℝ} (hJI : J ⊆ I) (ν : (F.restrict hJI).ConjugateHeatFlow)
    (hfin : ∀ t, metricVariance (ν.probability t : Measure ((F.restrict hJI).Slice t))
      (ν.probability t) ≠ ∞)
    {s : ℕ → I} (hsJ : ∀ n, (s n : ℝ) ∈ J) (hs : Antitone s) {a : ℝ} (haI : a ∉ I)
    (ht : Tendsto (fun n => (s n : ℝ)) atTop (𝓝 a)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Z : Type u) (_ : MetricSpace Z) (_ : CompleteSpace Z) (_ : SeparableSpace Z)
        (_ : MeasurableSpace Z) (_ : BorelSpace Z) (i : ∀ n, F.Slice (s (φ n)) → Z),
        (∀ n, Isometry (i n)) ∧
        ∃ (K : ∀ T : {t : I // a < (t : ℝ)}, Kernel (F.Slice T.1) Z)
          (_ : ∀ T, IsMarkovKernel (K T)),
          (∀ T, LipschitzWith 1 (fun x =>
            WassersteinOne.ofProbabilityMeasure ((K T) x).toProbabilityMeasure) ∧
            (∀ x y, metricVariance ((K T) x) ((K T) y) ≤
              edist x y ^ 2 + ENNReal.ofReal ((H : ℝ) * ((T.1 : ℝ) - a))) ∧
            ∃ (N : ℕ) (hN : ∀ n, N ≤ n → s (φ n) ≤ T.1), ∀ x,
              Tendsto (fun n => wassersteinOnePrimal
                ((F.kernelProbability (s (φ (n + N))) T.1
                  (hN (n + N) (Nat.le_add_left N n)) x).map (i (n + N)))
                ((K T) x).toProbabilityMeasure) atTop (𝓝 0)) ∧
          (∀ S T (hST : S.1 ≤ T.1), K S ∘ₖ F.kernel S.1 T.1 hST = K T) ∧
          ∀ T (τ : ℝ≥0), 0 < τ → ∀ f : Z → ℝ, LipschitzWith (NNReal.sqrt τ)⁻¹ f →
            ∃ g : F.Slice T.1 → ℝ,
              LipschitzWith (NNReal.sqrt (Real.toNNReal ((T.1 : ℝ) - a) + τ))⁻¹ g ∧
              ∀ x, (∫ z, gaussianProfile (f z) ∂K T x) = gaussianProfile (g x) := by
  obtain ⟨φ, hφ, Z, mZ, cZ, sZ, bZ, BZ, i, hi, K, hK, hrows, hcomp⟩ :=
    ν.exists_all_future_kernel_limits_of_restrict F hF hJI hfin hsJ hs haI ht
  refine ⟨φ, hφ, Z, mZ, cZ, sZ, bZ, BZ, i, hi, K, hK, hrows, hcomp, ?_⟩
  intro T τ hτ f hf
  apply F.restricted_gaussianLaw_of_kernel_limit_tail T.1 (fun n => s (φ n)) T.property
    (ht.comp hφ.tendsto_atTop) i hi (K T) ?_ τ hτ f hf
  obtain ⟨N, hN, hlim⟩ := (hrows T).2.2
  exact ⟨N, hN, fun x => tendsto_of_wassersteinOnePrimal_tendsto_zero (hlim x)⟩
end Bamler.MetricFlow
