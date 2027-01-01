/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FutureKernelRealization
import RicciFlow.Bamler.MetricFlow.FutureKernelExtension
/-! # One ambient with limiting kernels from all future old terminal slices
The restricted-domain form only assumes a reference conjugate probability flow
on its own subdomain. The constructed kernels also cover original terminal
times outside that reference domain.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
/-- One common ambient carries actual limiting kernels from every old terminal
time above a missing time, with reproduction, primal W1 convergence, contraction
and sharp concentration. -/
theorem ConjugateHeatFlow.exists_all_future_kernel_limits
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
          ∀ S T (hST : S.1 ≤ T.1), K S ∘ₖ F.kernel S.1 T.1 hST = K T := by
  obtain ⟨φ, hφ, Z, mZ, cZ, sZ, bZ, BZ, i, hi, κ, hκ, hlim⟩ :=
    ν.exists_common_future_kernel_limits F hF hfin hs haI ht
  have ha (k : ℕ) : a ≤ (s k : ℝ) :=
    (show Antitone (fun n => (s n : ℝ)) from hs).le_of_tendsto ht k
  obtain ⟨K, hK, hrows, hcomp, _⟩ := F.exists_future_kernel_extension hF
    (fun n => s (φ n)) (fun n => ha (φ n)) s ht i hi κ (fun k => by
      obtain ⟨N, hN, hk⟩ := (hlim k).2.2
      exact ⟨N, hN, fun x => tendsto_of_wassersteinOnePrimal_tendsto_zero (hk x)⟩)
  exact ⟨φ, hφ, Z, mZ, cZ, sZ, bZ, BZ, i, hi, K, hK, hrows, hcomp⟩
end Bamler.MetricFlow
namespace Bamler.MetricFlow
/-- A reference conjugate flow on a subdomain suffices to construct limiting
kernels from every original future terminal time. No extension of the reference
probability flow to the full original time domain is assumed. -/
theorem ConjugateHeatFlow.exists_all_future_kernel_limits_of_restrict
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
          ∀ S T (hST : S.1 ≤ T.1), K S ∘ₖ F.kernel S.1 T.1 hST = K T := by
  let sJ (n : ℕ) : J := ⟨s n, hsJ n⟩
  have hsJanti : Antitone sJ := fun m n hmn => hs hmn
  obtain ⟨φ, hφ, Z, mZ, cZ, sZ, bZ, BZ, i, hi, κ, hκ, hlim⟩ :=
    ν.exists_common_future_kernel_limits (F.restrict hJI) (hF.restrict F hJI)
      hfin hsJanti (fun h => haI (hJI h)) ht
  have ha (k : ℕ) : a ≤ (s k : ℝ) :=
    (show Antitone (fun n => (s n : ℝ)) from hs).le_of_tendsto ht k
  let κ' : ∀ k, Kernel (F.Slice (s k)) Z := fun k => κ k
  have : ∀ k, IsMarkovKernel (κ' k) := fun k => hκ k
  obtain ⟨K, hK, hrows, hcomp, _⟩ := F.exists_future_kernel_extension hF
    (fun n => s (φ n)) (fun n => ha (φ n)) s ht i hi κ' (fun k => by
      obtain ⟨N, hN, hk⟩ := (hlim k).2.2
      exact ⟨N, hN, fun x => tendsto_of_wassersteinOnePrimal_tendsto_zero (hk x)⟩)
  exact ⟨φ, hφ, Z, mZ, cZ, sZ, bZ, BZ, i, hi, K, hK, hrows, hcomp⟩
end Bamler.MetricFlow
