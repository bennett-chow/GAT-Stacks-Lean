/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FutureAmbientFamily
import RicciFlow.Bamler.MetricFlow.FutureKernelVariance
import RicciFlow.Bamler.MetricFlow.Transport
import RicciFlow.MeasureTheory.GromovWassersteinOne.OrderedPairFamily
import RicciFlow.MeasureTheory.GromovWassersteinOne.KernelRealization
/-! # Common limiting kernels from countably many future terminal slices
One complete separable ambient and one isometric subsequence work for every
point in every terminal slice of the approaching sequence. The kernels are
measurable Markov kernels. Compatibility, common support and new-time flow
laws remain separate obligations.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
/-- At a missing right-limit time, actual limiting kernels from every slice
of the approaching sequence exist in one common complete separable ambient.
They are nonexpansive in primal W1 and retain the sharp concentration bound.
An explicit eventual threshold places
each convergent tail within the relevant terminal backward domain. -/
theorem ConjugateHeatFlow.exists_common_future_kernel_limits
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
        ∃ (κ : ∀ k, Kernel (F.Slice (s k)) Z) (_ : ∀ k, IsMarkovKernel (κ k)), ∀ k,
          LipschitzWith 1 (fun x =>
            WassersteinOne.ofProbabilityMeasure ((κ k) x).toProbabilityMeasure) ∧
          (∀ x y, metricVariance ((κ k) x) ((κ k) y) ≤
            edist x y ^ 2 + ENNReal.ofReal ((H : ℝ) * ((s k : ℝ) - a))) ∧
          ∃ (N : ℕ) (hN : ∀ n, N ≤ n → s (φ n) ≤ s k), ∀ x,
            Tendsto (fun n => wassersteinOnePrimal
              ((F.kernelProbability (s (φ (n + N))) (s k)
                (hN (n + N) (Nat.le_add_left N n)) x).map (i (n + N)))
              ((κ k) x).toProbabilityMeasure) atTop (𝓝 0) := by
  classical
  have ha (k : ℕ) : a < (s k : ℝ) := by
    have hk := (show Antitone (fun n => (s n : ℝ)) from hs).le_of_tendsto ht k
    exact lt_of_le_of_ne hk (fun he => haI (he ▸ (s k).property))
  obtain ⟨e, he⟩ := ν.exists_future_ambient_for_terminal_probabilities F hF hfin hs haI ht
  obtain ⟨f, hf⟩ := Metric.CommonEmbedding.exists_pairwise_family_of_ordered
    (fun n => F.Slice (s n)) e
  let μ (k n : ℕ) (x : F.Slice (s k)) : ProbabilityMeasure (F.Slice (s n)) :=
    if hn : s n ≤ s k then F.kernelProbability (s n) (s k) hn x else ν.probability (s n)
  have hμ : ∀ k n x y, wassersteinOnePrimal (μ k n x) (μ k n y) ≤ edist x y := by
    intro k n x y
    by_cases hn : s n ≤ s k
    · simpa only [μ, dite_eq_left hn] using
        F.wassersteinOnePrimal_kernel_le_edist (s n) (s k) hn x y
    · simp only [μ, dite_eq_right hn, wassersteinOnePrimal_self]
      exact bot_le
  have hcost : ∀ k x, Tendsto (fun p : ℕ × ℕ =>
      (f p.1 p.2).cost (μ k p.1 x) (μ k p.2 x)) atTop (𝓝 0) := by
    intro k x
    have hh := he (s k) (ha k) (Measure.dirac x).toProbabilityMeasure (by simp)
      (fun n => μ k n x) (fun n hn => by
        simp only [μ, dite_eq_left hn]
        change F.kernel (s n) (s k) hn x = F.kernel (s n) (s k) hn ∘ₘ Measure.dirac x
        exact (Measure.dirac_bind (F.kernel (s n) (s k) hn).measurable x).symm)
    exact hh.congr fun p => (hf (fun n => μ k n x) p).symm
  let : ∀ k, Nonempty (F.Slice (s k)) := fun k => (ν.probability (s k)).nonempty
  obtain ⟨φ, hφ, Z, mZ, cZ, sZ, bZ, BZ, i, hi, κ, hκ, hlim⟩ :=
    Metric.CommonEmbedding.exists_simultaneous_kernel_realization
      (fun n => F.Slice (s n)) (fun k => F.Slice (s k)) μ hμ f hcost
  refine ⟨φ, hφ, Z, mZ, cZ, sZ, bZ, BZ, i, hi, κ, hκ, fun k => ?_⟩
  have hN : ∀ n, k ≤ n → s (φ n) ≤ s k := fun n hn => hs (hn.trans (hφ.id_le n))
  have hk (x : F.Slice (s k)) : Tendsto (fun n => wassersteinOnePrimal
      ((F.kernelProbability (s (φ (n + k))) (s k)
        (hN (n + k) (Nat.le_add_left k n)) x).map (i (n + k)))
      ((κ k) x).toProbabilityMeasure) atTop (𝓝 0) := by
    have hh := ((hlim k).2 x).comp (tendsto_add_atTop_nat k)
    simpa only [Function.comp_def, μ, dite_eq_left (hN _ (Nat.le_add_left k _))] using hh
  refine ⟨(hlim k).1, ?_, k, hN, hk⟩
  intro x y
  exact F.metricVariance_of_kernel_limits_le hF (s k) (fun n => s (φ (n + k)))
    (fun n => hN (n + k) (Nat.le_add_left k n)) (fun n => (ha (φ (n + k))).le)
    (fun n => i (n + k)) (fun n => hi (n + k)) x y
    ((κ k) x).toProbabilityMeasure ((κ k) y).toProbabilityMeasure
    (tendsto_of_wassersteinOnePrimal_tendsto_zero (hk x))
    (tendsto_of_wassersteinOnePrimal_tendsto_zero (hk y))
end Bamler.MetricFlow
