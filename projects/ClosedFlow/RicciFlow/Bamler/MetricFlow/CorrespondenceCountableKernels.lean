/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceCountableRows
import RicciFlow.Bamler.MetricFlow.CorrespondencePointwiseSupports
/-! # Simultaneous countable supported backward kernels -/
universe u v w
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory
  Set Filter TopologicalSpace Bamler
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
/-- One actual subsequence constructs actual nonexpanding Markov kernels between
both distinguished supports, simultaneously for countably many ordered time
pairs. They reproduce the distinguished probabilities exactly and receive EVERY
actual approximating terminal point sequence in primal W1. -/
theorem exists_subseq_kernels_between_supports_countable
    {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A : Set ℝ}
    (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    {ι : Type w} [Countable ι] (s t : ι → A)
    [∀ k, CompleteSpace (C.Space (s k))] [∀ k, SeparableSpace (C.Space (s k))]
    [∀ k, SeparableSpace (C.Space (t k))]
    (hs : ∀ k n, (s k : ℝ) ∈ C.times n) (ht : ∀ k n, (t k : ℝ) ∈ C.times n)
    (hst : ∀ k, s k ≤ t k) {H : NNReal} (hH : ∀ n, (F n).IsHConcentrated H)
    (ρs : ∀ k, ProbabilityMeasure (C.Space (s k)))
    (ρt : ∀ k, ProbabilityMeasure (C.Space (t k)))
    (hρs : ∀ k, Tendsto (fun n => ((μ n).probability ⟨s k, C.subset_domain n (hs k n)⟩).map
      (C.embedding n ⟨s k, hs k n⟩)) atTop (𝓝 (ρs k)))
    (hρt : ∀ k, Tendsto (fun n => wassersteinOnePrimal
      (((μ n).probability ⟨t k, C.subset_domain n (ht k n)⟩).map
        (C.embedding n ⟨t k, ht k n⟩)) (ρt k)) atTop (𝓝 0)) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∀ k,
      ∃ (β : Kernel (ρt k : Measure (C.Space (t k))).support
        (ρs k : Measure (C.Space (s k))).support) (_ : IsMarkovKernel β),
        LipschitzWith 1 (fun x => WassersteinOne.ofProbabilityMeasure
          (β x).toProbabilityMeasure) ∧
        (β ∘ₘ ((ρt k).onSupport : Measure _)) = ((ρs k).onSupport : Measure _) ∧
        ∀ (x : (ρt k : Measure (C.Space (t k))).support)
          (yn : ∀ n, (F (κ n)).Slice ⟨t k, C.subset_domain (κ n) (ht k (κ n))⟩),
          Tendsto (fun n => C.embedding (κ n) ⟨t k, ht k (κ n)⟩ (yn n))
            atTop (𝓝 (x : C.Space (t k))) →
          Tendsto (fun n => wassersteinOnePrimal
            (((F (κ n)).kernelProbability ⟨s k, C.subset_domain (κ n) (hs k (κ n))⟩
              ⟨t k, C.subset_domain (κ n) (ht k (κ n))⟩ (hst k) (yn n)).map
                (C.embedding (κ n) ⟨s k, hs k (κ n)⟩))
            ((β x).toProbabilityMeasure.map Subtype.val)) atTop (𝓝 0) := by
  have htweak (k : ι) := tendsto_of_wassersteinOnePrimal_tendsto_zero (X := C.Space (t k))
    (hρt k)
  obtain ⟨κ, hκ, hc⟩ := C.exists_subseq_cauchy_rows_countable_ordered μ s t hs ht hst hH
    ρs ρt hρs htweak
  refine ⟨κ, hκ, ?_⟩
  intro k
  let : CompleteSpace ((C.reindex κ).Space (s k)) :=
    inferInstanceAs (CompleteSpace (C.Space (s k)))
  let : SeparableSpace ((C.reindex κ).Space (s k)) :=
    inferInstanceAs (SeparableSpace (C.Space (s k)))
  let : SeparableSpace ((C.reindex κ).Space (t k)) :=
    inferInstanceAs (SeparableSpace (C.Space (t k)))
  exact (C.reindex κ).exists_kernel_between_supports_of_pointwise_row_cauchy
    (fun n => μ (κ n)) (s k) (t k) (fun n => hs k (κ n)) (fun n => ht k (κ n))
    (hst k) ((hρt k).comp hκ.tendsto_atTop) ((hρs k).comp hκ.tendsto_atTop) (hc k)
end Bamler.MetricFlow.Correspondence
