/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceCofinalKernelLimits
import RicciFlow.Bamler.MetricFlow.CorrespondenceEventualProbabilityLimit
import RicciFlow.Bamler.MetricFlow.CorrespondenceSupportKernel
/-! # Actual limiting kernels independent of the chosen valid tail -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
universe u v
variable {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A J : Set ℝ}
private theorem exists_limit_kernel_between_supports_on_tail
    (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    (s t : A) [CompleteSpace (C.Space s)] [SeparableSpace (C.Space s)]
    [SeparableSpace (C.Space t)]
    (N : ℕ) (hs : ∀ n, (s : ℝ) ∈ C.times (n + N))
    (ht : ∀ n, (t : ℝ) ∈ C.times (n + N))
    (hst : s ≤ t) (hsJ : (s : ℝ) ∈ J) (htJ : (t : ℝ) ∈ J)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      C.fDistanceWithin i j (μ i) (μ j) J ≤ ENNReal.ofReal ε)
    {ρ : ProbabilityMeasure (C.Space t)} {σ : ProbabilityMeasure (C.Space s)}
    (hρ : Tendsto (fun n => wassersteinOnePrimal
        (((μ (n + N)).probability ⟨t, C.subset_domain (n + N) (ht n)⟩).map
          (C.embedding (n + N) ⟨t, ht n⟩)) ρ) atTop (𝓝 0))
    (hσ : Tendsto (fun n => ((μ (n + N)).probability
        ⟨s, C.subset_domain (n + N) (hs n)⟩).map
          (C.embedding (n + N) ⟨s, hs n⟩)) atTop (𝓝 σ)) :
    ∃ (β : Kernel (ρ : Measure (C.Space t)).support (σ : Measure (C.Space s)).support)
      (_ : IsMarkovKernel β),
      LipschitzWith 1 (fun x => WassersteinOne.ofProbabilityMeasure (β x).toProbabilityMeasure) ∧
      (β ∘ₘ (ρ.onSupport : Measure _)) = (σ.onSupport : Measure _) ∧
      ∀ (x : (ρ : Measure (C.Space t)).support)
        (xn : ∀ n, (F (n + N)).Slice ⟨t, C.subset_domain (n + N) (ht n)⟩),
        Tendsto (fun n => C.embedding (n + N) ⟨t, ht n⟩ (xn n)) atTop (𝓝 (x : C.Space t)) →
        Tendsto (fun n => wassersteinOnePrimal
          (((F (n + N)).kernelProbability ⟨s, C.subset_domain (n + N) (hs n)⟩
            ⟨t, C.subset_domain (n + N) (ht n)⟩ hst (xn n)).map
              (C.embedding (n + N) ⟨s, hs n⟩))
          ((β x).toProbabilityMeasure.map Subtype.val)) atTop (𝓝 0) := by
  let : CompleteSpace ((C.reindex (fun n => n + N)).Space s) :=
    inferInstanceAs (CompleteSpace (C.Space s))
  let : SeparableSpace ((C.reindex (fun n => n + N)).Space s) :=
    inferInstanceAs (SeparableSpace (C.Space s))
  let : SeparableSpace ((C.reindex (fun n => n + N)).Space t) :=
    inferInstanceAs (SeparableSpace (C.Space t))
  exact (C.reindex (fun n => n + N)).exists_limit_kernel_between_supports
    (fun n => μ (n + N)) s t hs ht hst hsJ htJ
    (C.fDistanceWithin_cauchy_reindex_of_tendsto μ hc
      (fun n => n + N) (tendsto_add_atTop_nat N)) hρ hσ

/-- Construct one actual nonexpanding Markov kernel between distinguished limit
supports at eventually embedded retained times. It reproduces the canonical
support probabilities, and every actual terminal point approximation along
EVERY valid offset tail gives transport convergence to its included row. -/
theorem exists_limit_kernel_between_supports_of_eventual_embeddings
    (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    (s t : A) [CompleteSpace (C.Space s)] [SeparableSpace (C.Space s)]
    [SeparableSpace (C.Space t)]
    (hs : ∀ᶠ n in atTop, (s : ℝ) ∈ C.times n)
    (ht : ∀ᶠ n in atTop, (t : ℝ) ∈ C.times n)
    (hst : s ≤ t) (hsJ : (s : ℝ) ∈ J) (htJ : (t : ℝ) ∈ J)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      C.fDistanceWithin i j (μ i) (μ j) J ≤ ENNReal.ofReal ε)
    {ρ : ProbabilityMeasure (C.Space t)} {σ : ProbabilityMeasure (C.Space s)}
    (hρ : ∀ (N : ℕ) (hN : ∀ n, (t : ℝ) ∈ C.times (n + N)),
      Tendsto (fun n => wassersteinOnePrimal
        (((μ (n + N)).probability ⟨t, C.subset_domain (n + N) (hN n)⟩).map
          (C.embedding (n + N) ⟨t, hN n⟩)) ρ) atTop (𝓝 0))
    (hσ : ∀ (N : ℕ) (hN : ∀ n, (s : ℝ) ∈ C.times (n + N)),
      Tendsto (fun n => ((μ (n + N)).probability
        ⟨s, C.subset_domain (n + N) (hN n)⟩).map
          (C.embedding (n + N) ⟨s, hN n⟩)) atTop (𝓝 σ)) :
    ∃ (β : Kernel (ρ : Measure (C.Space t)).support (σ : Measure (C.Space s)).support)
      (_ : IsMarkovKernel β),
      LipschitzWith 1 (fun x => WassersteinOne.ofProbabilityMeasure (β x).toProbabilityMeasure) ∧
      (β ∘ₘ (ρ.onSupport : Measure _)) = (σ.onSupport : Measure _) ∧
      ∀ (N : ℕ) (hsN : ∀ n, (s : ℝ) ∈ C.times (n + N))
        (htN : ∀ n, (t : ℝ) ∈ C.times (n + N))
        (x : (ρ : Measure (C.Space t)).support)
        (xn : ∀ n, (F (n + N)).Slice ⟨t, C.subset_domain (n + N) (htN n)⟩),
        Tendsto (fun n => C.embedding (n + N) ⟨t, htN n⟩ (xn n)) atTop (𝓝 (x : C.Space t)) →
        Tendsto (fun n => wassersteinOnePrimal
          (((F (n + N)).kernelProbability ⟨s, C.subset_domain (n + N) (hsN n)⟩
            ⟨t, C.subset_domain (n + N) (htN n)⟩ hst (xn n)).map
              (C.embedding (n + N) ⟨s, hsN n⟩))
          ((β x).toProbabilityMeasure.map Subtype.val)) atTop (𝓝 0) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hs.and ht)
  have hs₀ (n : ℕ) : (s : ℝ) ∈ C.times (n + N₀) := (hN₀ _ (by omega)).1
  have ht₀ (n : ℕ) : (t : ℝ) ∈ C.times (n + N₀) := (hN₀ _ (by omega)).2
  have hρ₀ : Tendsto (fun n => ((μ (n + N₀)).probability
      ⟨t, C.subset_domain (n + N₀) (ht₀ n)⟩).map
        (C.embedding (n + N₀) ⟨t, ht₀ n⟩)) atTop (𝓝 ρ) :=
    tendsto_of_wassersteinOnePrimal_tendsto_zero (X := C.Space t) (hρ N₀ ht₀)
  have happ₀ (x : (ρ : Measure (C.Space t)).support) :
      ∃ yn : ∀ n, (F (n + N₀)).Slice ⟨t, C.subset_domain (n + N₀) (ht₀ n)⟩,
      Tendsto (fun n => C.embedding (n + N₀) ⟨t, ht₀ n⟩ (yn n)) atTop (𝓝 (x : C.Space t)) :=
    exists_tendsto_points_of_mem_support_map_limit
      (fun n => (μ (n + N₀)).probability ⟨t, C.subset_domain (n + N₀) (ht₀ n)⟩)
      (fun n => C.embedding (n + N₀) ⟨t, ht₀ n⟩)
      (fun n => C.measurable_embedding (n + N₀) ⟨t, ht₀ n⟩) hρ₀ x.property
  obtain ⟨β, hβ, hβL, hrepro, hlim⟩ :=
    exists_limit_kernel_between_supports_on_tail C μ s t N₀ hs₀ ht₀ hst hsJ htJ
      hc (hρ N₀ ht₀) (hσ N₀ hs₀)
  let : IsMarkovKernel β := hβ
  refine ⟨β, hβ, hβL, hrepro, ?_⟩
  intro N hsN htN x xn hxn
  let : IsProbabilityMeasure (β x) := hβ.isProbabilityMeasure x
  obtain ⟨yn, hyn⟩ := happ₀ x
  have hbase : Tendsto (fun n => wassersteinOnePrimal
      (((F (n + N₀)).kernelProbability ⟨s, C.subset_domain (n + N₀) (hs₀ n)⟩
        ⟨t, C.subset_domain (n + N₀) (ht₀ n)⟩ hst (yn n)).map
          (C.embedding (n + N₀) ⟨s, hs₀ n⟩))
      ((β x).toProbabilityMeasure.map Subtype.val)) atTop (𝓝 0) := hlim x yn hyn
  exact C.tendsto_kernel_rows_of_cofinal_supported_limit μ s t
    (fun n => n + N₀) (fun n => n + N) (tendsto_add_atTop_nat N₀) (tendsto_add_atTop_nat N)
    hs₀ ht₀ hsN htN hst hsJ htJ hc (ρ := ρ) hρ₀ (x := (x : C.Space t))
    x.property yn xn hyn hxn (ν := (β x).toProbabilityMeasure.map Subtype.val) hbase
end Bamler.MetricFlow.Correspondence
