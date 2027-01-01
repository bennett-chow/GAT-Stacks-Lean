/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.SupportConvergence
import RicciFlow.MeasureTheory.WassersteinOne.CauchyConvergence
import RicciFlow.Bamler.MetricFlow.CorrespondenceKernelLimitContraction
import RicciFlow.Probability.Kernel.WeakContinuity
import RicciFlow.MeasureTheory.WassersteinOne.Space
/-! # Actual Markov kernels from pointwise row convergence -/
universe u v w
/-! # Actual limiting Markov kernel on the terminal probability support -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace Bamler.MetricFlow.Correspondence
variable {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A : Set ℝ}
/-- Actual pointwise row-Cauchy control constructs a genuine Markov kernel on the
terminal support. Every point approximation converges to its row, and the row map
is nonexpanding in primal W1. No within-correspondence Cauchy hypothesis is used. -/
theorem exists_kernel_of_pointwise_row_cauchy
    (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    (s t : A) [CompleteSpace (C.Space s)] [SeparableSpace (C.Space s)]
    (hs : ∀ n, (s : ℝ) ∈ C.times n) (ht : ∀ n, (t : ℝ) ∈ C.times n)
    (hst : s ≤ t)
    {ρ : ProbabilityMeasure (C.Space t)}
    (hρ : Tendsto (fun n => ((μ n).probability ⟨t, C.subset_domain n (ht n)⟩).map
      (C.embedding n ⟨t, ht n⟩)) atTop (𝓝 ρ))
    (hc : ∀ (x : (ρ : Measure (C.Space t)).support)
      (xn : ∀ n, (F n).Slice ⟨t, C.subset_domain n (ht n)⟩),
      Tendsto (fun n => C.embedding n ⟨t, ht n⟩ (xn n)) atTop (𝓝 (x : C.Space t)) →
      CauchySeq (fun n => WassersteinOne.ofProbabilityMeasure (X := C.Space s)
        (((F n).kernelProbability ⟨s, C.subset_domain n (hs n)⟩
          ⟨t, C.subset_domain n (ht n)⟩ hst (xn n)).map
          (C.embedding n ⟨s, hs n⟩)))) :
    ∃ (κ : Kernel (ρ : Measure (C.Space t)).support (C.Space s)) (_ : IsMarkovKernel κ),
      LipschitzWith 1 (fun x => WassersteinOne.ofProbabilityMeasure (κ x).toProbabilityMeasure) ∧
      ∀ (x : (ρ : Measure (C.Space t)).support)
        (xn : ∀ n, (F n).Slice ⟨t, C.subset_domain n (ht n)⟩),
        Tendsto (fun n => C.embedding n ⟨t, ht n⟩ (xn n)) atTop (𝓝 (x : C.Space t)) →
        Tendsto (fun n => ((F n).kernelProbability
          ⟨s, C.subset_domain n (hs n)⟩ ⟨t, C.subset_domain n (ht n)⟩ hst (xn n)).map
            (C.embedding n ⟨s, hs n⟩)) atTop (𝓝 (κ x).toProbabilityMeasure) ∧
        Tendsto (fun n => wassersteinOnePrimal
          (((F n).kernelProbability ⟨s, C.subset_domain n (hs n)⟩
            ⟨t, C.subset_domain n (ht n)⟩ hst (xn n)).map (C.embedding n ⟨s, hs n⟩))
          (κ x).toProbabilityMeasure) atTop (𝓝 0) := by
  have happ (x : (ρ : Measure (C.Space t)).support) :
      ∃ xn : ∀ n, (F n).Slice ⟨t, C.subset_domain n (ht n)⟩,
        Tendsto (fun n => C.embedding n ⟨t, ht n⟩ (xn n)) atTop (𝓝 (x : C.Space t)) :=
    exists_tendsto_points_of_mem_support_map_limit
      (fun n => (μ n).probability ⟨t, C.subset_domain n (ht n)⟩)
      (fun n => C.embedding n ⟨t, ht n⟩) (fun n => C.measurable_embedding n ⟨t, ht n⟩)
      hρ x.property
  choose xn hxn using happ
  have hlim (x : (ρ : Measure (C.Space t)).support) :=
    exists_tendsto_wassersteinOnePrimal_of_cauchy _
      (EMetric.cauchySeq_iff.mp (hc x (xn x) (hxn x)))
  choose p hpweak hpW using hlim
  have hpcon (x y : (ρ : Measure (C.Space t)).support) :
      wassersteinOnePrimal (p x) (p y) ≤ edist x y :=
    C.wassersteinOnePrimal_limit_kernels_le_edist s t hs ht hst
      (xn x) (xn y) (hxn x) (hxn y) (hpweak x) (hpweak y)
  let pW (x : (ρ : Measure (C.Space t)).support) := WassersteinOne.ofProbabilityMeasure (p x)
  have hpL : LipschitzWith 1 pW := by
    intro x y
    change wassersteinOnePrimal (p x) (p y) ≤ (1 : ℝ≥0∞) * edist x y
    simpa only [one_mul] using hpcon x y
  have hpcont : Continuous p := WassersteinOne.continuous_toProbabilityMeasure.comp hpL.continuous
  let κ := Kernel.ofContinuousProbability p hpcont
  refine ⟨κ, inferInstance, hpL, ?_⟩
  intro x yn hyn
  obtain ⟨ν, hν, hνW⟩ :=
    exists_tendsto_wassersteinOnePrimal_of_cauchy _
      (EMetric.cauchySeq_iff.mp (hc x yn hyn))
  have he : ν = p x := C.limit_kernel_independent_of_approximating_points s t hs ht hst
    yn (xn x) hyn (hxn x) hν (hpweak x)
  subst ν
  exact ⟨hν, hνW⟩
end Bamler.MetricFlow.Correspondence
