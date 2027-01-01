/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondencePointwiseKernel
import RicciFlow.Bamler.MetricFlow.CorrespondenceKernelMixtureLimit
import RicciFlow.Probability.Kernel.ContinuousSupport
import RicciFlow.MeasureTheory.Measure.ProbabilitySupport
/-! # Exact reproduction for pointwise limit kernels -/
universe u v w
/-! # Actual supported backward kernels and distinguished reproduction -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace Bamler.MetricFlow.Correspondence
variable {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A : Set ℝ}
/-- Actual row-Cauchy control and W1 convergence of the terminal distinguished
probability give an actual Markov kernel with exact reproduction, supported rows,
and convergence for every terminal point approximation. -/
theorem exists_supported_kernel_of_pointwise_row_cauchy
    (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    (s t : A) [CompleteSpace (C.Space s)] [SeparableSpace (C.Space s)]
    [SeparableSpace (C.Space t)]
    (hs : ∀ n, (s : ℝ) ∈ C.times n) (ht : ∀ n, (t : ℝ) ∈ C.times n)
    (hst : s ≤ t)
    {ρ : ProbabilityMeasure (C.Space t)} {σ : ProbabilityMeasure (C.Space s)}
    (hρW : Tendsto (fun n => wassersteinOnePrimal
      (((μ n).probability ⟨t, C.subset_domain n (ht n)⟩).map
        (C.embedding n ⟨t, ht n⟩)) ρ) atTop (𝓝 0))
    (hσ : Tendsto (fun n => ((μ n).probability ⟨s, C.subset_domain n (hs n)⟩).map
      (C.embedding n ⟨s, hs n⟩)) atTop (𝓝 σ))
    (hc : ∀ (x : (ρ : Measure (C.Space t)).support)
      (xn : ∀ n, (F n).Slice ⟨t, C.subset_domain n (ht n)⟩),
      Tendsto (fun n => C.embedding n ⟨t, ht n⟩ (xn n)) atTop (𝓝 (x : C.Space t)) →
      CauchySeq (fun n => WassersteinOne.ofProbabilityMeasure (X := C.Space s)
        (((F n).kernelProbability ⟨s, C.subset_domain n (hs n)⟩
          ⟨t, C.subset_domain n (ht n)⟩ hst (xn n)).map
          (C.embedding n ⟨s, hs n⟩)))) :
    ∃ (κ : Kernel (ρ : Measure (C.Space t)).support (C.Space s)) (_ : IsMarkovKernel κ),
      LipschitzWith 1 (fun x => WassersteinOne.ofProbabilityMeasure (κ x).toProbabilityMeasure) ∧
      (κ ∘ₘ (ρ.onSupport : Measure _)) = (σ : Measure (C.Space s)) ∧
      (∀ x, (κ x).support ⊆ (σ : Measure (C.Space s)).support) ∧
      ∀ (x : (ρ : Measure (C.Space t)).support)
        (xn : ∀ n, (F n).Slice ⟨t, C.subset_domain n (ht n)⟩),
        Tendsto (fun n => C.embedding n ⟨t, ht n⟩ (xn n)) atTop (𝓝 (x : C.Space t)) →
        Tendsto (fun n => wassersteinOnePrimal
          (((F n).kernelProbability ⟨s, C.subset_domain n (hs n)⟩
            ⟨t, C.subset_domain n (ht n)⟩ hst (xn n)).map (C.embedding n ⟨s, hs n⟩))
          (κ x).toProbabilityMeasure) atTop (𝓝 0) := by
  have hρ : Tendsto (fun n => ((μ n).probability ⟨t, C.subset_domain n (ht n)⟩).map
      (C.embedding n ⟨t, ht n⟩)) atTop (𝓝 ρ) :=
    tendsto_of_wassersteinOnePrimal_tendsto_zero (X := C.Space t) hρW
  obtain ⟨κ, hκ, hκL, hκlim⟩ :=
    C.exists_kernel_of_pointwise_row_cauchy μ s t hs ht hst hρ hc
  let : IsMarkovKernel κ := hκ
  have ha (x : (ρ : Measure (C.Space t)).support) :
      ∃ xn : ∀ n, (F n).Slice ⟨t, C.subset_domain n (ht n)⟩,
        Tendsto (fun n => C.embedding n ⟨t, ht n⟩ (xn n)) atTop (𝓝 (x : C.Space t)) ∧
        Tendsto (fun n => ((F n).kernelProbability
          ⟨s, C.subset_domain n (hs n)⟩ ⟨t, C.subset_domain n (ht n)⟩ hst (xn n)).map
            (C.embedding n ⟨s, hs n⟩)) atTop (𝓝 (κ x).toProbabilityMeasure) := by
    obtain ⟨xn, hxn⟩ := exists_tendsto_points_of_mem_support_map_limit
      (fun n => (μ n).probability ⟨t, C.subset_domain n (ht n)⟩)
      (fun n => C.embedding n ⟨t, ht n⟩) (fun n => C.measurable_embedding n ⟨t, ht n⟩)
      hρ x.property
    exact ⟨xn, hxn, (hκlim x xn hxn).1⟩
  have hm := C.tendsto_mapped_kernel_mixtures s t hs ht hst
    (fun n => (μ n).probability ⟨t, C.subset_domain n (ht n)⟩)
    ρ.onSupport Subtype.val isometry_subtype_coe κ
    (by simpa only [onSupport_map_subtype] using hρW) ha
  have he (n : ℕ) :
      (((F n).kernel ⟨s, C.subset_domain n (hs n)⟩
        ⟨t, C.subset_domain n (ht n)⟩ hst ∘ₘ
        ((μ n).probability ⟨t, C.subset_domain n (ht n)⟩ : Measure _)).toProbabilityMeasure.map
          (C.embedding n ⟨s, hs n⟩)) =
      ((μ n).probability ⟨s, C.subset_domain n (hs n)⟩).map
        (C.embedding n ⟨s, hs n⟩) := by
    congr 1
    apply Subtype.ext
    exact ((μ n).reproduction _ _ hst).symm
  have hprob : (κ ∘ₘ (ρ.onSupport : Measure _)).toProbabilityMeasure = σ :=
    tendsto_nhds_unique (hm.congr he) hσ
  have hrepro : (κ ∘ₘ (ρ.onSupport : Measure _)) = (σ : Measure (C.Space s)) :=
    congrArg (fun q : ProbabilityMeasure (C.Space s) => (q : Measure (C.Space s))) hprob
  refine ⟨κ, hκ, hκL, hrepro, ?_, fun x xn hxn => (hκlim x xn hxn).2⟩
  intro x
  have hcont : Continuous (fun x => (κ x).toProbabilityMeasure) :=
    WassersteinOne.continuous_toProbabilityMeasure.comp hκL.continuous
  have hx : x ∈ (ρ.onSupport : Measure (ρ : Measure (C.Space t)).support).support := by
    have hfull : (ρ.onSupport : Measure (ρ : Measure (C.Space t)).support).support = univ :=
      Measure.support_eq_univ
    exact Set.eq_univ_iff_forall.mp hfull x
  have hsup := κ.support_row_subset_support_comp_of_continuous hcont
    (ρ.onSupport : Measure _) hx
  rwa [hrepro] at hsup
end Bamler.MetricFlow.Correspondence
