/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondencePointwiseReproduction
import RicciFlow.Probability.Kernel.SupportLift
import RicciFlow.MeasureTheory.WassersteinOne.IsometryAmbient
/-! # Pointwise kernels between actual probability supports -/
universe u v w
/-! # Actual limit kernels between distinguished support carriers -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
variable {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A : Set ℝ}
/-- Construct an actual nonexpanding Markov kernel between the canonical support
carriers of two distinguished probability limits. It reproduces their support
probabilities exactly, and every actual terminal point approximation has the
original ambient backward rows converging in transport to the included limit row. -/
theorem exists_kernel_between_supports_of_pointwise_row_cauchy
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
    ∃ (β : Kernel (ρ : Measure (C.Space t)).support (σ : Measure (C.Space s)).support)
      (_ : IsMarkovKernel β),
      LipschitzWith 1 (fun x => WassersteinOne.ofProbabilityMeasure (β x).toProbabilityMeasure) ∧
      (β ∘ₘ (ρ.onSupport : Measure _)) = (σ.onSupport : Measure _) ∧
      ∀ (x : (ρ : Measure (C.Space t)).support)
        (xn : ∀ n, (F n).Slice ⟨t, C.subset_domain n (ht n)⟩),
        Tendsto (fun n => C.embedding n ⟨t, ht n⟩ (xn n)) atTop (𝓝 (x : C.Space t)) →
        Tendsto (fun n => wassersteinOnePrimal
          (((F n).kernelProbability ⟨s, C.subset_domain n (hs n)⟩
            ⟨t, C.subset_domain n (ht n)⟩ hst (xn n)).map (C.embedding n ⟨s, hs n⟩))
          ((β x).toProbabilityMeasure.map Subtype.val)) atTop (𝓝 0) := by
  obtain ⟨κ, hκ, hκL, hrepro, hsupport, hlim⟩ :=
    C.exists_supported_kernel_of_pointwise_row_cauchy μ s t hs ht hst hρW hσ hc
  let : IsMarkovKernel κ := hκ
  obtain ⟨β, hβ, hmap⟩ := κ.exists_markov_lift_to_support σ hsupport
  let : IsMarkovKernel β := hβ
  have hprob (x : (ρ : Measure (C.Space t)).support) :
      (β x).toProbabilityMeasure.map Subtype.val = (κ x).toProbabilityMeasure :=
    Subtype.ext (hmap x)
  have hkernel : β.map Subtype.val = κ := by
    ext1 x
    exact (Kernel.map_apply β measurable_subtype_coe x).trans (hmap x)
  refine ⟨β, hβ, ?_, ?_, ?_⟩
  · intro x y
    change wassersteinOnePrimal (β x).toProbabilityMeasure (β y).toProbabilityMeasure ≤
      (1 : ℝ≥0∞) * edist x y
    rw [← wassersteinOnePrimal_map_eq_of_complete_source
      (β x).toProbabilityMeasure (β y).toProbabilityMeasure isometry_subtype_coe,
      hprob x, hprob y]
    exact hκL x y
  · apply (MeasurableEmbedding.subtype_coe
      (show MeasurableSet (σ : Measure (C.Space s)).support from
        Measure.isClosed_support.measurableSet)).map_injective
    have hσmap : (σ.onSupport : Measure (σ : Measure (C.Space s)).support).map
        Subtype.val = (σ : Measure (C.Space s)) :=
      congrArg (fun p : ProbabilityMeasure (C.Space s) => (p : Measure (C.Space s)))
        σ.onSupport_map_subtype
    calc
      (β ∘ₘ (ρ.onSupport : Measure _)).map Subtype.val =
          β.map Subtype.val ∘ₘ (ρ.onSupport : Measure _) :=
        Measure.map_comp _ β measurable_subtype_coe
      _ = κ ∘ₘ (ρ.onSupport : Measure _) :=
        congrArg (fun k : Kernel (ρ : Measure (C.Space t)).support (C.Space s) =>
          k ∘ₘ (ρ.onSupport : Measure (ρ : Measure (C.Space t)).support)) hkernel
      _ = (σ : Measure (C.Space s)) := hrepro
      _ = (σ.onSupport : Measure (σ : Measure (C.Space s)).support).map Subtype.val :=
        hσmap.symm
  · intro x xn hxn
    exact (hlim x xn hxn).congr (fun n => congrArg
      (fun q : ProbabilityMeasure (C.Space s) => wassersteinOnePrimal
        (((F n).kernelProbability ⟨s, C.subset_domain n (hs n)⟩
          ⟨t, C.subset_domain n (ht n)⟩ hst (xn n)).map (C.embedding n ⟨s, hs n⟩)) q)
      (hprob x).symm)
end Bamler.MetricFlow.Correspondence
