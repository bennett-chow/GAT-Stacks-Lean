/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceKernelMixtureLimit
import Mathlib.Probability.Kernel.Composition.CompMap
/-! # Composition of limiting kernels across varying source flows -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
universe u v w z q
variable {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A : Set ℝ}
/-- The old composition laws pass to actual limiting kernels by varying-source
mixture convergence. Intermediate rows converge in transport and direct rows
weakly along the same actual old terminal points. The earlier target needs only
a measurable embedding, and no topology on the final source is required. -/
theorem kernel_comp_of_varying_limits
    (C : Correspondence.{u, v} F A) (r s t : A) [SeparableSpace (C.Space s)]
    (hr : ∀ n, (r : ℝ) ∈ C.times n) (hs : ∀ n, (s : ℝ) ∈ C.times n)
    (ht : ∀ n, (t : ℝ) ∈ C.times n) (hrs : r ≤ s) (hst : s ≤ t)
    {X : Type w} [MeasurableSpace X]
    {Y : Type z} [MetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {U : Type q} [MeasurableSpace U]
    (i : X → C.Space r) (hi : MeasurableEmbedding i) (j : Y → C.Space s) (hj : Isometry j)
    (κ : Kernel Y X) [IsMarkovKernel κ] (β : Kernel U Y) [IsMarkovKernel β]
    (η : Kernel U X) [IsMarkovKernel η]
    (ha : ∀ y, ∃ yn : ∀ n, (F n).Slice ⟨s, C.subset_domain n (hs n)⟩,
      Tendsto (fun n => C.embedding n ⟨s, hs n⟩ (yn n)) atTop (𝓝 (j y)) ∧
      Tendsto (fun n => ((F n).kernelProbability
        ⟨r, C.subset_domain n (hr n)⟩ ⟨s, C.subset_domain n (hs n)⟩ hrs (yn n)).map
          (C.embedding n ⟨r, hr n⟩)) atTop (𝓝 ((κ y).toProbabilityMeasure.map i)))
    (hb : ∀ z, ∃ xn : ∀ n, (F n).Slice ⟨t, C.subset_domain n (ht n)⟩,
      Tendsto (fun n => wassersteinOnePrimal (((F n).kernelProbability
        ⟨s, C.subset_domain n (hs n)⟩ ⟨t, C.subset_domain n (ht n)⟩ hst (xn n)).map
          (C.embedding n ⟨s, hs n⟩)) ((β z).toProbabilityMeasure.map j)) atTop (𝓝 0) ∧
      Tendsto (fun n => ((F n).kernelProbability
        ⟨r, C.subset_domain n (hr n)⟩ ⟨t, C.subset_domain n (ht n)⟩ (hrs.trans hst)
          (xn n)).map (C.embedding n ⟨r, hr n⟩)) atTop
            (𝓝 ((η z).toProbabilityMeasure.map i))) :
    κ ∘ₖ β = η := by
  let K : Kernel Y (C.Space r) := κ.map i
  let : IsMarkovKernel K := Kernel.IsMarkovKernel.map κ hi.measurable
  have hmap (y : Y) : (K y).toProbabilityMeasure = (κ y).toProbabilityMeasure.map i := by
    apply Subtype.ext
    exact Kernel.map_apply κ hi.measurable y
  ext1 z
  obtain ⟨xn, hxn, hη⟩ := hb z
  have ha' (y : Y) : ∃ yn : ∀ n, (F n).Slice ⟨s, C.subset_domain n (hs n)⟩,
      Tendsto (fun n => C.embedding n ⟨s, hs n⟩ (yn n)) atTop (𝓝 (j y)) ∧
      Tendsto (fun n => ((F n).kernelProbability
        ⟨r, C.subset_domain n (hr n)⟩ ⟨s, C.subset_domain n (hs n)⟩ hrs (yn n)).map
          (C.embedding n ⟨r, hr n⟩)) atTop (𝓝 (K y).toProbabilityMeasure) := by
    rw [hmap]
    exact ha y
  have hm := C.tendsto_mapped_kernel_mixtures r s hr hs hrs
    (fun n => (F n).kernelProbability ⟨s, C.subset_domain n (hs n)⟩
      ⟨t, C.subset_domain n (ht n)⟩ hst (xn n))
    (β z).toProbabilityMeasure j hj K hxn ha'
  have he (n : ℕ) : (((F n).kernel ⟨r, C.subset_domain n (hr n)⟩
      ⟨s, C.subset_domain n (hs n)⟩ hrs ∘ₘ
      ((F n).kernelProbability ⟨s, C.subset_domain n (hs n)⟩
        ⟨t, C.subset_domain n (ht n)⟩ hst (xn n) : Measure _)).toProbabilityMeasure.map
          (C.embedding n ⟨r, hr n⟩)) = ((F n).kernelProbability
        ⟨r, C.subset_domain n (hr n)⟩ ⟨t, C.subset_domain n (ht n)⟩ (hrs.trans hst)
          (xn n)).map (C.embedding n ⟨r, hr n⟩) := by
    congr 1
    apply Subtype.ext
    exact congrArg (fun k => k (xn n)) ((F n).kernel_comp
      ⟨r, C.subset_domain n (hr n)⟩ ⟨s, C.subset_domain n (hs n)⟩
      ⟨t, C.subset_domain n (ht n)⟩ hrs hst)
  have hprob : (K ∘ₘ β z).toProbabilityMeasure = (η z).toProbabilityMeasure.map i :=
    tendsto_nhds_unique (hm.congr he) hη
  have hmeasure : K ∘ₘ β z = (η z).map i :=
    congrArg (fun p : ProbabilityMeasure (C.Space r) => (p : Measure (C.Space r))) hprob
  apply hi.map_injective
  change (κ ∘ₘ β z).map i = (η z).map i
  exact (Measure.map_comp (β z) κ hi.measurable).trans hmeasure
end Bamler.MetricFlow.Correspondence
