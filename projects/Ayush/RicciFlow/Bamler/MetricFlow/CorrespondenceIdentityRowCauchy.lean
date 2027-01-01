/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceKernelCompactness
import RicciFlow.MeasureTheory.WassersteinOne.Space
/-! # Actual equal-time row convergence -/
universe u v w
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory
  Set Filter TopologicalSpace Bamler
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
/-- Equal-time backward rows converge in transport along every actual convergent
point approximation. This uses the actual identity kernel, not a concentration bound. -/
theorem cauchySeq_mapped_kernel_of_equal_times
    {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A : Set ℝ}
    (C : Correspondence.{u, v} F A) (s t : A)
    [CompleteSpace (C.Space s)] [SeparableSpace (C.Space s)]
    (hs : ∀ n, (s : ℝ) ∈ C.times n) (ht : ∀ n, (t : ℝ) ∈ C.times n)
    (hst : s ≤ t) (heq : s = t)
    (xn : ∀ n, (F n).Slice ⟨t, C.subset_domain n (ht n)⟩) {x : C.Space t}
    (hx : Tendsto (fun n => C.embedding n ⟨t, ht n⟩ (xn n)) atTop (𝓝 x)) :
    CauchySeq (fun n => WassersteinOne.ofProbabilityMeasure (X := C.Space s)
      (((F n).kernelProbability ⟨s, C.subset_domain n (hs n)⟩
        ⟨t, C.subset_domain n (ht n)⟩ hst (xn n)).map (C.embedding n ⟨s, hs n⟩))) := by
  subst t
  let d (y : C.Space s) := WassersteinOne.ofProbabilityMeasure (X := C.Space s)
    (Measure.dirac y).toProbabilityMeasure
  have hd : Isometry d := by
    intro y z
    exact wassersteinOnePrimal_dirac_dirac_of_borel y z
  have he (n) : ((F n).kernelProbability ⟨s, C.subset_domain n (hs n)⟩
      ⟨s, C.subset_domain n (ht n)⟩ hst (xn n)).map (C.embedding n ⟨s, hs n⟩) =
      (Measure.dirac (C.embedding n ⟨s, ht n⟩ (xn n))).toProbabilityMeasure := by
    apply Subtype.ext
    simp only [kernelProbability,
      (F n).kernel_refl, Kernel.id_apply]
    exact Measure.map_dirac' (C.measurable_embedding n _) _
  have hlim : Tendsto (fun n => WassersteinOne.ofProbabilityMeasure (X := C.Space s)
      (((F n).kernelProbability ⟨s, C.subset_domain n (hs n)⟩
        ⟨s, C.subset_domain n (ht n)⟩ hst (xn n)).map (C.embedding n ⟨s, hs n⟩)))
      atTop (𝓝 (d x)) := by
    simpa only [he, d, Function.comp_def] using (hd.continuous.tendsto x).comp hx
  exact hlim.cauchySeq
end Bamler.MetricFlow.Correspondence
