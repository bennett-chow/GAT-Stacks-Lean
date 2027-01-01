/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceLocalKernelControl
import RicciFlow.MeasureTheory.WassersteinOne.LowerSemicontinuity
import RicciFlow.MeasureTheory.WassersteinOne.PrimalTopology
/-! # Spatial contraction and uniqueness of limiting backward rows
Actual weak limits of old rows inherit spatial transport contraction. Hence the
limit probability is independent of the chosen approximating point sequence.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal Topology
universe u v
namespace Bamler.MetricFlow.Correspondence
variable {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A : Set ℝ}
/-- In a complete separable earlier ambient, weak limits of old mapped kernel rows
contract the distance between the limiting terminal points. No Cauchy or support
hypothesis is needed once both actual weak limits are given. -/
theorem wassersteinOnePrimal_limit_kernels_le_edist
    (C : Correspondence.{u, v} F A) (s t : A)
    [CompleteSpace (C.Space s)] [SeparableSpace (C.Space s)]
    (hs : ∀ n, (s : ℝ) ∈ C.times n) (ht : ∀ n, (t : ℝ) ∈ C.times n) (hst : s ≤ t)
    (xn yn : ∀ n, (F n).Slice ⟨t, C.subset_domain n (ht n)⟩)
    {x y : C.Space t}
    (hx : Tendsto (fun n => C.embedding n ⟨t, ht n⟩ (xn n)) atTop (𝓝 x))
    (hy : Tendsto (fun n => C.embedding n ⟨t, ht n⟩ (yn n)) atTop (𝓝 y))
    {μ ν : ProbabilityMeasure (C.Space s)}
    (hμ : Tendsto (fun n => ((F n).kernelProbability
      ⟨s, C.subset_domain n (hs n)⟩ ⟨t, C.subset_domain n (ht n)⟩ hst (xn n)).map
        (C.embedding n ⟨s, hs n⟩)) atTop (𝓝 μ))
    (hν : Tendsto (fun n => ((F n).kernelProbability
      ⟨s, C.subset_domain n (hs n)⟩ ⟨t, C.subset_domain n (ht n)⟩ hst (yn n)).map
        (C.embedding n ⟨s, hs n⟩)) atTop (𝓝 ν)) :
    wassersteinOnePrimal μ ν ≤ edist x y := by
  apply (wassersteinOnePrimal_le_liminf_of_tendsto hμ hν).trans
  have hb : ∀ᶠ n in atTop, wassersteinOnePrimal
      (((F n).kernelProbability ⟨s, C.subset_domain n (hs n)⟩
        ⟨t, C.subset_domain n (ht n)⟩ hst (xn n)).map (C.embedding n ⟨s, hs n⟩))
      (((F n).kernelProbability ⟨s, C.subset_domain n (hs n)⟩
        ⟨t, C.subset_domain n (ht n)⟩ hst (yn n)).map (C.embedding n ⟨s, hs n⟩)) ≤
      edist (C.embedding n ⟨t, ht n⟩ (xn n)) (C.embedding n ⟨t, ht n⟩ (yn n)) := by
    apply Eventually.of_forall
    intro n
    exact (wassersteinOnePrimal_map_eq_of_complete_source _ _
      (C.isometry_embedding n ⟨s, hs n⟩)).trans_le
        (((F n).wassersteinOnePrimal_kernel_le_edist _ _ hst _ _).trans_eq
          ((C.isometry_embedding n ⟨t, ht n⟩).edist_eq _ _).symm)
  exact (Filter.liminf_le_liminf hb).trans_eq (hx.edist hy).liminf_eq

/-- Two approximating point sequences with the same terminal limit give the same
weak limiting backward probability, whenever both limits exist. -/
theorem limit_kernel_independent_of_approximating_points
    (C : Correspondence.{u, v} F A) (s t : A)
    [CompleteSpace (C.Space s)] [SeparableSpace (C.Space s)]
    (hs : ∀ n, (s : ℝ) ∈ C.times n) (ht : ∀ n, (t : ℝ) ∈ C.times n) (hst : s ≤ t)
    (xn yn : ∀ n, (F n).Slice ⟨t, C.subset_domain n (ht n)⟩)
    {x : C.Space t}
    (hx : Tendsto (fun n => C.embedding n ⟨t, ht n⟩ (xn n)) atTop (𝓝 x))
    (hy : Tendsto (fun n => C.embedding n ⟨t, ht n⟩ (yn n)) atTop (𝓝 x))
    {μ ν : ProbabilityMeasure (C.Space s)}
    (hμ : Tendsto (fun n => ((F n).kernelProbability
      ⟨s, C.subset_domain n (hs n)⟩ ⟨t, C.subset_domain n (ht n)⟩ hst (xn n)).map
        (C.embedding n ⟨s, hs n⟩)) atTop (𝓝 μ))
    (hν : Tendsto (fun n => ((F n).kernelProbability
      ⟨s, C.subset_domain n (hs n)⟩ ⟨t, C.subset_domain n (ht n)⟩ hst (yn n)).map
        (C.embedding n ⟨s, hs n⟩)) atTop (𝓝 ν)) : μ = ν := by
  apply (wassersteinOnePrimal_eq_zero_iff μ ν).mp
  apply le_antisymm _ bot_le
  change wassersteinOnePrimal μ ν ≤ 0
  simpa only [edist_self] using
    C.wassersteinOnePrimal_limit_kernels_le_edist s t hs ht hst xn yn hx hy hμ hν
end Bamler.MetricFlow.Correspondence
