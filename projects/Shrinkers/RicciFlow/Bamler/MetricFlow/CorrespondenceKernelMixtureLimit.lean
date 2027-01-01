/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.VaryingSourceConvergence
import RicciFlow.Bamler.MetricFlow.CorrespondenceKernelCauchy
import RicciFlow.Bamler.MetricFlow.DualTransport
/-! # Weak limits of actual backward mixtures across a correspondence -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace Bamler.MetricFlow.Correspondence
universe u1 v1 w1
variable {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u1} (I n)} {A : Set ℝ}
private theorem integral_mapped_kernel_mixture
    {X Y Z : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : ProbabilityMeasure X) (κ : Kernel X Y) [IsMarkovKernel κ]
    (i : Y → Z) (hi : Continuous i) (f : Z →ᵇ ℝ) :
    (∫ z, f z ∂(((κ ∘ₘ (μ : Measure X)).toProbabilityMeasure.map i) : Measure Z)) =
      ∫ x, ∫ y, f (i y) ∂κ x ∂(μ : Measure X) := by
  let g : Y →ᵇ ℝ := f.compContinuous ⟨i, hi⟩
  have hmap : (∫ z, f z ∂(((κ ∘ₘ (μ : Measure X)).toProbabilityMeasure.map i) : Measure Z)) =
      ∫ y, g y ∂(κ ∘ₘ (μ : Measure X)) :=
    integral_map_of_stronglyMeasurable hi.measurable f.continuous.stronglyMeasurable
  exact hmap.trans (Measure.integral_kernel_comp (μ : Measure X) κ g (g.integrable _))

/-- Actual old backward mixtures converge weakly to the limiting kernel mixture
when terminal probabilities converge in the common ambient transport distance
and each limiting terminal point has an actual point-and-row approximation.
The mixing probabilities are arbitrary, so the same result applies to distinguished
probabilities and to later kernel rows. -/
theorem tendsto_mapped_kernel_mixtures
    (C : Correspondence.{u1, v1} F A) (s t : A) [SeparableSpace (C.Space t)]
    (hs : ∀ n, (s : ℝ) ∈ C.times n) (ht : ∀ n, (t : ℝ) ∈ C.times n) (hst : s ≤ t)
    (μn : ∀ n, ProbabilityMeasure ((F n).Slice ⟨t, C.subset_domain n (ht n)⟩))
    {Y : Type w1} [MetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (ν : ProbabilityMeasure Y) (j : Y → C.Space t) (hj : Isometry j)
    (κ : Kernel Y (C.Space s)) [IsMarkovKernel κ]
    (hW : Tendsto (fun n => wassersteinOnePrimal
      ((μn n).map (C.embedding n ⟨t, ht n⟩)) (ν.map j)) atTop (𝓝 0))
    (ha : ∀ y, ∃ xn : ∀ n, (F n).Slice ⟨t, C.subset_domain n (ht n)⟩,
      Tendsto (fun n => C.embedding n ⟨t, ht n⟩ (xn n)) atTop (𝓝 (j y)) ∧
      Tendsto (fun n => ((F n).kernelProbability
        ⟨s, C.subset_domain n (hs n)⟩ ⟨t, C.subset_domain n (ht n)⟩ hst (xn n)).map
          (C.embedding n ⟨s, hs n⟩)) atTop (𝓝 (κ y).toProbabilityMeasure)) :
    Tendsto (fun n => (((F n).kernel ⟨s, C.subset_domain n (hs n)⟩
      ⟨t, C.subset_domain n (ht n)⟩ hst ∘ₘ (μn n : Measure _)).toProbabilityMeasure.map
        (C.embedding n ⟨s, hs n⟩))) atTop
      (𝓝 (κ ∘ₘ (ν : Measure Y)).toProbabilityMeasure) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨M, hM⟩ ⟨L, hL⟩
  let fB : C.Space s →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨f, hL.continuous⟩ M hM
  let fn (n : ℕ) : (F n).Slice ⟨s, C.subset_domain n (hs n)⟩ →ᵇ ℝ :=
    fB.compContinuous ⟨C.embedding n ⟨s, hs n⟩, C.continuous_embedding n ⟨s, hs n⟩⟩
  let gn (n : ℕ) := (F n).boundedHeat ⟨s, C.subset_domain n (hs n)⟩
    ⟨t, C.subset_domain n (ht n)⟩ hst (fn n)
  have hgL (n : ℕ) : LipschitzWith L (gn n) := by
    apply (F n).lipschitzWith_boundedHeat
    change LipschitzWith L (f ∘ C.embedding n ⟨s, hs n⟩)
    simpa only [mul_one] using hL.comp (C.isometry_embedding n ⟨s, hs n⟩).lipschitzWith
  have hgb (n : ℕ) (x : (F n).Slice ⟨t, C.subset_domain n (ht n)⟩) :
      ‖gn n x‖ ≤ ‖fB‖ := by
    exact (norm_integral_le_of_norm_le_const
      (ae_of_all _ fun z => fB.norm_coe_le_norm (C.embedding n ⟨s, hs n⟩ z))).trans
        (by simp)
  let g (y : Y) : ℝ := ∫ z, fB z ∂κ y
  have hrow (n : ℕ) (x : (F n).Slice ⟨t, C.subset_domain n (ht n)⟩) :
      (∫ z, fB z ∂(((F n).kernelProbability ⟨s, C.subset_domain n (hs n)⟩
        ⟨t, C.subset_domain n (ht n)⟩ hst x).map (C.embedding n ⟨s, hs n⟩) : Measure _)) =
      gn n x :=
    integral_map_of_stronglyMeasurable (C.measurable_embedding n ⟨s, hs n⟩)
      fB.continuous.stronglyMeasurable
  have happ (y : Y) : ∃ xn : ∀ n, (F n).Slice ⟨t, C.subset_domain n (ht n)⟩,
      Tendsto (fun n => C.embedding n ⟨t, ht n⟩ (xn n)) atTop (𝓝 (j y)) ∧
      Tendsto (fun n => gn n (xn n)) atTop (𝓝 (g y)) := by
    obtain ⟨xn, hxn, hk⟩ := ha y
    refine ⟨xn, hxn, ?_⟩
    have hh := (continuous_integral_boundedContinuousFunction fB).continuousAt.tendsto.comp hk
    exact hh.congr (fun n => hrow n (xn n))
  have hconv := tendsto_integral_of_varying_isometric_sources
    (X := fun n => (F n).Slice ⟨t, C.subset_domain n (ht n)⟩)
    (Z := C.Space t) μn ν (fun n => C.embedding n ⟨t, ht n⟩)
    (fun n => C.isometry_embedding n ⟨t, ht n⟩) j hj
    (fun n => gn n) hgL (norm_nonneg fB) hgb g hW happ
  have htarget : (∫ z, f z ∂(κ ∘ₘ (ν : Measure Y)).toProbabilityMeasure) =
      ∫ y, g y ∂(ν : Measure Y) :=
    Measure.integral_kernel_comp (ν : Measure Y) κ fB (fB.integrable _)
  have hsource (n : ℕ) :
      (∫ z, f z ∂((((F n).kernel ⟨s, C.subset_domain n (hs n)⟩
        ⟨t, C.subset_domain n (ht n)⟩ hst ∘ₘ (μn n : Measure _)).toProbabilityMeasure.map
          (C.embedding n ⟨s, hs n⟩)) : Measure _)) =
        ∫ x, gn n x ∂(μn n : Measure _) :=
    integral_mapped_kernel_mixture (μn n)
      ((F n).kernel ⟨s, C.subset_domain n (hs n)⟩ ⟨t, C.subset_domain n (ht n)⟩ hst)
      (C.embedding n ⟨s, hs n⟩) (C.continuous_embedding n ⟨s, hs n⟩) fB
  rw [htarget]
  exact hconv.congr (fun n => (hsource n).symm)
end Bamler.MetricFlow.Correspondence
