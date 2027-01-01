/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceKernelCompactDistance
import RicciFlow.MeasureTheory.Integral.CompactDistanceBounds
import RicciFlow.MeasureTheory.Measure.Coupling
/-! # Vanishing actual integrated backward-row cost -/
universe u v w q a
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
/-- Actual terminal approximation couplings have vanishing integrated backward
row cost. Only a finite first moment of the target terminal probability is used. -/
theorem tendsto_lintegral_mapped_kernel_of_point_approximations
    {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A : Set ℝ}
    (C : Correspondence.{u, v} F A) (s t : A)
    [CompleteSpace (C.Space s)] [SeparableSpace (C.Space s)]
    (hs : ∀ n, (s : ℝ) ∈ C.times n) (ht : ∀ n, (t : ℝ) ∈ C.times n) (hst : s ≤ t)
    {Y : Type w} [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (j : Y → C.Space t) (hj : Isometry j)
    (p : Y → ProbabilityMeasure (C.Space s))
    (hp : LipschitzWith 1 (fun y => WassersteinOne.ofProbabilityMeasure (p y)))
    (ha : ∀ y, ∃ xn : ∀ n, (F n).Slice ⟨t, C.subset_domain n (ht n)⟩,
      Tendsto (fun n => C.embedding n ⟨t, ht n⟩ (xn n)) atTop (𝓝 (j y)) ∧
      Tendsto (fun n => wassersteinOnePrimal
        (((F n).kernelProbability ⟨s, C.subset_domain n (hs n)⟩
          ⟨t, C.subset_domain n (ht n)⟩ hst (xn n)).map (C.embedding n ⟨s, hs n⟩))
        (p y)) atTop (𝓝 0))
    (μ : ∀ n, ProbabilityMeasure ((F n).Slice ⟨t, C.subset_domain n (ht n)⟩))
    (ν : ProbabilityMeasure Y) (y₀ : Y)
    (hfin : (∫⁻ y, edist y y₀ ∂(ν : Measure Y)) ≠ ∞)
    (q : ∀ n, Measure ((F n).Slice ⟨t, C.subset_domain n (ht n)⟩ × Y))
    (hq : ∀ n, (q n).IsCoupling (μ n : Measure _) (ν : Measure Y))
    (hcost : Tendsto (fun n => ∫⁻ z, edist (C.embedding n ⟨t, ht n⟩ z.1) (j z.2) ∂q n)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ z, wassersteinOnePrimal
      (((F n).kernelProbability ⟨s, C.subset_domain n (hs n)⟩
        ⟨t, C.subset_domain n (ht n)⟩ hst z.1).map (C.embedding n ⟨s, hs n⟩))
      (p z.2) ∂q n) atTop (𝓝 0) := by
  let (n : ℕ) : IsProbabilityMeasure (q n) := (hq n).isProbabilityMeasure
  refine tendsto_lintegral_zero_of_compact_distance_bounds (ν : Measure Y) y₀ hfin q
    (fun n => (hq n).snd_eq) _ _ ?_ hcost ?_
  · intro n
    exact ((C.isometry_embedding n ⟨t, ht n⟩).continuous.comp continuous_fst).edist
      (hj.continuous.comp continuous_snd) |>.measurable
  · intro K hK ε hε
    filter_upwards [C.eventually_mapped_kernel_le_edist_add_infEDist s t hs ht hst j hj
      p hp ha hK hε] with n hn z
    exact hn z.1 z.2
end Bamler.MetricFlow.Correspondence
