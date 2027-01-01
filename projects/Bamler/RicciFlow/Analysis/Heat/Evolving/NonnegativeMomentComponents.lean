/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-! # Extracting a component from a nonnegative combined kernel moment -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Each nonnegative component has an integrable kernel expectation and
is bounded in time integral by the combined moment. Joint continuity
supplies all spatial and time integrability; the interval may degenerate. -/
theorem nonnegative_moment_component_time_integrable_and_le_sum
    {ι : Type*} [Fintype ι]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (q : ι → ℝ → M → ℝ)
    (hqc : ∀ i, ContinuousOn (Function.uncurry (q i)) (Icc s d ×ˢ univ))
    (hq0 : ∀ i t, t ∈ Icc s d → ∀ x, 0 ≤ q i t x) (i : ι) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    IntegrableOn (fun t => ∫ x, q i t x ∂ν t) (Icc s d) ∧
      (∫ t in s..d, ∫ x, q i t x ∂ν t) ≤
        ∫ t in s..d, ∫ x, ∑ j, q j t x ∂ν t := by
  classical
  let ν := fun t => conjugateKernelMeasure g K T p t
  let Q := fun t x => ∑ j, q j t x
  have hQc : ContinuousOn (Function.uncurry Q) (Icc s d ×ˢ univ) :=
    continuousOn_finsetSum Finset.univ (fun j _ => hqc j)
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have haT := has.trans_lt (hsd.trans_lt hdT)
  have hFc := hK.continuousOn_conjugate_moving_integral hg haT hTb p htime (q i) (hqc i)
  have hGc := hK.continuousOn_conjugate_moving_integral hg haT hTb p htime Q hQc
  have hFi : IntervalIntegrable (fun t => ∫ x, q i t x ∂ν t) volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hFc)
  have hGi : IntervalIntegrable (fun t => ∫ x, Q t x ∂ν t) volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hGc)
  refine ⟨hFc.integrableOn_Icc, intervalIntegral.integral_mono_on hsd hFi hGi ?_⟩
  intro t ht
  let : IsProbabilityMeasure (ν t) :=
    hK.isProbabilityMeasure_conjugate (has.trans ht.1) (ht.2.trans hdT.le) hTb p
  have hqs : Continuous (q i t) := continuousOn_univ.mp
    ((hqc i).comp (continuousOn_const.prodMk continuousOn_id)
      (fun x _ => ⟨ht, mem_univ x⟩))
  have hQs : Continuous (Q t) := continuousOn_univ.mp
    (hQc.comp (continuousOn_const.prodMk continuousOn_id)
      (fun x _ => ⟨ht, mem_univ x⟩))
  apply integral_mono
    (hqs.integrable_of_hasCompactSupport (μ := ν t) (HasCompactSupport.of_compactSpace _))
    (hQs.integrable_of_hasCompactSupport (μ := ν t) (HasCompactSupport.of_compactSpace _))
  intro x
  exact Finset.single_le_sum (fun j _ => hq0 j t ht x) (Finset.mem_univ i)

end RicciFlow.Analysis.Heat.Evolving
