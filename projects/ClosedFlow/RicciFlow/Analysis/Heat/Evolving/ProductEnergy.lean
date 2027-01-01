/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.MeasureTheory.Integral.SqrtProducts

/-! # Cauchy--Schwarz in space and time under moving kernel measures -/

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

/-- Two jointly continuous signed observables have an integrable product
controlled by their actual space-time second moments. -/
theorem abs_product_time_integrable_and_le_sqrt_energies
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u v : ℝ → M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc s d ×ˢ univ))
    (hv : ContinuousOn (Function.uncurry v) (Icc s d ×ˢ univ)) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    let F := fun t => ∫ x, |u t x * v t x| ∂ν t
    IntegrableOn F (Icc s d) ∧
      (∫ t in s..d, F t) ≤
        Real.sqrt (∫ t in s..d, ∫ x, u t x ^ 2 ∂ν t) *
          Real.sqrt (∫ t in s..d, ∫ x, v t x ^ 2 ∂ν t) := by
  let ν := fun t => conjugateKernelMeasure g K T p t
  let U := fun t => ∫ x, u t x ^ 2 ∂ν t
  let V := fun t => ∫ x, v t x ^ 2 ∂ν t
  let F := fun t => ∫ x, |u t x * v t x| ∂ν t
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have haT := has.trans_lt (hsd.trans_lt hdT)
  have hUc : ContinuousOn U (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime
      (fun t x => u t x ^ 2) (hu.pow 2)
  have hVc : ContinuousOn V (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime
      (fun t x => v t x ^ 2) (hv.pow 2)
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime
      (fun t x => |u t x * v t x|) (hu.mul hv).abs
  have hp (t : ℝ) (ht : t ∈ Icc s d) : F t ≤ Real.sqrt (U t) * Real.sqrt (V t) := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (has.trans ht.1) (ht.2.trans hdT.le) hTb p
    have hus : Continuous (u t) := continuousOn_univ.mp
      (hu.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨ht, mem_univ _⟩))
    have hvs : Continuous (v t) := continuousOn_univ.mp
      (hv.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨ht, mem_univ _⟩))
    have hui := (hus.pow 2).integrable_of_hasCompactSupport (μ := ν t)
      (HasCompactSupport.of_compactSpace _)
    have hvi := (hvs.pow 2).integrable_of_hasCompactSupport (μ := ν t)
      (HasCompactSupport.of_compactSpace _)
    have hh := integral_sqrt_mul_sqrt_le hui hvi (fun x => sq_nonneg _) (fun x => sq_nonneg _)
    simpa only [Pi.pow_def, Real.sqrt_sq_eq_abs, ← abs_mul] using hh
  have hFi : IntervalIntegrable F volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hFc)
  have hGi : IntervalIntegrable (fun t => Real.sqrt (U t) * Real.sqrt (V t)) volume s d :=
    ContinuousOn.intervalIntegrable
      (by simpa only [uIcc_of_le hsd, Pi.mul_def] using hUc.sqrt.mul hVc.sqrt)
  have hcs := integral_sqrt_mul_sqrt_le (μ := volume.restrict (Icc s d))
    hUc.integrableOn_Icc hVc.integrableOn_Icc
    (fun t => integral_nonneg (fun x => sq_nonneg _))
    (fun t => integral_nonneg (fun x => sq_nonneg _))
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hsd] at hcs
  exact ⟨hFc.integrableOn_Icc, (intervalIntegral.integral_mono_on hsd hFi hGi hp).trans hcs⟩

end RicciFlow.Analysis.Heat.Evolving
