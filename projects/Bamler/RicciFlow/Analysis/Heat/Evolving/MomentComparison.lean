/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-! # Comparing moving-kernel moments of continuous observables -/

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

/-- A pointwise bound by a scalar multiple of two continuous observables
passes to their actual space-time moments. All integrability is derived;
the observables and scalar may have either sign. -/
theorem moving_integral_le_const_mul_add
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (f q w : ℝ → M → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ))
    (hq : ContinuousOn (Function.uncurry q) (Icc s d ×ˢ univ))
    (hw : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ)) (c : ℝ)
    (hbound : ∀ t ∈ Icc s d, ∀ x, f t x ≤ c * (q t x + w t x)) :
    (∫ t in s..d, ∫ x, f t x ∂conjugateKernelMeasure g K T p t) ≤
      c * ((∫ t in s..d, ∫ x, q t x ∂conjugateKernelMeasure g K T p t) +
        ∫ t in s..d, ∫ x, w t x ∂conjugateKernelMeasure g K T p t) := by
  let ν := fun t => conjugateKernelMeasure g K T p t
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have haT := has.trans_lt (hsd.trans_lt hdT)
  have hc (v : ℝ → M → ℝ)
      (hv : ContinuousOn (Function.uncurry v) (Icc s d ×ˢ univ)) :
      ContinuousOn (fun t => ∫ x, v t x ∂ν t) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime v hv
  have hi (v : ℝ → M → ℝ)
      (hv : ContinuousOn (Function.uncurry v) (Icc s d ×ˢ univ)) :
      IntervalIntegrable (fun t => ∫ x, v t x ∂ν t) volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hc v hv)
  have hp (t : ℝ) (ht : t ∈ Icc s d) :
      (∫ x, f t x ∂ν t) ≤ c * ((∫ x, q t x ∂ν t) + ∫ x, w t x ∂ν t) := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (has.trans ht.1) (ht.2.trans hdT.le) hTb p
    have hsi (v : ℝ → M → ℝ)
        (hv : ContinuousOn (Function.uncurry v) (Icc s d ×ˢ univ)) :
        Integrable (v t) (ν t) :=
      (continuousOn_univ.mp (hv.uncurry_left t ht)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hb := integral_mono (hsi f hf) (((hsi q hq).add (hsi w hw)).const_mul c)
      (hbound t ht)
    change (∫ x, f t x ∂ν t) ≤ (∫ x, c * (q t x + w t x) ∂ν t) at hb
    rwa [integral_const_mul, integral_add (hsi q hq) (hsi w hw)] at hb
  have hb := intervalIntegral.integral_mono_on hsd (hi f hf)
    (((hi q hq).add (hi w hw)).const_mul c) hp
  change (∫ t in s..d, ∫ x, f t x ∂ν t) ≤
    (∫ t in s..d, c * ((∫ x, q t x ∂ν t) + ∫ x, w t x ∂ν t)) at hb
  rwa [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hi q hq) (hi w hw)] at hb

end RicciFlow.Analysis.Heat.Evolving
