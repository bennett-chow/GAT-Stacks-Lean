/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.MeasureTheory.Integral.WeightedComparisonConstant

/-! # Space-time moments under actual conjugate-measure domination -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual measure domination transfers every nonnegative continuous
space-time observable. Both time integrability assertions are derived
from the actual moving kernels on the closed common earlier-time band. -/
theorem moving_integral_integrable_and_le_of_measure_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T U C : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hdU : d < U)
    (hTb : T ≤ b) (hUb : U ≤ b) (p q : M) (F w : ℝ → M → ℝ)
    (hF : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ))
    (hw : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ))
    (hF0 : ∀ t ∈ Icc s d, ∀ x, 0 ≤ F t x)
    (hw0 : ∀ t ∈ Icc s d, ∀ x, 0 ≤ w t x) (hC : 0 ≤ C)
    (hmeasure : ∀ t ∈ Icc s d, conjugateKernelMeasure g K T p t ≤
      ENNReal.ofReal C • (conjugateKernelMeasure g K U q t).withDensity
        (fun x => ENNReal.ofReal (w t x))) :
    IntegrableOn (fun t => ∫ x, F t x ∂conjugateKernelMeasure g K T p t) (Icc s d) ∧
    IntegrableOn (fun t => ∫ x, w t x * F t x
      ∂conjugateKernelMeasure g K U q t) (Icc s d) ∧
      (∫ t in s..d, ∫ x, F t x ∂conjugateKernelMeasure g K T p t) ≤
        C * ∫ t in s..d, ∫ x, w t x * F t x ∂conjugateKernelMeasure g K U q t := by
  let ν := fun t => conjugateKernelMeasure g K T p t
  let μ := fun t => conjugateKernelMeasure g K U q t
  have htimeT : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have htimeU : Icc s d ⊆ Icc a U := fun t ht => ⟨has.trans ht.1, ht.2.trans hdU.le⟩
  have hFc := hK.continuousOn_conjugate_moving_integral hg
    (has.trans_lt (hsd.trans_lt hdT)) hTb p htimeT F hF
  have hQc := hK.continuousOn_conjugate_moving_integral hg
    (has.trans_lt (hsd.trans_lt hdU)) hUb q htimeU (fun t x => w t x * F t x) (hw.mul hF)
  have hFi : IntervalIntegrable (fun t => ∫ x, F t x ∂ν t) volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hFc)
  have hQi : IntervalIntegrable (fun t => ∫ x, w t x * F t x ∂μ t) volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hQc)
  have hp (t : ℝ) (ht : t ∈ Icc s d) :
      (∫ x, F t x ∂ν t) ≤ C * ∫ x, w t x * F t x ∂μ t := by
    let : IsProbabilityMeasure (μ t) :=
      hK.isProbabilityMeasure_conjugate (has.trans ht.1) (ht.2.trans hdU.le) hUb q
    have hwc : Continuous (w t) := continuousOn_univ.mp (hw.uncurry_left t ht)
    have hfc : Continuous (F t) := continuousOn_univ.mp (hF.uncurry_left t ht)
    exact (integrable_and_integral_le_of_le_smul_withDensity hC hwc.measurable
      (hw0 t ht) (hF0 t ht) (hmeasure t ht)
      ((hwc.mul hfc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).2
  have hb := intervalIntegral.integral_mono_on hsd hFi (hQi.const_mul C) hp
  rw [intervalIntegral.integral_const_mul] at hb
  exact ⟨hFc.integrableOn_Icc, hQc.integrableOn_Icc, hb⟩

end RicciFlow.Analysis.Heat.Evolving
