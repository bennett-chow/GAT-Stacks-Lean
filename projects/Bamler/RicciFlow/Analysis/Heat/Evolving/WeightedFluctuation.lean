/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.MeasureTheory.Integral.MomentInterpolation

/-! # Time-integrated weighted mean fluctuation

All moments are integrated in time. This avoids imposing a slice-wise
higher-moment bound in the application to Bamler III `eq_intint_bounds_5`.
-/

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

/-- The product of two signed observables is controlled by integrated
first, second, and fourth moments under the actual moving kernel measures.
All spatial and time integrability follow from joint continuity. -/
theorem moment_product_time_integrable_and_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (q w : ℝ → M → ℝ)
    (hqc : ContinuousOn (Function.uncurry q) (Icc s d ×ˢ univ))
    (hwc : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ)) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    let F := fun t => ∫ x, |q t x| ∂ν t
    let G := fun t => ∫ x, |q t x| * |w t x| ∂ν t
    IntegrableOn G (Icc s d) ∧
      (∫ t in s..d, G t) ≤ Real.sqrt (∫ t in s..d, F t) *
        Real.sqrt (((∫ t in s..d, ∫ x, q t x ^ 2 ∂ν t) +
          ∫ t in s..d, ∫ x, w t x ^ 4 ∂ν t) / 2) := by
  let ν := fun t => conjugateKernelMeasure g K T p t
  let Q₂ := fun t => ∫ x, q t x ^ 2 ∂ν t
  let W₄ := fun t => ∫ x, w t x ^ 4 ∂ν t
  let F := fun t => ∫ x, |q t x| ∂ν t
  let G := fun t => ∫ x, |q t x| * |w t x| ∂ν t
  let B := fun t => (Q₂ t + W₄ t) / 2
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have haT := has.trans_lt (hsd.trans_lt hdT)
  have hQ₂c : ContinuousOn Q₂ (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime
      (fun t x => q t x ^ 2) (hqc.pow 2)
  have hW₄c : ContinuousOn W₄ (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime
      (fun t x => w t x ^ 4) (hwc.pow 4)
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime
      (fun t x => |q t x|) hqc.abs
  have hGc : ContinuousOn G (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime
      (fun t x => |q t x| * |w t x|) (hqc.abs.mul hwc.abs)
  have hBc : ContinuousOn B (Icc s d) := (hQ₂c.add hW₄c).div_const 2
  have hpoint (t : ℝ) (ht : t ∈ Icc s d) :
      G t ≤ Real.sqrt (F t) * Real.sqrt (B t) := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (has.trans ht.1) (ht.2.trans hdT.le) hTb p
    have hqs : Continuous (q t) := continuousOn_univ.mp
      (hqc.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨ht, mem_univ _⟩))
    have hws : Continuous (w t) := continuousOn_univ.mp
      (hwc.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨ht, mem_univ _⟩))
    have hiq := hqs.abs.integrable_of_hasCompactSupport (μ := ν t)
      (HasCompactSupport.of_compactSpace _)
    have hiq2 := (hqs.abs.pow 2).integrable_of_hasCompactSupport (μ := ν t)
      (HasCompactSupport.of_compactSpace _)
    have hiw4 := (hws.pow 4).integrable_of_hasCompactSupport (μ := ν t)
      (HasCompactSupport.of_compactSpace _)
    have hh := (integrable_mul_abs_and_integral_le_sqrt_moments
      hiq hiq2 hiw4 hws.aestronglyMeasurable (fun x => abs_nonneg _)).2
    simpa only [sq_abs] using hh
  have hF0 (t : ℝ) : 0 ≤ F t := integral_nonneg (fun x => abs_nonneg _)
  have hB0 (t : ℝ) : 0 ≤ B t := div_nonneg
    (add_nonneg (integral_nonneg (fun x => sq_nonneg _))
      (integral_nonneg (fun x => by positivity))) (by norm_num)
  have hGi : IntervalIntegrable G volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hGc)
  have hHi : IntervalIntegrable (fun t => Real.sqrt (F t) * Real.sqrt (B t)) volume s d :=
    ContinuousOn.intervalIntegrable
      (by simpa only [uIcc_of_le hsd, Pi.mul_def] using hFc.sqrt.mul hBc.sqrt)
  have hcs := integral_sqrt_mul_sqrt_le (μ := volume.restrict (Icc s d))
    hFc.integrableOn_Icc hBc.integrableOn_Icc hF0 hB0
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hsd] at hcs
  have hQ₂i : IntervalIntegrable Q₂ volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hQ₂c)
  have hW₄i : IntervalIntegrable W₄ volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hW₄c)
  have hBi : (∫ t in s..d, B t) = ((∫ t in s..d, Q₂ t) + ∫ t in s..d, W₄ t) / 2 := by
    rw [show B = (fun t => (Q₂ t + W₄ t) / 2) from rfl,
      intervalIntegral.integral_div, intervalIntegral.integral_add hQ₂i hW₄i]
  rw [hBi] at hcs
  exact ⟨hGc.integrableOn_Icc, (intervalIntegral.integral_mono_on hsd hGi hHi hpoint).trans hcs⟩

/-- The integrated weighted fluctuation is controlled by integrated first,
second, and fourth moments under the actual moving kernel measures.
All spatial and time integrability follow from joint continuity. -/
theorem weighted_fluctuation_time_integrable_and_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (q w : ℝ → M → ℝ)
    (hqc : ContinuousOn (Function.uncurry q) (Icc s d ×ˢ univ))
    (hwc : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ)) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    let Q := fun t => ∫ x, q t x ∂ν t
    let F := fun t => ∫ x, |q t x - Q t| ∂ν t
    let G := fun t => ∫ x, |q t x - Q t| * |w t x| ∂ν t
    IntegrableOn G (Icc s d) ∧
      (∫ t in s..d, G t) ≤ Real.sqrt (∫ t in s..d, F t) *
        Real.sqrt (((∫ t in s..d, ∫ x, q t x ^ 2 ∂ν t) +
          ∫ t in s..d, ∫ x, w t x ^ 4 ∂ν t) / 2) := by
  let ν := fun t => conjugateKernelMeasure g K T p t
  let Q := fun t => ∫ x, q t x ∂ν t
  let f := fun t x => q t x - Q t
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have haT := has.trans_lt (hsd.trans_lt hdT)
  have hQc : ContinuousOn Q (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime q hqc
  have hfc : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ) :=
    hqc.sub (hQc.comp continuousOn_fst (fun z hz => hz.1))
  obtain ⟨hi, hh⟩ := moment_product_time_integrable_and_le hK hg has hsd hdT hTb p f w hfc hwc
  have hvar (t : ℝ) (ht : t ∈ Icc s d) :
      (∫ x, f t x ^ 2 ∂ν t) ≤ ∫ x, q t x ^ 2 ∂ν t := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (has.trans ht.1) (ht.2.trans hdT.le) hTb p
    have hqs : Continuous (q t) := continuousOn_univ.mp
      (hqc.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨ht, mem_univ _⟩))
    rw [← ProbabilityTheory.variance_eq_integral hqs.aemeasurable]
    simpa only [Pi.pow_def] using
      ProbabilityTheory.variance_le_expectation_sq hqs.aestronglyMeasurable
  have hF₂c : ContinuousOn (fun t => ∫ x, f t x ^ 2 ∂ν t) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime
      (fun t x => f t x ^ 2) (hfc.pow 2)
  have hQ₂c : ContinuousOn (fun t => ∫ x, q t x ^ 2 ∂ν t) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime
      (fun t x => q t x ^ 2) (hqc.pow 2)
  have hF₂i : IntervalIntegrable (fun t => ∫ x, f t x ^ 2 ∂ν t) volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hF₂c)
  have hQ₂i : IntervalIntegrable (fun t => ∫ x, q t x ^ 2 ∂ν t) volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hQ₂c)
  have hv := intervalIntegral.integral_mono_on hsd hF₂i hQ₂i hvar
  refine ⟨hi, hh.trans ?_⟩
  gcongr

end RicciFlow.Analysis.Heat.Evolving
