/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GaussianProfile
import RicciFlow.Geometry.Measure.RelaxedPerimeter
import RicciFlow.MeasureTheory.Integral.CompactComposition

/-! # Gaussian isoperimetry for the actual conjugate heat-kernel probability

The full smooth-approximation relaxation is used, with extended nonnegative
perimeter and an empty approximation class assigned infinity. Compact-range
continuity proves the Gaussian profile integral limit from the L1 hypothesis.
The metric, probability and Bobkov inequality use the same explicit kernel.
Existence and pseudolocality remain separate.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
open Manifold ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped ContDiff Manifold
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Gaussian lower bound for the exact relaxed weighted perimeter of a Borel set.
Conditional on the same supplied evolving kernel on a closed super-Ricci background. -/
theorem gaussian_isoperimetry_conjugateKernel
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) {A : Set M} (hA : MeasurableSet A) :
    ENNReal.ofReal (standardGaussianProfile ((conjugateKernelMeasure g K t x s).real A) /
      Real.sqrt (2 * (t - s))) ≤
      relaxedWeightedPerimeter (g s) (conjugateKernelMeasure g K t x s) A := by
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  change ENNReal.ofReal (standardGaussianProfile (μ.real A) / Real.sqrt (2 * (t - s))) ≤
    relaxedWeightedPerimeter (g s) μ A
  refine le_iInf fun h => le_iInf fun hh => ?_
  have hi (n : ℕ) : Integrable (h n) μ :=
    (hh.smooth n).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmean : Tendsto (fun n => ∫ y, h n y ∂μ) atTop (𝓝 (μ.real A)) := by
    have hlim := tendsto_integral_of_L1' (A.indicator (fun _ => (1 : ℝ)))
      (Eventually.of_forall hi) hh.tendsto_eLpNorm
    rw [show (∫ y, A.indicator (fun _ => (1 : ℝ)) y ∂μ) = μ.real A from
      integral_indicator_one hA] at hlim
    exact hlim
  have hmeanI : Tendsto (fun n => standardGaussianProfile (∫ y, h n y ∂μ))
      atTop (𝓝 (standardGaussianProfile (μ.real A))) := by
    apply (continuousOn_standardGaussianProfile (μ.real A)
      ⟨measureReal_nonneg, measureReal_le_one⟩).tendsto.comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hmean, Eventually.of_forall fun n => ?_⟩
    constructor
    · exact integral_nonneg (fun y => (hh.mem_Icc n y).1)
    · have he := integral_mono (hi n) (integrable_const (1 : ℝ))
        (fun y => (hh.mem_Icc n y).2)
      simpa using he
  have hprofile : Tendsto (fun n => ∫ y, standardGaussianProfile (h n y) ∂μ)
      atTop (𝓝 0) := by
    have hlim := tendsto_integral_comp_of_tendstoInMeasure_compact isCompact_Icc
      continuousOn_standardGaussianProfile
      (fun n => (continuousOn_standardGaussianProfile.comp_continuous
        (hh.smooth n).continuous (hh.mem_Icc n)).aestronglyMeasurable)
      (fun n => Eventually.of_forall (hh.mem_Icc n))
      (Eventually.of_forall (fun y => show A.indicator (fun _ => (1 : ℝ)) y ∈
          Icc (0 : ℝ) 1 by by_cases hy : y ∈ A <;> simp [hy]))
      (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hh.tendsto_eLpNorm)
    have hz : (fun y => standardGaussianProfile (A.indicator (fun _ => (1 : ℝ)) y)) =
        fun _ => (0 : ℝ) := by
      funext y
      by_cases hy : y ∈ A <;> simp [hy]
    simpa only [hz, integral_zero] using hlim
  have hc : 0 < Real.sqrt (2 * (t - s)) := Real.sqrt_pos.mpr
    (mul_pos (by norm_num) (sub_pos.mpr hst))
  have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((hmeanI.sub hprofile).div_const (Real.sqrt (2 * (t - s))))
  simp only [sub_zero] at hlim
  rw [← hlim.liminf_eq]
  apply liminf_le_liminf (Eventually.of_forall fun n => ?_)
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ hc).mpr
  have hb := bobkov_conjugateKernel_le_profile_add_gradient
    hK hg has hst htb (hh.smooth n) (hh.mem_Icc n) hSR x
  change standardGaussianProfile (∫ y, h n y ∂μ) ≤
    (∫ y, standardGaussianProfile (h n y) ∂μ) + Real.sqrt (2 * (t - s)) *
      ∫ y, Real.sqrt ((g s).inner y (gradientFun (g s) (h n) y)
        (gradientFun (g s) (h n) y)) ∂μ at hb
  nlinarith only [hb]
end RicciFlow.Analysis.Heat.Evolving

