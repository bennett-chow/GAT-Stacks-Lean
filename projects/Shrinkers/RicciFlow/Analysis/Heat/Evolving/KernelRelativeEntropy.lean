/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.LogSobolev
import RicciFlow.Geometry.Operator.HeatInformation
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import RicciFlow.MeasureTheory.Integral.RealDensity

/-!
# Relative entropy of actual positive-gap kernels

The same original kernel and earlier metric produce both conjugate measures and
their smooth density ratio. Exact measure conversion supplies normalization and
entropy and information integrability. The logarithmic Sobolev estimate keeps the
reference kernel age and the numerator measure in their respective roles.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Topology Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩

/-- The actual ratio of two positive-gap kernels is a normalized smooth density,
with exact measure conversion and finite entropy and information integrals. -/
theorem IsEvolvingHeatKernel.kernelRatio_properties
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s Uᵢ Uⱼ : ℝ} (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hsi : s < Uᵢ) (hsj : s < Uⱼ)
    (hib : Uᵢ ≤ b) (hjb : Uⱼ ≤ b) (pᵢ pⱼ : M) :
    let ρ := fun y => K pᵢ Uᵢ y s / K pⱼ Uⱼ y s
    let νᵢ := conjugateKernelMeasure g K Uᵢ pᵢ s
    let νⱼ := conjugateKernelMeasure g K Uⱼ pⱼ s
    (∀ y, 0 < ρ y) ∧
    ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => Real.log (ρ y)) ∧
    IsProbabilityMeasure νᵢ ∧ IsProbabilityMeasure νⱼ ∧
    νⱼ.withDensity (fun y => ENNReal.ofReal (ρ y)) = νᵢ ∧
    νᵢ ≪ νⱼ ∧
    Integrable ρ νⱼ ∧ (∫ y, ρ y ∂νⱼ) = 1 ∧
    Integrable (fun y => ρ y * Real.log (ρ y)) νⱼ ∧
    Integrable (fun y => Real.log (ρ y)) νᵢ ∧
    (∫ y, ρ y * Real.log (ρ y) ∂νⱼ) = (∫ y, Real.log (ρ y) ∂νᵢ) ∧
    Integrable (fun y => (g s).inner y (gradientFun (g s) ρ y)
      (gradientFun (g s) ρ y) / ρ y) νⱼ ∧
    Integrable (fun y => (g s).inner y
      (gradientFun (g s) (fun z => Real.log (ρ z)) y)
      (gradientFun (g s) (fun z => Real.log (ρ z)) y)) νᵢ := by
  let ρ := fun y => K pᵢ Uᵢ y s / K pⱼ Uⱼ y s
  let νᵢ := conjugateKernelMeasure g K Uᵢ pᵢ s
  let νⱼ := conjugateKernelMeasure g K Uⱼ pⱼ s
  have hki : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => K pᵢ Uᵢ y s) :=
    (hK.smooth.contMDiff_spatial has hsi hib).comp
      (contMDiff_const.prodMk contMDiff_id)
  have hkj : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => K pⱼ Uⱼ y s) :=
    (hK.smooth.contMDiff_spatial has hsj hjb).comp
      (contMDiff_const.prodMk contMDiff_id)
  have hpos (y : M) : 0 < ρ y :=
    div_pos (hK.positive s Uᵢ has hsi hib pᵢ y) (hK.positive s Uⱼ has hsj hjb pⱼ y)
  have hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ :=
    hki.div₀ hkj (fun y => (hK.positive s Uⱼ has hsj hjb pⱼ y).ne')
  have hlog : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => Real.log (ρ y)) := by
    rw [← contMDiffOn_univ]
    exact hρ.contMDiffOn.log (fun y _ => (hpos y).ne')
  let hνᵢ : IsProbabilityMeasure νᵢ := hK.isProbabilityMeasure_conjugate has hsi.le hib pᵢ
  let hνⱼ : IsProbabilityMeasure νⱼ := hK.isProbabilityMeasure_conjugate has hsj.le hjb pⱼ
  have hmeasure : νⱼ.withDensity (fun y => ENNReal.ofReal (ρ y)) = νᵢ := by
    dsimp only [νᵢ, νⱼ]
    rw [conjugateKernelMeasure_of_lt g K hsi, conjugateKernelMeasure_of_lt g K hsj,
      ← withDensity_mul _ hkj.continuous.measurable.ennreal_ofReal
        hρ.continuous.measurable.ennreal_ofReal]
    apply congrArg (fun F : M → ENNReal => (sliceVolume g s).withDensity F)
    funext y
    change ENNReal.ofReal (K pⱼ Uⱼ y s) * ENNReal.ofReal (ρ y) =
      ENNReal.ofReal (K pᵢ Uᵢ y s)
    rw [← ENNReal.ofReal_mul (hK.positive s Uⱼ has hsj hjb pⱼ y).le]
    dsimp only [ρ]
    rw [mul_div_cancel₀ _ (hK.positive s Uⱼ has hsj hjb pⱼ y).ne']
  have hac : νᵢ ≪ νⱼ := by
    rw [← hmeasure]
    exact withDensity_absolutelyContinuous _ _
  have hiρ : Integrable ρ νⱼ :=
    hρ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmass : (∫ y, ρ y ∂νⱼ) = 1 := by
    let : IsProbabilityMeasure (νⱼ.withDensity (fun y => ENNReal.ofReal (ρ y))) :=
      hmeasure.symm ▸ hνᵢ
    exact integral_density_eq_one hρ.continuous.aemeasurable
      (Eventually.of_forall fun y => (hpos y).le)
  have hiH : Integrable (fun y => ρ y * Real.log (ρ y)) νⱼ :=
    (hρ.continuous.mul hlog.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hilog : Integrable (fun y => Real.log (ρ y)) νᵢ :=
    hlog.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hentropy : (∫ y, ρ y * Real.log (ρ y) ∂νⱼ) =
      (∫ y, Real.log (ρ y) ∂νᵢ) := by
    rw [← hmeasure, integral_withDensity_ofReal hρ.continuous.aemeasurable
      (Eventually.of_forall fun y => (hpos y).le)]
  have hgrad : Continuous (fun y => (g s).inner y (gradientFun (g s) ρ y)
      (gradientFun (g s) ρ y)) :=
    TangentBundle.continuous_g_inner_of_smooth_sections (g s)
      ⟨gradientFun (g s) ρ, gradientFun_smooth (g s) hρ⟩
      ⟨gradientFun (g s) ρ, gradientFun_smooth (g s) hρ⟩
  have hiinfo : Integrable (fun y => (g s).inner y (gradientFun (g s) ρ y)
      (gradientFun (g s) ρ y) / ρ y) νⱼ :=
    (hgrad.div hρ.continuous (fun y => (hpos y).ne')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hloggrad : Continuous (fun y => (g s).inner y
      (gradientFun (g s) (fun z => Real.log (ρ z)) y)
      (gradientFun (g s) (fun z => Real.log (ρ z)) y)) :=
    TangentBundle.continuous_g_inner_of_smooth_sections (g s)
      ⟨gradientFun (g s) (fun z => Real.log (ρ z)), gradientFun_smooth (g s) hlog⟩
      ⟨gradientFun (g s) (fun z => Real.log (ρ z)), gradientFun_smooth (g s) hlog⟩
  have hiloginfo : Integrable (fun y => (g s).inner y
      (gradientFun (g s) (fun z => Real.log (ρ z)) y)
      (gradientFun (g s) (fun z => Real.log (ρ z)) y)) νᵢ :=
    hloggrad.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact ⟨hpos, hρ, hlog, hνᵢ, hνⱼ, hmeasure, hac, hiρ, hmass, hiH, hilog,
    hentropy, hiinfo, hiloginfo⟩

/-- The spatial log-ratio gradient is the difference of the two actual log-kernel
gradients at the common earlier metric. -/
theorem IsEvolvingHeatKernel.gradient_log_kernelRatio
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s Uᵢ Uⱼ : ℝ} (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hsi : s < Uᵢ) (hsj : s < Uⱼ)
    (hib : Uᵢ ≤ b) (hjb : Uⱼ ≤ b) (pᵢ pⱼ : M) (y : M) :
    gradientFun (g s) (fun z => Real.log (K pᵢ Uᵢ z s / K pⱼ Uⱼ z s)) y =
      gradientFun (g s) (fun z => Real.log (K pᵢ Uᵢ z s)) y -
        gradientFun (g s) (fun z => Real.log (K pⱼ Uⱼ z s)) y := by
  have hki : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z => K pᵢ Uᵢ z s) :=
    (hK.smooth.contMDiff_spatial has hsi hib).comp
      (contMDiff_const.prodMk contMDiff_id)
  have hkj : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z => K pⱼ Uⱼ z s) :=
    (hK.smooth.contMDiff_spatial has hsj hjb).comp
      (contMDiff_const.prodMk contMDiff_id)
  have hli : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z => Real.log (K pᵢ Uᵢ z s)) := by
    rw [← contMDiffOn_univ]
    exact hki.contMDiffOn.log (fun z _ => (hK.positive s Uᵢ has hsi hib pᵢ z).ne')
  have hlj : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z => Real.log (K pⱼ Uⱼ z s)) := by
    rw [← contMDiffOn_univ]
    exact hkj.contMDiffOn.log (fun z _ => (hK.positive s Uⱼ has hsj hjb pⱼ z).ne')
  have hlog : (fun z => Real.log (K pᵢ Uᵢ z s / K pⱼ Uⱼ z s)) =
      (fun z => Real.log (K pᵢ Uᵢ z s) - Real.log (K pⱼ Uⱼ z s)) := by
    funext z
    exact Real.log_div (hK.positive s Uᵢ has hsi hib pᵢ z).ne'
      (hK.positive s Uⱼ has hsj hjb pⱼ z).ne'
  rw [hlog]
  exact gradientFun_sub (g s) (hli.mdifferentiable (by simp) y)
    (hlj.mdifferentiable (by simp) y)

/-- Relative density entropy is bounded by the reference kernel age times the
log-ratio Fisher integral against the numerator measure. -/
theorem IsEvolvingHeatKernel.kernelRelativeEntropy_le_fisher
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s Uᵢ Uⱼ : ℝ} (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hsi : s < Uᵢ) (hsj : s < Uⱼ)
    (hib : Uᵢ ≤ b) (hjb : Uⱼ ≤ b) (pᵢ pⱼ : M)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ q ∈ Ioo s Uⱼ, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q) :
    let ρ := fun y => K pᵢ Uᵢ y s / K pⱼ Uⱼ y s
    let νᵢ := conjugateKernelMeasure g K Uᵢ pᵢ s
    let νⱼ := conjugateKernelMeasure g K Uⱼ pⱼ s
    let V := fun y => gradientFun (g s) (fun z => Real.log (K pᵢ Uᵢ z s)) y -
      gradientFun (g s) (fun z => Real.log (K pⱼ Uⱼ z s)) y
    (∫ y, ρ y * Real.log (ρ y) ∂νⱼ) ≤
      (Uⱼ - s) * ∫ y, (g s).inner y (V y) (V y) ∂νᵢ := by
  let ρ := fun y => K pᵢ Uᵢ y s / K pⱼ Uⱼ y s
  let νᵢ := conjugateKernelMeasure g K Uᵢ pᵢ s
  let νⱼ := conjugateKernelMeasure g K Uⱼ pⱼ s
  obtain ⟨hp, hρ, _, _, _, hm, _, _, hn, _, _, _, _, _⟩ :=
    hK.kernelRatio_properties has hsi hsj hib hjb pᵢ pⱼ
  change νⱼ.withDensity (fun y => ENNReal.ofReal (ρ y)) = νᵢ at hm
  have hlsi := (kernelEvolution_two_logSobolev hK hg has hsj hjb ρ hρ hp hSR pⱼ).2
  rw [hn, Real.log_one, mul_zero, sub_zero] at hlsi
  have hi : (∫ y, (g s).inner y (gradientFun (g s) ρ y)
      (gradientFun (g s) ρ y) / ρ y ∂νⱼ) =
      ∫ y, (g s).inner y (gradientFun (g s) (fun z => Real.log (ρ z)) y)
        (gradientFun (g s) (fun z => Real.log (ρ z)) y) ∂νᵢ := by
    calc
      _ = ∫ y, ρ y * (g s).inner y
          (gradientFun (g s) (fun z => Real.log (ρ z)) y)
          (gradientFun (g s) (fun z => Real.log (ρ z)) y) ∂νⱼ := by
        apply integral_congr_ae
        filter_upwards with y
        exact norm_gradient_sq_div_eq_mul_log (g s)
          (hρ.mdifferentiable (by simp) y) (hp y).ne'
      _ = _ := by
        rw [← hm, integral_withDensity_ofReal hρ.continuous.aemeasurable
          (Eventually.of_forall fun y => (hp y).le)]
  rw [hi] at hlsi
  have hgradient (y : M) :
      gradientFun (g s) (fun z => Real.log (ρ z)) y =
      gradientFun (g s) (fun z => Real.log (K pᵢ Uᵢ z s)) y -
        gradientFun (g s) (fun z => Real.log (K pⱼ Uⱼ z s)) y :=
    hK.gradient_log_kernelRatio has hsi hsj hib hjb pᵢ pⱼ y
  simp_rw [hgradient] at hlsi
  exact hlsi

end RicciFlow.Analysis.Heat.Evolving
