/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GaussianProfile
import RicciFlow.Analysis.Gaussian.PrimitiveBounded
import RicciFlow.Probability.Gaussian.CDFSmooth
import RicciFlow.Probability.Gaussian.SmoothedQuantile
import Mathlib.Analysis.Complex.RealDeriv

/-! # Actual Gaussian-noise Bobkov estimate for a conjugate kernel

Smooth signed data are tested against the actual standard Gaussian CDF. The
same conjugate probability and source metric give the mixture CDF, density,
and gradient in the estimate. This supplies the geometric input to the
Gaussian-noise proof of Bamler's Theorem 11.1 at lower exponents.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory ProbabilityTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem gradient_gaussian_threshold (g : SmoothRiemannianMetric I M)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h) (ε z : ℝ) (y : M) :
    gradientFun g (fun q => cdf (gaussianReal 0 1) ((z - h q) / ε)) y =
      (-(gaussianPDFReal 0 1 ((z - h y) / ε) / ε)) • gradientFun g h y := by
  have hd := (hasDerivAt_cdf_gaussianReal 0 one_ne_zero ((z - h y) / ε)).comp
    (h y) (((hasDerivAt_id (h y)).const_sub z).div_const ε)
  have hd' : HasDerivAt (fun q : ℝ => cdf (gaussianReal 0 1) ((z - q) / ε))
      (-(gaussianPDFReal 0 1 ((z - h y) / ε) / ε)) (h y) := by
    convert hd using 1
    · ext q; rfl
    · ring
  rw [gradientFun_comp g hd'.differentiableAt (hh.mdifferentiable (by simp) y), hd'.deriv]

/-- Actual Bobkov applied to Gaussian-noise CDF data, with the SAME source gradient. -/
theorem standardGaussianProfile_gaussianSmoothedCDF_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t ε : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h) (hε : 0 < ε)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) (z : ℝ) :
    standardGaussianProfile (gaussianSmoothedCDF (conjugateKernelMeasure g K t x s) h ε z) ≤
      ∫ y, (gaussianPDFReal 0 1 ((z - h y) / ε) / ε) *
        Real.sqrt (ε ^ 2 + 2 * (t - s) *
          (g s).inner y (gradientFun (g s) h y) (gradientFun (g s) h y))
        ∂conjugateKernelMeasure g K t x s := by
  let H : M → ℝ := fun y => cdf (gaussianReal 0 1) ((z - h y) / ε)
  have hH : ContMDiff I 𝓘(ℝ) ∞ H :=
    (contDiff_cdf_gaussianReal 0 one_ne_zero).comp_contMDiff
      ((contMDiff_const.sub hh).div_const ε)
  have hb := bobkov_conjugateKernel hK hg has hst htb hH
    (fun y => ⟨(cdf_gaussianReal_mem_Ioo 0 one_ne_zero ((z - h y) / ε)).1.le,
      (cdf_gaussianReal_mem_Ioo 0 one_ne_zero ((z - h y) / ε)).2.le⟩) hSR x
  change standardGaussianProfile (gaussianSmoothedCDF _ h ε z) ≤ _ at hb
  convert hb using 1
  apply integral_congr_ae
  filter_upwards with y
  dsimp only [H]
  rw [standardGaussianProfile_cdf, gradient_gaussian_threshold (g s) hh]
  simp only [map_smul, smul_apply, smul_eq_mul]
  have hk : 0 ≤ gaussianPDFReal 0 1 ((z - h y) / ε) / ε :=
    div_nonneg (gaussianPDFReal_nonneg _ _ _) hε.le
  have he : gaussianPDFReal 0 1 ((z - h y) / ε) ^ 2 +
      2 * (t - s) * (-(gaussianPDFReal 0 1 ((z - h y) / ε) / ε) *
        (-(gaussianPDFReal 0 1 ((z - h y) / ε) / ε) *
          (g s).inner y (gradientFun (g s) h y) (gradientFun (g s) h y))) =
      (gaussianPDFReal 0 1 ((z - h y) / ε) / ε) ^ 2 *
        (ε ^ 2 + 2 * (t - s) *
          (g s).inner y (gradientFun (g s) h y) (gradientFun (g s) h y)) := by
    field_simp [hε.ne']
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonneg hk]

/-- Compact smooth source geometry supplies a uniform profile-to-density bound. -/
theorem exists_gaussianSmoothedCDF_profile_le_density
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t ε : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h) (hε : 0 < ε)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℝ,
      standardGaussianProfile (gaussianSmoothedCDF (conjugateKernelMeasure g K t x s) h ε z) ≤
        gaussianSmoothedDensity (conjugateKernelMeasure g K t x s) h ε z * B := by
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  let N := fun y => (g s).inner y (gradientFun (g s) h y) (gradientFun (g s) h y)
  let A := fun y => Real.sqrt (ε ^ 2 + 2 * (t - s) * N y)
  have hN : Continuous N := (normGradSqFun_contMDiff (g s) hh).continuous
  have hA : Continuous A := (continuous_const.add (continuous_const.mul hN)).sqrt
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hA.continuousOn
  have hupper (y : M) : A y ≤ B := hB (mem_image_of_mem A (mem_univ y))
  refine ⟨B, (Real.sqrt_nonneg _).trans (hupper x), fun z => ?_⟩
  let k := fun y => gaussianPDFReal 0 1 ((z - h y) / ε) / ε
  have hk : Continuous k := ((continuous_gaussianPDFReal 0 1).comp
    ((continuous_const.sub hh.continuous).div_const ε)).div_const ε
  have hki : Integrable (fun y => k y * A y) μ :=
    (hk.mul hA).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hBi : Integrable (fun y => k y * B) μ :=
    (hk.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ y, k y * A y ∂μ :=
      standardGaussianProfile_gaussianSmoothedCDF_le hK hg has hst htb hh hε hSR x z
    _ ≤ ∫ y, k y * B ∂μ := integral_mono hki hBi (fun y =>
      mul_le_mul_of_nonneg_left (hupper y) (div_nonneg (gaussianPDFReal_nonneg _ _ _) hε.le))
    _ = _ := by rw [integral_mul_const]; rfl

private theorem profile_cdf_two (q : ℝ) :
    standardGaussianProfile (cdf (gaussianReal 0 2) q) =
      Real.sqrt 2 * gaussianPDFReal 0 2 q := by
  have hx : Real.sqrt 2 * (q / Real.sqrt 2) = q := by
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  have hc := cdf_gaussianReal_two_sqrt_two (q / Real.sqrt 2)
  have hp := gaussianPDFReal_two_sqrt_two (q / Real.sqrt 2)
  rw [hx] at hc hp
  rw [hc, standardGaussianProfile_cdf, hp]

/-- The actual quantile derivative has its geometric weighted estimate, with
the exact variance-two normalization and the SAME mixture density. -/
theorem gaussianSmoothedTransport_weighted_deriv_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t ε : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h) (hε : 0 < ε)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun u => (g u).inner y V V) r)
    (x : M) (q : ℝ) :
    let μ := conjugateKernelMeasure g K t x s
    let f := gaussianSmoothedTransport μ h ε
    Real.sqrt 2 * gaussianSmoothedDensity μ h ε (f q) * deriv f q ≤
      ∫ y, (gaussianPDFReal 0 1 ((f q - h y) / ε) / ε) *
        Real.sqrt (ε ^ 2 + 2 * (t - s) *
          (g s).inner y (gradientFun (g s) h y) (gradientFun (g s) h y)) ∂μ := by
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  let f := gaussianSmoothedTransport μ h ε
  have hr := (gaussianSmoothedDensity_pos (μ := μ) hh.continuous hε (f q)).ne'
  have hb := standardGaussianProfile_gaussianSmoothedCDF_le hK hg has hst htb hh hε hSR x (f q)
  rw [gaussianSmoothedCDF_transport (μ := μ) hh.continuous hε, profile_cdf_two] at hb
  change Real.sqrt 2 * gaussianSmoothedDensity μ h ε (f q) * deriv f q ≤ _
  rw [(hasDerivAt_gaussianSmoothedTransport (μ := μ) hh.continuous hε q).deriv]
  convert hb using 1
  change Real.sqrt 2 * gaussianSmoothedDensity μ h ε (f q) *
    (gaussianPDFReal 0 2 q / gaussianSmoothedDensity μ h ε (f q)) =
      Real.sqrt 2 * gaussianPDFReal 0 2 q
  field_simp [hr]

/-- The global derivative bound required by the SAME Gaussian operator is
produced from compact smooth geometry and the actual Bobkov estimate. -/
theorem exists_bound_deriv_gaussianSmoothedTransport
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t ε : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h) (hε : 0 < ε)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun u => (g u).inner y V V) r)
    (x : M) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ q : ℝ,
      ‖deriv (gaussianSmoothedTransport (conjugateKernelMeasure g K t x s) h ε) q‖ ≤ D := by
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  let f := gaussianSmoothedTransport μ h ε
  obtain ⟨B, hB, hb⟩ := exists_gaussianSmoothedCDF_profile_le_density hK hg has hst htb hh hε hSR x
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨B / Real.sqrt 2, div_nonneg hB hs.le, fun q => ?_⟩
  have hr := gaussianSmoothedDensity_pos (μ := μ) hh.continuous hε (f q)
  have hq := hb (f q)
  rw [gaussianSmoothedCDF_transport (μ := μ) hh.continuous hε, profile_cdf_two] at hq
  rw [(hasDerivAt_gaussianSmoothedTransport (μ := μ) hh.continuous hε q).deriv,
    Real.norm_eq_abs, abs_of_nonneg (div_nonneg (gaussianPDFReal_nonneg _ _ _) hr.le)]
  apply (div_le_iff₀ hr).mpr
  calc
    _ ≤ (gaussianSmoothedDensity μ h ε (f q) * B) / Real.sqrt 2 :=
      (le_div_iff₀ hs).mpr (by simpa only [mul_comm] using hq)
    _ = _ := by ring

/-- The SAME Gaussian operator now applies to the actual geometric noise law.
Its derivative-bound hypothesis is produced from geometry, while its actual
mean is the original signed conjugate-kernel mean. The sharp gradient-energy
comparison for the remaining derivative moment is a separate next step. -/
theorem gaussian_noise_moment_le_transport_deriv
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t ε p : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h) (hε : 0 < ε) (hp : p ∈ Icc (1 : ℝ) 2)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun u => (g u).inner y V V) r)
    (x : M) :
    let μ := conjugateKernelMeasure g K t x s
    (∫ q : M × ℝ, |h q.1 + ε * q.2| ^ p ∂μ.prod (gaussianReal 0 1)) ≤
      RicciFlow.Analysis.Gaussian.gaussianPrimitiveLowerCoefficient p *
        ((∫ q, |deriv (gaussianSmoothedTransport μ h ε) q| ^ p ∂gaussianReal 0 2) +
          |∫ y, h y ∂μ| ^ p) := by
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  let f := gaussianSmoothedTransport μ h ε
  let F : ℝ → ℂ := fun q => (f q : ℂ)
  have hf : ContDiff ℝ 2 f := contDiff_two_gaussianSmoothedTransport (μ := μ) hh.continuous hε
  have hF : ContDiff ℝ 2 F := Complex.ofRealCLM.contDiff.comp hf
  have hd (q : ℝ) : deriv F q = Complex.ofReal (deriv f q) :=
    ((hf.differentiable (by norm_num) q).hasDerivAt.ofReal_comp).deriv
  obtain ⟨D, _, hD⟩ := exists_bound_deriv_gaussianSmoothedTransport hK hg has hst htb hh hε hSR x
  have hDF (q : ℝ) : ‖deriv F q‖ ≤ D := by
    rw [hd, Complex.norm_real]
    exact hD q
  have he := RicciFlow.Analysis.Gaussian.gaussian_bounded_deriv_moment_le hp hF hDF
  simp only [hd, F, Complex.norm_real, integral_complex_ofReal, Real.norm_eq_abs] at he
  rw [(integral_norm_rpow_gaussianSmoothedTransport (μ := μ) hh.continuous hε
    (lt_of_lt_of_le zero_lt_one hp.1)).2,
    integral_gaussianSmoothedTransport (μ := μ) hh.continuous hε] at he
  exact he

end RicciFlow.Analysis.Heat.Evolving
