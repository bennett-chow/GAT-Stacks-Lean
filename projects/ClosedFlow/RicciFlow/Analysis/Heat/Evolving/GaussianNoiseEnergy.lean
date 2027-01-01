/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GaussianNoiseBobkov
import RicciFlow.Probability.Gaussian.SmoothedAverage
import RicciFlow.Probability.Gaussian.NoiseLimit

/-! # Sharp integrated gradient energy for the actual Gaussian-noise transport

The actual normalized mixture weights give Jensen and exact signed averaging.
They turn the geometric Bobkov estimate into the sharp variance-two derivative
energy bound, then into the noisy lower-exponent inequality for the SAME
conjugate probability. The actual zero-noise limit yields the smooth lower
branch. Passing to the source C1 regularity remains separate.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory ProbabilityTheory
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem abs_transport_deriv_le_average
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t ε : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h) (hε : 0 < ε)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun u => (g u).inner y V V) r)
    (x : M) (q : ℝ) :
    let μ := conjugateKernelMeasure g K t x s
    let f := gaussianSmoothedTransport μ h ε
    |deriv f q| ≤ gaussianSmoothedAverage μ h ε (fun y =>
      Real.sqrt (ε ^ 2 / 2 + (t - s) *
        (g s).inner y (gradientFun (g s) h y) (gradientFun (g s) h y))) (f q) := by
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  let f := gaussianSmoothedTransport μ h ε
  let N := fun y => (g s).inner y (gradientFun (g s) h y) (gradientFun (g s) h y)
  let A := fun y => Real.sqrt (ε ^ 2 / 2 + (t - s) * N y)
  have hr := gaussianSmoothedDensity_pos (μ := μ) hh.continuous hε (f q)
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hd : 0 ≤ deriv f q := by
    rw [(hasDerivAt_gaussianSmoothedTransport (μ := μ) hh.continuous hε q).deriv]
    exact div_nonneg (gaussianPDFReal_nonneg _ _ _) hr.le
  have hb := gaussianSmoothedTransport_weighted_deriv_le hK hg has hst htb hh hε hSR x q
  change Real.sqrt 2 * gaussianSmoothedDensity μ h ε (f q) * deriv f q ≤ _ at hb
  have he : (∫ y, gaussianNoiseDensity h ε (f q) y *
      Real.sqrt (ε ^ 2 + 2 * (t - s) * N y) ∂μ) =
      Real.sqrt 2 * ∫ y, gaussianNoiseDensity h ε (f q) y * A y ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    have hrad : ε ^ 2 + 2 * (t - s) * N y = 2 * (ε ^ 2 / 2 + (t - s) * N y) := by ring
    rw [hrad, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp only [A]
    ring
  change Real.sqrt 2 * gaussianSmoothedDensity μ h ε (f q) * deriv f q ≤
    ∫ y, gaussianNoiseDensity h ε (f q) y * Real.sqrt (ε ^ 2 + 2 * (t - s) * N y) ∂μ at hb
  rw [he, mul_assoc] at hb
  have hb' := le_of_mul_le_mul_left hb hs
  change |deriv f q| ≤ gaussianSmoothedAverage μ h ε A (f q)
  rw [abs_of_nonneg hd, gaussianSmoothedAverage]
  exact (le_div_iff₀ hr).mpr (by simpa only [mul_comm] using hb')

/-- The actual transport's derivative moment is bounded by the original source
gradient moment with the sharp variance-two energy normalization. -/
theorem integral_deriv_gaussianSmoothedTransport_rpow_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t ε p : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h) (hε : 0 < ε) (hp : 1 ≤ p)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun u => (g u).inner y V V) r)
    (x : M) :
    let μ := conjugateKernelMeasure g K t x s
    (∫ q, |deriv (gaussianSmoothedTransport μ h ε) q| ^ p ∂gaussianReal 0 2) ≤
      ∫ y, (ε ^ 2 / 2 + (t - s) *
        (g s).inner y (gradientFun (g s) h y) (gradientFun (g s) h y)) ^ (p / 2) ∂μ := by
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  let f := gaussianSmoothedTransport μ h ε
  let N := fun y => (g s).inner y (gradientFun (g s) h y) (gradientFun (g s) h y)
  let A := fun y => Real.sqrt (ε ^ 2 / 2 + (t - s) * N y)
  let C := fun y => A y ^ p
  let B := gaussianSmoothedAverage μ h ε C
  have hN : Continuous N := (normGradSqFun_contMDiff (g s) hh).continuous
  have hA : Continuous A := (continuous_const.add (continuous_const.mul hN)).sqrt
  have hC : Continuous C := hA.rpow_const (fun _ => Or.inr (zero_le_one.trans hp))
  have hf := continuous_gaussianSmoothedTransport (μ := μ) hh.continuous hε
  have hB : Continuous B := continuous_gaussianSmoothedAverage hh.continuous hε hC
  have hBi : Integrable B (gaussianSmoothedLaw μ h ε) :=
    integrable_gaussianSmoothedAverage hh.continuous hε hC
  have hBfi : Integrable (fun q => B (f q)) (gaussianReal 0 2) := by
    rw [← map_gaussianSmoothedTransport (μ := μ) hh.continuous hε] at hBi
    exact hBi.comp_aemeasurable hf.measurable.aemeasurable
  have hpoint (q : ℝ) : |deriv f q| ^ p ≤ B (f q) :=
    (Real.rpow_le_rpow (abs_nonneg _)
      (abs_transport_deriv_le_average hK hg has hst htb hh hε hSR x q)
      (zero_le_one.trans hp)).trans
      (gaussianSmoothedAverage_rpow_le hh.continuous hε hA (fun _ => Real.sqrt_nonneg _) hp (f q))
  have hfd := (contDiff_two_gaussianSmoothedTransport (μ := μ) hh.continuous hε).continuous_deriv
    (by norm_num)
  have hLi : Integrable (fun q => |deriv f q| ^ p) (gaussianReal 0 2) :=
    hBfi.mono' (hfd.abs.rpow_const (fun _ => Or.inr (zero_le_one.trans hp))).aestronglyMeasurable
      (Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact hpoint q)
  calc
    _ ≤ ∫ q, B (f q) ∂gaussianReal 0 2 := integral_mono hLi hBfi hpoint
    _ = ∫ z, B z ∂gaussianSmoothedLaw μ h ε := by
      rw [← map_gaussianSmoothedTransport (μ := μ) hh.continuous hε,
        integral_map hf.measurable.aemeasurable hB.aestronglyMeasurable]
    _ = ∫ y, C y ∂μ := integral_gaussianSmoothedAverage hh.continuous hε hC
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      have hN0 : 0 ≤ N y := metric_inner_self_nonneg (g s) y _
      have hr : 0 ≤ ε ^ 2 / 2 + (t - s) * N y := by positivity
      dsimp only [C, A]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr]
      congr 1
      ring

/-- The actual positive-noise geometric inequality on the lower exponent branch;
both the derivative estimate and the original signed mean are produced. -/
theorem gaussian_noise_moment_le_gradient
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
        ((∫ y, (ε ^ 2 / 2 + (t - s) *
          (g s).inner y (gradientFun (g s) h y) (gradientFun (g s) h y)) ^ (p / 2) ∂μ) +
          |∫ y, h y ∂μ| ^ p) := by
  apply (gaussian_noise_moment_le_transport_deriv hK hg has hst htb hh hε hp hSR x).trans
  exact mul_le_mul_of_nonneg_left
    (add_le_add
      (integral_deriv_gaussianSmoothedTransport_rpow_le hK hg has hst htb hh hε hp.1 hSR x) le_rfl)
    (by unfold RicciFlow.Analysis.Gaussian.gaussianPrimitiveLowerCoefficient; positivity)

/-- The lower-exponent geometric inequality for smooth signed data, with the
continuous sharp-endpoint coefficient and the original conjugate reference. -/
theorem kernel_lp_poincare_power_le_two_smooth
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t p : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h) (hp : p ∈ Icc (1 : ℝ) 2)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun u => (g u).inner y V V) r)
    (x : M) :
    let μ := conjugateKernelMeasure g K t x s
    (∫ y, |h y| ^ p ∂μ) ≤
      RicciFlow.Analysis.Gaussian.gaussianPrimitiveLowerCoefficient p *
        ((t - s) ^ (p / 2) * (∫ y,
          ((g s).inner y (gradientFun (g s) h y) (gradientFun (g s) h y)) ^ (p / 2) ∂μ) +
          |∫ y, h y ∂μ| ^ p) := by
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  apply moment_le_of_gaussianNoise_bounds (μ := μ) hh.continuous
    (normGradSqFun_contMDiff (g s) hh).continuous
    (fun y => metric_inner_self_nonneg (g s) y _) (sub_nonneg.mpr hst.le) hp
  intro ε hε
  exact gaussian_noise_moment_le_gradient hK hg has hst htb hh hε hp hSR x

end RicciFlow.Analysis.Heat.Evolving
