/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GaussianProfile
import RicciFlow.Probability.Gaussian.ProfileComparison
import RicciFlow.Probability.Gaussian.ProfileIntegral
import RicciFlow.Probability.SmoothThreshold
import RicciFlow.Analysis.Sobolev.WeightedApproximation
import RicciFlow.Probability.CenteredFirstMoment
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion

/-! # Sharp first-moment Poincare inequality for a supplied heat kernel

Bamler arXiv:2008.07093v3, Theorem11.1 at p=1; ER-HEAT-l1-poincare.
The smooth-data case follows from actual Bobkov and finite-level smooth
threshold integration. Pinned weighted Sobolev approximation extends it to C1
data. Native Euclidean optimality is proved in Kernel.EuclideanL1Poincare.
This does not construct a heat kernel.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

open Manifold ProbabilityTheory
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure

namespace RicciFlow.Analysis.Heat.Evolving
section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem gradient_norm_smoothTransition (g : SmoothRiemannianMetric I M)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h) {ε : ℝ} (hε : 0 < ε)
    (r : ℝ) (x : M) :
    let F := fun y => Real.smoothTransition ((h y-r)/ε)
    Real.sqrt (g.inner x (gradientFun g F x) (gradientFun g F x)) =
      deriv Real.smoothTransition ((h x-r)/ε)/ε *
        Real.sqrt (g.inner x (gradientFun g h x) (gradientFun g h x)) := by
  dsimp only
  have hθ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff (n := ⊤)
  have hd := ((hθ.differentiable (by simp) ((h x-r)/ε)).hasDerivAt).comp (h x)
    (((hasDerivAt_id (h x)).sub_const r).div_const ε)
  have hd' : HasDerivAt (fun z : ℝ => Real.smoothTransition ((z-r)/ε))
      (deriv Real.smoothTransition ((h x-r)/ε)/ε) (h x) := by
    convert hd using 1
    · ext z; rfl
    · ring
  rw [gradientFun_comp g hd'.differentiableAt (hh.mdifferentiable (by simp) x),
    hd'.deriv, DifferentialGeometry.Geometry.Riemannian.sqrt_inner_smul,
    abs_of_nonneg (div_nonneg Real.smoothTransition.monotone.deriv_nonneg hε.le)]

/-- Sharp L1 Poincare inequality for smooth data and the supplied conjugate kernel. -/
theorem integral_abs_sub_integral_conjugateKernel_le_gradient_of_smooth
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) :
    (∫ y, |h y - ∫ z, h z ∂conjugateKernelMeasure g K t x s|
      ∂conjugateKernelMeasure g K t x s) ≤ Real.sqrt (Real.pi * (t-s)) *
        ∫ y, Real.sqrt ((g s).inner y (gradientFun (g s) h y) (gradientFun (g s) h y))
          ∂conjugateKernelMeasure g K t x s := by
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  let N : M → ℝ := fun y => Real.sqrt ((g s).inner y
    (gradientFun (g s) h y) (gradientFun (g s) h y))
  have hN : Continuous N := by
    have hn := (normGradSqFun_contMDiff (g s) hh).continuous.sqrt
    exact hn
  obtain ⟨m, hm⟩ := isCompact_univ.bddBelow_image hh.continuous.continuousOn
  obtain ⟨U, hU⟩ := isCompact_univ.bddAbove_image hh.continuous.continuousOn
  have hb (y : M) : m ≤ h y ∧ h y ≤ U :=
    ⟨hm (mem_image_of_mem h (mem_univ y)), hU (mem_image_of_mem h (mem_univ y))⟩
  have hmU : m ≤ U := (hb x).1.trans (hb x).2
  have hθ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff (n := ⊤)
  have hI : 0 < standardGaussianProfile (1/2) := standardGaussianProfile_pos (by norm_num)
  have hconstant : Real.sqrt (2*(t-s)) =
      2*standardGaussianProfile (1/2)*Real.sqrt (Real.pi*(t-s)) := by
    rw [standardGaussianProfile_half]
    have hp : 0 < Real.sqrt (2*Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hq : Real.sqrt (2*(t-s))*Real.sqrt (2*Real.pi) = 2*Real.sqrt (Real.pi*(t-s)) := by
      rw [← Real.sqrt_mul (by positivity)]
      calc
        _ = Real.sqrt (4*(Real.pi*(t-s))) := by congr 1; ring
        _ = _ := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4=2 by norm_num]
    calc
      _ = (2*Real.sqrt (Real.pi*(t-s)))/Real.sqrt (2*Real.pi) := (eq_div_iff hp.ne').mpr hq
      _ = _ := by ring
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε : ℝ := 2*δ
  have hε : 0 < ε := by dsimp [ε]; positivity
  let L : ℝ := m-ε
  have hLU : L ≤ U := by dsimp [L]; linarith
  have hbound (y : M) : L+ε ≤ h y ∧ h y ≤ U := by
    dsimp [L]
    constructor <;> linarith [(hb y).1, (hb y).2]
  let F : ℝ → M → ℝ := fun r y => Real.smoothTransition ((h y-r)/ε)
  let A : ℝ → ℝ := fun r => ∫ y, F r y ∂μ
  let P : ℝ → M → ℝ := fun r y => standardGaussianProfile (F r y)
  let G : ℝ → M → ℝ := fun r y => deriv Real.smoothTransition ((h y-r)/ε)/ε*N y
  have hF : Continuous (Function.uncurry F) := hθ.continuous.comp
    (((hh.continuous.comp continuous_snd).sub continuous_fst).div_const ε)
  have hA : Continuous A := continuous_integral_of_compact hF
  have hFi (r : ℝ) : Integrable (F r) μ :=
    (hF.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hAb (r : ℝ) : A r ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact integral_nonneg (fun y => Real.smoothTransition.nonneg _)
    · have hm := integral_mono (hFi r) (integrable_const (1 : ℝ))
        (fun y => Real.smoothTransition.le_one ((h y-r)/ε))
      simpa using hm
  have hP : Continuous (Function.uncurry P) := continuousOn_standardGaussianProfile.comp_continuous
    hF (fun z => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
  have hG : Continuous (Function.uncurry G) :=
    (((hθ.continuous_deriv (by simp)).comp
      (((hh.continuous.comp continuous_snd).sub continuous_fst).div_const ε)).div_const ε).mul
      (hN.comp continuous_snd)
  have hPt (y : M) : (∫ r in Icc L U, P r y) ≤ ε*standardGaussianProfile (1/2) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hLU]
    exact intervalIntegral_profile_scaled_smoothTransition hε (hbound y).1 (hbound y).2
  have hGt (y : M) : (∫ r in Icc L U, G r y) = N y := by
    dsimp only [G]
    rw [integral_mul_const, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hLU,
      Real.smoothTransition.intervalIntegral_scaled_deriv hε (hbound y).1 (hbound y).2, one_mul]
  have hPint : (∫ r in Icc L U, ∫ y, P r y ∂μ) ≤ ε*standardGaussianProfile (1/2) := by
    rw [integral_Icc_integral_swap_of_continuous hP]
    have hi := (integrable_Icc_prod_of_continuous (μ := μ) hP L U).integral_prod_right
    have hm := integral_mono hi (integrable_const (ε*standardGaussianProfile (1/2))) hPt
    simpa using hm
  have hGint : (∫ r in Icc L U, ∫ y, G r y ∂μ) = ∫ y, N y ∂μ := by
    rw [integral_Icc_integral_swap_of_continuous hG]
    simp_rw [hGt]
  have hB (r : ℝ) : 4*standardGaussianProfile (1/2)*A r*(1-A r) ≤
      (∫ y, P r y ∂μ)+Real.sqrt (2*(t-s))*(∫ y, G r y ∂μ) := by
    apply (standardGaussianProfile_product_le (hAb r)).trans
    have hFm : ContMDiff I 𝓘(ℝ) ∞ (F r) := hθ.contMDiff.comp ((hh.sub contMDiff_const).div_const ε)
    have hbk := bobkov_conjugateKernel_le_profile_add_gradient hK hg has hst htb hFm
      (fun y => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩) hSR x
    simpa only [gradient_norm_smoothTransition (g s) hh hε r, F, P, G, N, A, μ] using hbk
  have hiL : IntegrableOn (fun r => 4*standardGaussianProfile (1/2)*A r*(1-A r)) (Icc L U) :=
    ((continuous_const.mul hA).mul (continuous_const.sub hA)).continuousOn.integrableOn_Icc
  have hiR : IntegrableOn
      (fun r => (∫ y, P r y ∂μ)+Real.sqrt (2*(t-s))*(∫ y, G r y ∂μ)) (Icc L U) :=
    ((continuous_integral_of_compact hP).add
      (continuous_const.mul (continuous_integral_of_compact hG))).continuousOn.integrableOn_Icc
  have hBI := integral_mono hiL hiR hB
  have hPL := (continuous_integral_of_compact (μ := μ) hP).continuousOn.integrableOn_Icc
    (μ := volume) (a := L) (b := U)
  have hGL := (continuous_integral_of_compact (μ := μ) hG).continuousOn.integrableOn_Icc
    (μ := volume) (a := L) (b := U)
  rw [integral_add hPL (hGL.const_mul _), integral_const_mul, hGint] at hBI
  have hLi : (∫ r in Icc L U, 4*standardGaussianProfile (1/2)*A r*(1-A r)) =
      4*standardGaussianProfile (1/2)*(∫ r in Icc L U, A r*(1-A r)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with r
    ring
  rw [hLi] at hBI
  have hcent := integral_abs_sub_integral_le_smoothThreshold (μ := μ) hh.continuous hε hbound
  rw [hconstant] at hBI
  change (∫ y, |h y-∫ z, h z ∂μ| ∂μ) ≤ Real.sqrt (Real.pi*(t-s))*(∫ y, N y ∂μ)+δ
  change (∫ y, |h y-∫ z, h z ∂μ| ∂μ) ≤ 2*(∫ r in Icc L U, A r*(1-A r)) at hcent
  dsimp only [ε] at hPint
  nlinarith [mul_le_mul_of_nonneg_left hcent hI.le]

end
end RicciFlow.Analysis.Heat.Evolving

namespace RicciFlow.Analysis.Heat.Evolving
section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Bamler Theorem11.1 at p=1 for C1 data, conditional on the same supplied kernel. -/
theorem integral_abs_sub_integral_conjugateKernel_le_gradient
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) 1 h)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) :
    (∫ y, |h y - ∫ z, h z ∂conjugateKernelMeasure g K t x s|
      ∂conjugateKernelMeasure g K t x s) ≤ Real.sqrt (Real.pi * (t-s)) *
        ∫ y, Real.sqrt ((g s).inner y (gradientFun (g s) h y) (gradientFun (g s) h y))
          ∂conjugateKernelMeasure g K t x s := by
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  let C : ℝ := Real.sqrt (Real.pi*(t-s))
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hk : Continuous (fun y => K x t y s) :=
    (hK.smooth.contMDiff_spatial has hst htb).continuous.comp
      (continuous_const.prodMk continuous_id)
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hk.continuousOn
  have hdom : μ ≤ ENNReal.ofReal B • riemannianVolumeMeasure I M (g s) := by
    change conjugateKernelMeasure g K t x s ≤ _
    rw [conjugateKernelMeasure_of_lt g K hst]
    change (sliceVolume g s).withDensity _ ≤ ENNReal.ofReal B • sliceVolume g s
    rw [← withDensity_const]
    apply withDensity_mono
    exact Eventually.of_forall
      (fun y => ENNReal.ofReal_le_ofReal (hB (mem_image_of_mem _ (mem_univ y))))
  have hac := Measure.absolutelyContinuous_of_le_smul hdom
  let N : (M → ℝ) → M → ℝ := fun u y => Real.sqrt ((g s).inner y
    (gradientFun (g s) u y) (gradientFun (g s) u y))
  have hhi : Integrable h μ :=
    hh.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hNi : Integrable (N h) μ := integrable_gradient_norm_of_contMDiff (g s) hh hac
  apply le_of_forall_pos_le_add
  intro δ hδ
  let η : ℝ := δ/(C+2)
  have hη : 0 < η := div_pos hδ (by positivity)
  obtain ⟨φ, hφ, hval, herr⟩ :=
    exists_contMDiff_integral_errors_le (g s) hh ENNReal.ofReal_ne_top hdom hη
  have hφ1 : ContMDiff I 𝓘(ℝ) 1 φ := hφ.of_le (by simp)
  have hφi : Integrable φ μ :=
    hφ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hNφi : Integrable (N φ) μ := integrable_gradient_norm_of_contMDiff (g s) hφ1 hac
  have hNdi : Integrable (N (fun y => h y-φ y)) μ :=
    integrable_gradient_norm_of_contMDiff (g s) (hh.sub hφ1) hac
  have hpt (y : M) : N φ y ≤ N h y+N (fun z => h z-φ z) y := by
    have he : gradientFun (g s) φ y = gradientFun (g s) h y+
        (-1 : ℝ) • gradientFun (g s) (fun z => h z-φ z) y := by
      rw [gradientFun_sub (g s) (hh.mdifferentiable (by norm_num) y)
        (hφ1.mdifferentiable (by norm_num) y), neg_one_smul]
      abel
    dsimp only [N]
    conv_lhs => rw [he]
    have ht := (g s).gNorm_add_le y (gradientFun (g s) h y)
      ((-1 : ℝ) • gradientFun (g s) (fun z => h z-φ z) y)
    simpa only [Geometry.Riemannian.sqrt_inner_smul, abs_neg, abs_one, one_mul] using ht
  have hgint := integral_mono hNφi (hNi.add hNdi) hpt
  simp only [Pi.add_apply] at hgint
  rw [integral_add hNi hNdi] at hgint
  have hcent := integral_abs_sub_integral_le_add_two_mul_integral_abs_sub hhi hφi
  have hsm := integral_abs_sub_integral_conjugateKernel_le_gradient_of_smooth
    hK hg has hst htb hφ hSR x
  change (∫ y, |φ y-∫ z, φ z ∂μ| ∂μ) ≤ C*(∫ y, N φ y ∂μ) at hsm
  change (∫ y, N (fun z => h z-φ z) y ∂μ) ≤ η at herr
  change (∫ y, |h y-∫ z, h z ∂μ| ∂μ) ≤ C*(∫ y, N h y ∂μ)+δ
  have herror : (C+2)*η = δ := by dsimp [η]; field_simp
  nlinarith [mul_le_mul_of_nonneg_left hgint hC]

end
end RicciFlow.Analysis.Heat.Evolving
