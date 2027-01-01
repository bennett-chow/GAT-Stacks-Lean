/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.BobkovInterpolation
import RicciFlow.Analysis.Heat.Evolving.KernelOrder
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.DenselyOrdered
/-! # Bobkov inequality for a supplied evolving heat kernel

On a closed super-Ricci background the actual conjugate probability satisfies
the variance-one Gaussian profile inequality, with coefficient `2 * (t - s)`.
Smooth initial data may attain both zero and one. The same explicit `K, hK`
provides evolution, probability and terminal comparison throughout.

Separated data use the actual Bobkov heat subsolution. General data follow
by affine interior approximation and continuity of parameter integrals on
compact space. No endpoint differentiability of the Gaussian profile is used.
This proves the conditional analytic inequality, not heat-kernel existence.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter Manifold MeasureTheory ProbabilityTheory
open scoped ContDiff Topology Manifold BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem kernelEvolution_bobkov_of_separated
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t ε : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h) (hε : 0 < ε)
    (hbound : ∀ y, h y ∈ Icc ε (1 - ε))
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) :
    standardGaussianProfile (kernelEvolution g K s h t x) ≤
      kernelEvolution g K s (fun y => Real.sqrt (standardGaussianProfile (h y) ^ 2 +
        2 * (t - s) * (g s).inner y (gradientFun (g s) h y) (gradientFun (g s) h y))) t x := by
  let u := kernelEvolution g K s h
  have hs : s ∈ Ico a b := ⟨has,hst.trans_le htb⟩
  have hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry u) (Ioo s t ×ˢ univ) :=
    (hK.smoothPositiveTimeData s hs h hh.continuous).mono
      (fun p hp => ⟨⟨hp.1.1,hp.1.2.le.trans htb⟩,hp.2⟩)
  have huc : ContinuousOn (Function.uncurry u) (Icc s t ×ˢ univ) :=
    (hK.solvesContinuousData s hs h hh.continuous).continuous.mono
      (fun p hp => ⟨⟨hp.1.1,hp.1.2.trans htb⟩,hp.2⟩)
  have hb (r : ℝ) (hr : r ∈ Icc s t) (y : M) : u r y ∈ Icc ε (1 - ε) :=
    hK.kernelEvolution_mem_Icc_of_bounds has hr.1 (hr.2.trans htb) hh.continuous hbound y
  have hi (r : ℝ) (hr : r ∈ Icc s t) (y : M) : u r y ∈ Ioo (0 : ℝ) 1 :=
    ⟨hε.trans_le (hb r hr y).1, lt_of_le_of_lt (hb r hr y).2 (by linarith)⟩
  have hN := gradient_norm_sq_continuousOn_family g (J := Icc s t)
    (hg.contMDiffOn.mono (fun p hp => ⟨⟨has.trans hp.1.1,hp.1.2.trans htb⟩,hp.2⟩)) u
    ((hK.smoothInitial s hs h hh).mono
      (fun p hp => ⟨⟨hp.1.1,hp.1.2.trans htb⟩,hp.2⟩))
  have hP : ContinuousOn (fun p : ℝ × M => standardGaussianProfile (u p.1 p.2))
      (Icc s t ×ˢ univ) :=
    continuousOn_standardGaussianProfile.comp huc
      (fun p hp => ⟨(hi p.1 hp.1 p.2).1.le,(hi p.1 hp.1 p.2).2.le⟩)
  have hQc : ContinuousOn (Function.uncurry (bobkovField g t u)) (Icc s t ×ˢ univ) :=
    ((hP.pow 2).add ((continuousOn_const.mul
      (continuousOn_const.sub continuousOn_fst)).mul hN)).sqrt
  have hi' (r : ℝ) (hr : r ∈ Ioo s t) (y : M) := hi r ⟨hr.1.le,hr.2.le⟩ y
  have hQm := bobkovField_contMDiffOn hg has htb u hu hi'
  have hcomp := subsolution_le_kernelEvolution hK hg has hst htb (bobkovField g t u)
    hQm hQc (fun r hr y => bobkovField_subsolution hg has htb u hu hi' hr
      (fun z => (hK.solvesContinuousData s hs h hh.continuous).equation r
        ⟨hr.1,hr.2.trans_le htb⟩ z) (hSR r hr) y) x
  rw [bobkovField_terminal] at hcomp
  have hu0 : u s = h := by
    funext y
    exact kernelEvolution_self g K s h y
  change standardGaussianProfile (u t x) ≤
    kernelEvolution g K s (fun y => bobkovField g t u s y) t x at hcomp
  simpa only [bobkovField,bobkovSquaredField,hu0] using hcomp
/-- Bobkov's inequality for the actual conjugate kernel and general smooth [0,1] data. -/
theorem bobkov_conjugateKernel
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h) (hbound : ∀ y, h y ∈ Icc (0 : ℝ) 1)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) :
    standardGaussianProfile (∫ y, h y ∂conjugateKernelMeasure g K t x s) ≤
      ∫ y, Real.sqrt (standardGaussianProfile (h y) ^ 2 +
        2 * (t - s) * (g s).inner y (gradientFun (g s) h y) (gradientFun (g s) h y))
        ∂conjugateKernelMeasure g K t x s := by
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  let φ := fun ε y => (1 - 2 * ε) * h y + ε
  let G := fun y => (g s).inner y (gradientFun (g s) h y) (gradientFun (g s) h y)
  let F := fun ε y => Real.sqrt (standardGaussianProfile (φ ε y) ^ 2 +
    2 * (t - s)*(1 - 2 * ε)^2*G y)
  have hφ (ε : ℝ) : ContMDiff I 𝓘(ℝ) ∞ (φ ε) :=
    (contMDiff_const.mul hh).add contMDiff_const
  have hφc : Continuous (Function.uncurry φ) :=
    ((continuous_const.sub (continuous_const.mul continuous_fst)).mul
      (hh.continuous.comp continuous_snd)).add continuous_fst
  have hb (ε : ℝ) (he : ε ∈ Icc (0 : ℝ) (1 / 2)) (y : M) : φ ε y ∈ Icc ε (1 - ε) := by
    have hc : 0 ≤ 1 - 2 * ε := by linarith [he.2]
    have hlow := mul_nonneg hc (hbound y).1
    have hupp := mul_le_mul_of_nonneg_left (hbound y).2 hc
    dsimp only [φ]
    constructor <;> nlinarith only [hlow,hupp]
  have hb01 (ε : ℝ) (he : ε ∈ Icc (0 : ℝ) (1 / 2)) (y : M) :
      φ ε y ∈ Icc (0 : ℝ) 1 :=
    ⟨he.1.trans (hb ε he y).1,(hb ε he y).2.trans (by linarith [he.1])⟩
  have hgrad (ε : ℝ) (y : M) : gradientFun (g s) (φ ε) y =
      (1 - 2 * ε) • gradientFun (g s) h y := by
    have hd : MDifferentiableAt I 𝓘(ℝ) (fun z => (1 - 2 * ε) * h z) y := by
      simpa only [Pi.mul_def] using
        (mdifferentiableAt_const (c := 1 - 2 * ε)).mul (hh.mdifferentiable (by simp) y)
    rw [show φ ε = (fun z => (1 - 2 * ε) * h z + ε) from rfl,
      gradientFun_add (g s) hd mdifferentiableAt_const, gradientFun_const, add_zero]
    exact gradientFun_const_smul (g s) (1 - 2 * ε) (hh.mdifferentiable (by simp) y)
  have hG : Continuous G := by
    have hcont := (normGradSqFun_contMDiff (g s) hh).continuous
    change Continuous
      (fun y => (g s).inner y (gradFun (g s) h y) (gradFun (g s) h y)) at hcont
    simpa only [← gradient_eq_gradFun] using hcont
  have hP : ContinuousOn (fun p : ℝ × M => standardGaussianProfile (φ p.1 p.2))
      (Icc (0 : ℝ) (1 / 2) ×ˢ univ) :=
    continuousOn_standardGaussianProfile.comp hφc.continuousOn
      (fun p hp => hb01 p.1 hp.1 p.2)
  have hFc : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) (1 / 2) ×ˢ univ) := by
    exact ((hP.pow 2).add ((continuousOn_const.mul
      ((continuousOn_const.sub (continuousOn_const.mul continuousOn_fst)).pow 2)).mul
        (hG.comp continuous_snd).continuousOn)).sqrt
  have hR : ContinuousOn (fun ε => ∫ y, F ε y ∂μ) (Icc (0 : ℝ) (1 / 2)) :=
    continuousOn_integral_of_compact_support isCompact_univ hFc
      (fun _ y _ hy => (hy (mem_univ y)).elim)
  have hmean : ContinuousOn (fun ε => ∫ y, φ ε y ∂μ) (Icc (0 : ℝ) (1 / 2)) :=
    continuousOn_integral_of_compact_support isCompact_univ hφc.continuousOn
      (fun _ y _ hy => (hy (mem_univ y)).elim)
  have hmean01 (ε : ℝ) (he : ε ∈ Icc (0 : ℝ) (1 / 2)) :
      (∫ y, φ ε y ∂μ) ∈ Icc (0 : ℝ) 1 := by
    have h := hK.kernelEvolution_mem_Icc_of_bounds has hst.le htb (hφ ε).continuous (hb01 ε he) x
    rwa [hK.kernelEvolution_eq_integral has hst.le htb x] at h
  have hL : ContinuousOn (fun ε => standardGaussianProfile (∫ y, φ ε y ∂μ))
      (Icc (0 : ℝ) (1 / 2)) := continuousOn_standardGaussianProfile.comp hmean hmean01
  have hsep (ε : ℝ) (he : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
      standardGaussianProfile (∫ y, φ ε y ∂μ) ≤ ∫ y, F ε y ∂μ := by
    have h := kernelEvolution_bobkov_of_separated hK hg has hst htb
      (hφ ε) he.1 (hb ε ⟨he.1.le,he.2.le⟩) hSR x
    rw [hK.kernelEvolution_eq_integral has hst.le htb x,
      hK.kernelEvolution_eq_integral has hst.le htb x] at h
    convert h using 1
    apply integral_congr_ae
    filter_upwards with y
    dsimp only [F]
    rw [hgrad]
    simp only [map_smul,smul_apply,smul_eq_mul]
    congr 1
    dsimp only [G]
    ring
  have hcl : closure (Ioo (0 : ℝ) (1 / 2)) = Icc (0 : ℝ) (1 / 2) :=
    closure_Ioo (by norm_num)
  have h0 := le_on_closure hsep (by rwa [hcl]) (by rwa [hcl])
    (show (0 : ℝ) ∈ closure (Ioo (0 : ℝ) (1 / 2)) by rw [hcl]; norm_num)
  simpa only [φ,F,G,zero_mul,mul_zero,sub_zero,one_mul,add_zero,one_pow,mul_one] using h0
/-- The profile-plus-gradient consequence used for weighted perimeter approximation. -/
theorem bobkov_conjugateKernel_le_profile_add_gradient
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h) (hbound : ∀ y, h y ∈ Icc (0 : ℝ) 1)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) :
    standardGaussianProfile (∫ y, h y ∂conjugateKernelMeasure g K t x s) ≤
      (∫ y, standardGaussianProfile (h y) ∂conjugateKernelMeasure g K t x s) +
        Real.sqrt (2 * (t - s)) * ∫ y,
          Real.sqrt ((g s).inner y (gradientFun (g s) h y) (gradientFun (g s) h y))
          ∂conjugateKernelMeasure g K t x s := by
  let μ := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  let N := fun y => (g s).inner y (gradientFun (g s) h y) (gradientFun (g s) h y)
  have hP : Continuous (fun y => standardGaussianProfile (h y)) :=
    continuousOn_standardGaussianProfile.comp_continuous hh.continuous hbound
  have hN : Continuous N := by
    have hcont := (normGradSqFun_contMDiff (g s) hh).continuous
    change Continuous
      (fun y => (g s).inner y (gradFun (g s) h y) (gradFun (g s) h y)) at hcont
    simpa only [← gradient_eq_gradFun] using hcont
  have hiP : Integrable (fun y => standardGaussianProfile (h y)) μ :=
    hP.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiG : Integrable (fun y => Real.sqrt (N y)) μ :=
    hN.sqrt.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiF : Integrable (fun y => Real.sqrt
      (standardGaussianProfile (h y) ^ 2 + 2 * (t - s) * N y)) μ :=
    ((hP.pow 2).add (continuous_const.mul hN)).sqrt.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt (y : M) : Real.sqrt (standardGaussianProfile (h y) ^ 2 + 2 * (t - s) * N y) ≤
      standardGaussianProfile (h y) + Real.sqrt (2 * (t - s)) * Real.sqrt (N y) := by
    have hI : 0 ≤ standardGaussianProfile (h y) := by
      by_cases hy : h y ∈ Ioo (0 : ℝ) 1
      · exact (standardGaussianProfile_pos hy).le
      · simp [standardGaussianProfile,hy]
    have hnn : 0 ≤ N y := metric_inner_self_nonneg (g s) y _
    have hc : 0 ≤ 2 * (t - s) := by positivity
    have hs : (Real.sqrt (2 * (t - s)) * Real.sqrt (N y)) ^ 2 = 2 * (t - s) * N y := by
      rw [mul_pow,Real.sq_sqrt hc,Real.sq_sqrt hnn]
    have hn := mul_nonneg (Real.sqrt_nonneg (2 * (t - s))) (Real.sqrt_nonneg (N y))
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg hI hn, ?_⟩
    nlinarith only [hs,mul_nonneg hI hn]
  have hb := bobkov_conjugateKernel hK hg has hst htb hh hbound hSR x
  have hm := integral_mono hiF (hiP.add (hiG.const_mul (Real.sqrt (2 * (t - s))))) hpt
  simp only [Pi.add_def] at hm
  rw [integral_add hiP (hiG.const_mul _),integral_const_mul] at hm
  exact hb.trans hm
end RicciFlow.Analysis.Heat.Evolving
