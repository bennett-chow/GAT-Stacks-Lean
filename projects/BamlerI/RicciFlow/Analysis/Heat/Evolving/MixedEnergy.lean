/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.Semigroup
import RicciFlow.Analysis.Parabolic.AdjointMixedEnergy
import RicciFlow.Geometry.Operator.Gradient.InnerFamilyContinuity

/-! # Same-kernel mixed heat covariance and absolute gradient errors

The covariance identity applies to continuous initial data. Smooth initial data
also give actual absolute mixed-gradient integrability through both endpoints.
No curvature sign or extra kernel law is used.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Parabolic
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
omit [I.Boundaryless] in
/-- The totalized kernel integral commutes with a fixed real scalar. -/
theorem kernelEvolution_const_mul (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (s r c : ℝ) (φ : M → ℝ) (x : M) :
    kernelEvolution g K s (fun y => c * φ y) r x = c * kernelEvolution g K s φ r x := by
  by_cases hr : r = s
  · subst r
    simp only [kernelEvolution_self]
  · simp only [kernelEvolution, ite_eq_right hr]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    ring

/-- The actual mixed gradient pairing of two forward evolutions from the same time. -/
def kernelHeatGradientPairing (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s : ℝ) (φ ψ : M → ℝ) (r : ℝ) (y : M) : ℝ :=
  (g r).inner y (gradientFun (g r) (kernelEvolution g K s φ r) y)
    (gradientFun (g r) (kernelEvolution g K s ψ r) y)

/-- Mixed heat covariance for continuous initial data, with the same actual
kernel and finite endpoint measures. No curvature sign or mixed L1 premise. -/
theorem kernelEvolution_covariance_energy
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ ψ : M → ℝ) (hφ : Continuous φ) (hψ : Continuous ψ) (x : M) :
    IntervalIntegrable (fun r => ∫ y, kernelHeatGradientPairing g K s φ ψ r y
      ∂conjugateKernelMeasure g K t x r) volume s t ∧
    (∫ y, φ y * ψ y ∂conjugateKernelMeasure g K t x s) -
      (∫ y, φ y ∂conjugateKernelMeasure g K t x s) *
        (∫ y, ψ y ∂conjugateKernelMeasure g K t x s) =
      2 * ∫ r in s..t, ∫ y, kernelHeatGradientPairing g K s φ ψ r y
        ∂conjugateKernelMeasure g K t x r := by
  let u := kernelEvolution g K s φ
  let v := kernelEvolution g K s ψ
  let ν := conjugateKernelFiniteFamily g K hK htb x
  have hs : s ∈ Ico a b := ⟨has, hst.trans_le htb⟩
  have h := adjoint_density_heat_covariance hst x g
    (fun α i j => (chartGramMatrix_joint_contMDiffOn g (Icc a b) hg.contMDiffOn α i j).mono
      (fun p hp => ⟨⟨has.trans hp.1.1.le, hp.1.2.le.trans htb⟩, hp.2⟩))
    (fun r y => K x t y r) u v
    ((hK.smooth.contMDiff_earlier htb x).mono
      (fun p hp => ⟨⟨has.trans hp.1.1.le, hp.1.2⟩, hp.2⟩))
    ((hK.smoothPositiveTimeData s hs φ hφ).mono
      (fun p hp => ⟨⟨hp.1.1, hp.1.2.le.trans htb⟩, hp.2⟩))
    ((hK.smoothPositiveTimeData s hs ψ hψ).mono
      (fun p hp => ⟨⟨hp.1.1, hp.1.2.le.trans htb⟩, hp.2⟩))
    ((hK.solvesContinuousData s hs ψ hψ).continuous.mono
      (fun p hp => ⟨⟨hp.1.1, hp.1.2.trans htb⟩, hp.2⟩))
    ((hK.solvesContinuousData s hs φ hφ).continuous.mono
      (fun p hp => ⟨⟨hp.1.1, hp.1.2.trans htb⟩, hp.2⟩))
    (fun r hr y => (hK.positive r t (has.trans hr.1.le) hr.2 htb x y).le)
    (fun r hr y => hK.adjoint_hasDerivAt ⟨has.trans_lt hr.1, hr.2⟩ htb x y)
    ν (fun r hr => by rw [coe_conjugateKernelFiniteFamily hK htb x
      ⟨has.trans hr.1.le, hr.2.le⟩, conjugateKernelMeasure_of_lt g K hr.2]; rfl)
    (hK.tendsto_conjugateKernelFiniteFamily_left hg has hst htb x)
    (hK.tendsto_conjugateKernelFiniteFamily_right hg (has.trans_lt hst) htb x)
    (fun r hr y => (hK.solvesContinuousData s hs φ hφ).equation r
      ⟨hr.1, hr.2.trans_le htb⟩ y)
    (fun r hr y => (hK.solvesContinuousData s hs ψ hψ).equation r
      ⟨hr.1, hr.2.trans_le htb⟩ y)
  have he (r : ℝ) (hr : r ∈ Icc s t) :
      (∫ y, (g r).inner y (gradientFun (g r) (u r) y)
        (gradientFun (g r) (v r) y) ∂(ν r : Measure M)) =
      ∫ y, kernelHeatGradientPairing g K s φ ψ r y
        ∂conjugateKernelMeasure g K t x r := by
    rw [coe_conjugateKernelFiniteFamily hK htb x ⟨has.trans hr.1, hr.2⟩]
    rfl
  refine ⟨h.2.1.congr_uIoo (fun r hr => he r (by
    rw [uIoo_of_le hst.le] at hr
    exact ⟨hr.1.le, hr.2.le⟩)), ?_⟩
  have hi := h.2.2
  rw [intervalIntegral.integral_congr_Ioo_of_le hst.le
    (fun r hr => he r ⟨hr.1.le, hr.2.le⟩)] at hi
  simpa only [u, v, ν, kernelEvolution_self,
    coe_conjugateKernelFiniteFamily hK htb x ⟨has, hst.le⟩] using hi

/-- Smooth initial data give actual joint gradient-pairing continuity through
both physical endpoints. No sign is imposed on the mixed pairing. -/
theorem kernelHeatGradientPairing_continuousOn
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ ψ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) :
    ContinuousOn (Function.uncurry (kernelHeatGradientPairing g K s φ ψ))
      (Icc s t ×ˢ univ) := by
  exact gradient_inner_continuousOn_family g
    (hg.contMDiffOn.mono (fun p hp => ⟨⟨has.trans hp.1.1, hp.1.2.trans htb⟩, hp.2⟩))
    (kernelEvolution g K s φ) (kernelEvolution g K s ψ)
    ((hK.smoothInitial s ⟨has, hst.trans_le htb⟩ φ hφ).mono
      (fun p hp => ⟨⟨hp.1.1, hp.1.2.trans htb⟩, hp.2⟩))
    ((hK.smoothInitial s ⟨has, hst.trans_le htb⟩ ψ hψ).mono
      (fun p hp => ⟨⟨hp.1.1, hp.1.2.trans htb⟩, hp.2⟩))

/-- Absolute spatial mixed-gradient errors are integrable against the actual
same-kernel probability at every time, including the terminal Dirac measure. -/
theorem integrable_kernelHeatGradientPairing_abs_sub
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ ψ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (hr : r ∈ Icc s t) (x : M) (c : ℝ) :
    Integrable (fun y => |kernelHeatGradientPairing g K s φ ψ r y - c|)
      (conjugateKernelMeasure g K t x r) := by
  let := hK.isProbabilityMeasure_conjugate (has.trans hr.1) hr.2 htb x
  have hj := kernelHeatGradientPairing_continuousOn hK hg has hst htb φ ψ hφ hψ
  have hc := hj.comp_continuous (continuous_const.prodMk continuous_id) (fun y => ⟨hr, mem_univ y⟩)
  exact (hc.sub continuous_const).abs.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Absolute mixed-gradient errors have a continuous time expectation on the
entire physical interval. This gives genuine absolute space-time integrability. -/
theorem kernelHeatGradientPairing_abs_sub_continuousOn
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ ψ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (x : M) (c : ℝ) :
    ContinuousOn (fun r => ∫ y, |kernelHeatGradientPairing g K s φ ψ r y - c|
      ∂conjugateKernelMeasure g K t x r) (Icc s t) := by
  have hj := kernelHeatGradientPairing_continuousOn hK hg has hst htb φ ψ hφ hψ
  exact hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hst) htb x
    (fun r hr => ⟨has.trans hr.1, hr.2⟩) _ (hj.sub continuousOn_const).abs
end RicciFlow.Analysis.Heat.Evolving
