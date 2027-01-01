/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Analysis.Parabolic.AdjointVariance
/-!
# Semigroup

Exact variance dissipation for a supplied evolving kernel, with automatic
time integrability for continuous data. No initial gradient or curvature
sign is assumed. Actual energy is continuous through terminal time and, for
smooth initial data, through initial time. All measures use the same K.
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

/-- The actual heat energy observed from a fixed terminal pole. It is meaningful
on s<=r<=t, with actual identity evolution at r=t. Initial data may be continuous;
no assertion about its totalized initial gradient is needed for the time integral. -/
def kernelHeatEnergy (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (φ : M → ℝ) (x : M) (r : ℝ) : ℝ :=
  kernelEvolution g K r (fun y => (g r).inner y
    (gradientFun (g r) (kernelEvolution g K s φ r) y)
    (gradientFun (g r) (kernelEvolution g K s φ r) y)) t x

/-- The variance of continuous initial data is exactly twice the accumulated
actual heat energy. Integrability is proved; no initial gradient bound is assumed. -/
theorem kernelEvolution_variance_energy
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : Continuous φ) (x : M) :
    IntervalIntegrable (kernelHeatEnergy g K s t φ x) volume s t ∧
    kernelEvolution g K s (fun y => (φ y)^2) t x -
      (kernelEvolution g K s φ t x)^2 =
        2 * ∫ r in s..t, kernelHeatEnergy g K s t φ x r := by
  let u := kernelEvolution g K s φ
  let ν := conjugateKernelFiniteFamily g K hK htb x
  have hs : s ∈ Ico a b := ⟨has,hst.trans_le htb⟩
  have h := adjoint_density_heat_energy hst g
    (fun α i j => (chartGramMatrix_joint_contMDiffOn g (Icc a b) hg.contMDiffOn α i j).mono
      (fun p hp => ⟨⟨has.trans hp.1.1.le, hp.1.2.le.trans htb⟩, hp.2⟩))
    (fun r y => K x t y r) u
    ((hK.smooth.contMDiff_earlier htb x).mono
      (fun p hp => ⟨⟨has.trans hp.1.1.le, hp.1.2⟩, hp.2⟩))
    ((hK.smoothPositiveTimeData s hs φ hφ).mono
      (fun p hp => ⟨⟨hp.1.1, hp.1.2.le.trans htb⟩, hp.2⟩))
    ((hK.solvesContinuousData s hs φ hφ).continuous.mono
      (fun p hp => ⟨⟨hp.1.1, hp.1.2.trans htb⟩, hp.2⟩))
    (fun r hr y => (hK.positive r t (has.trans hr.1.le) hr.2 htb x y).le)
    (fun r hr y => hK.adjoint_hasDerivAt ⟨has.trans_lt hr.1, hr.2⟩ htb x y)
    ν (diracProba x).toFiniteMeasure
    (fun r hr => by rw [coe_conjugateKernelFiniteFamily hK htb x
      ⟨has.trans hr.1.le,hr.2.le⟩,conjugateKernelMeasure_of_lt g K hr.2];rfl)
    (hK.tendsto_conjugateKernelFiniteFamily_left hg has hst htb x)
    (hK.tendsto_conjugateKernelFiniteFamily_right hg (has.trans_lt hst) htb x)
    (fun r hr y => (hK.solvesContinuousData s hs φ hφ).equation r
      ⟨hr.1, hr.2.trans_le htb⟩ y)
  have he (r : ℝ) (hr : r ∈ Icc s t) :
      (∫ y, (g r).inner y (gradientFun (g r) (u r) y)
        (gradientFun (g r) (u r) y) ∂(ν r : Measure M)) =
          kernelHeatEnergy g K s t φ x r := by
    rw [coe_conjugateKernelFiniteFamily hK htb x ⟨has.trans hr.1,hr.2⟩]
    exact (hK.kernelEvolution_eq_integral (has.trans hr.1) hr.2 htb x _).symm
  refine ⟨h.1.congr_uIoo (fun r hr => he r (by
    rw [uIoo_of_le hst.le] at hr
    exact ⟨hr.1.le,hr.2.le⟩)), ?_⟩
  have hi := h.2
  rw [intervalIntegral.integral_congr_Ioo_of_le hst.le
    (fun r hr => he r ⟨hr.1.le,hr.2.le⟩)] at hi
  have hleft : (∫ y, (u s y)^2 ∂(ν s : Measure M)) =
      kernelEvolution g K s (fun y => (φ y)^2) t x := by
    rw [coe_conjugateKernelFiniteFamily hK htb x ⟨has,hst.le⟩]
    simp only [u,kernelEvolution_self]
    exact (hK.kernelEvolution_eq_integral has hst.le htb x _).symm
  have hright : (∫ y, (u t y)^2 ∂((diracProba x).toFiniteMeasure : Measure M)) =
      (kernelEvolution g K s φ t x)^2 := by
    change (∫ y, (u t y)^2 ∂Measure.dirac x) = _
    rw [integral_dirac]
  rw [hleft,hright] at hi
  exact hi

omit [I.Boundaryless] in
/-- Actual observed gradient energy is nonnegative throughout the physical interval. -/
theorem kernelHeatEnergy_nonneg
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsr : s ≤ r)
    (hrt : r ≤ t) (htb : t ≤ b) (φ : M → ℝ) (x : M) :
    0 ≤ kernelHeatEnergy g K s t φ x r := by
  rw [kernelHeatEnergy,hK.kernelEvolution_eq_integral (has.trans hsr) hrt htb]
  exact integral_nonneg (fun y => metric_inner_self_nonneg (g r) y _)

omit [I.Boundaryless] in
/-- The initial energy is exactly the evolved initial gradient square. -/
theorem kernelHeatEnergy_initial
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (φ : M → ℝ) (x : M) :
    kernelHeatEnergy g K s t φ x s = kernelEvolution g K s
      (fun y => (g s).inner y (gradientFun (g s) φ y) (gradientFun (g s) φ y)) t x := by
  have hi : kernelEvolution g K s φ s = φ := funext (kernelEvolution_self g K s φ)
  simp only [kernelHeatEnergy,hi]

omit [I.Boundaryless] in
/-- The terminal energy uses the identity operator, not a density at time zero. -/
theorem kernelHeatEnergy_terminal
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (φ : M → ℝ) (x : M) :
    kernelHeatEnergy g K s t φ x t = (g t).inner x
      (gradientFun (g t) (kernelEvolution g K s φ t) x)
      (gradientFun (g t) (kernelEvolution g K s φ t) x) := by
  rw [kernelHeatEnergy,kernelEvolution_self]

/-- With continuous data, actual observed energy is continuous after the initial
slice through the genuine terminal endpoint. -/
theorem kernelHeatEnergy_continuousOn_positive
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : Continuous φ) (x : M) :
    ContinuousOn (kernelHeatEnergy g K s t φ x) (Ioc s t) := by
  have h := hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hst) htb x (J := Ioc s t)
    (fun r hr => ⟨has.trans hr.1.le,hr.2⟩)
    (fun r y => (g r).inner y (gradientFun (g r) (kernelEvolution g K s φ r) y)
      (gradientFun (g r) (kernelEvolution g K s φ r) y))
    ((hK.kernelEvolution_gradient_energy_continuousOn hg ⟨has,hst.trans_le htb⟩ φ hφ).mono
      (fun p hp => ⟨⟨hp.1.1,hp.1.2.trans htb⟩,hp.2⟩))
  apply h.congr
  intro r hr
  exact hK.kernelEvolution_eq_integral (has.trans hr.1.le) hr.2 htb x _

/-- Smooth initial data supply the actual initial gradient and continuity of
observed energy on the entire original closed time interval. -/
theorem kernelHeatEnergy_continuousOn
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (x : M) :
    ContinuousOn (kernelHeatEnergy g K s t φ x) (Icc s t) := by
  have hG := gradient_norm_sq_continuousOn_family g (J := Icc s t)
    (hg.contMDiffOn.mono (fun p hp => ⟨⟨has.trans hp.1.1,hp.1.2.trans htb⟩,hp.2⟩))
    (kernelEvolution g K s φ)
    ((hK.smoothInitial s ⟨has,hst.trans_le htb⟩ φ hφ).mono
      (fun p hp => ⟨⟨hp.1.1,hp.1.2.trans htb⟩,hp.2⟩))
  have h := hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hst) htb x (J := Icc s t)
    (fun r hr => ⟨has.trans hr.1,hr.2⟩)
    (fun r y => (g r).inner y (gradientFun (g r) (kernelEvolution g K s φ r) y)
      (gradientFun (g r) (kernelEvolution g K s φ r) y)) hG
  apply h.congr
  intro r hr
  exact hK.kernelEvolution_eq_integral (has.trans hr.1) hr.2 htb x _

/-- Probability variance under the same K equals twice its accumulated heat energy. -/
theorem variance_conjugateKernel_eq_energy
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : Continuous φ) (x : M) :
    ProbabilityTheory.variance φ (conjugateKernelMeasure g K t x s) =
      2 * ∫ r in s..t, kernelHeatEnergy g K s t φ x r := by
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  have hp : MemLp φ 2 (conjugateKernelMeasure g K t x s) :=
    hφ.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [ProbabilityTheory.variance_eq_sub hp]
  have h := (kernelEvolution_variance_energy hK hg has hst htb φ hφ x).2
  rw [hK.kernelEvolution_eq_integral has hst.le htb,
    hK.kernelEvolution_eq_integral has hst.le htb] at h
  exact h
end RicciFlow.Analysis.Heat.Evolving
