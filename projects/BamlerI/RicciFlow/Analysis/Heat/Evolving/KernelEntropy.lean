/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Analysis.Parabolic.AdjointScalarEntropy
import RicciFlow.Analysis.Parabolic.AdjointEntropy
/-!
# Canonical heat entropy identities

Both the signed C2 identity and logarithmic entropy dissipation use the actual
supplied kernel throughout. Continuous initial data suffice; integrability and
weak endpoint laws are derived, and the logarithmic result includes initial zeros.
No kernel existence theorem or curvature sign is asserted or required here.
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
/-- The same kernel preserves every closed interval containing the initial range. -/
theorem IsEvolvingHeatKernel.kernelEvolution_mem_Icc
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t c d : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : Continuous φ) (hrange : ∀ y, φ y ∈ Icc c d) (x : M) :
    kernelEvolution g K s φ t x ∈ Icc c d := by
  let := hK.isProbabilityMeasure_conjugate has hst htb x
  have hi : Integrable φ (conjugateKernelMeasure g K t x s) :=
    hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hK.kernelEvolution_eq_integral has hst htb]
  constructor
  · simpa using integral_mono (integrable_const c) hi (fun y => (hrange y).1)
  · simpa using integral_mono hi (integrable_const d) (fun y => (hrange y).2)

omit [I.Boundaryless] in
/-- A nonzero continuous nonnegative test becomes strictly positive at every
positive elapsed time. This derives positivity from volume support and the same K. -/
theorem IsEvolvingHeatKernel.kernelEvolution_pos
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : Continuous φ) (hφ₀ : ∀ y, 0 ≤ φ y) (hne : φ ≠ 0) (x : M) :
    0 < kernelEvolution g K s φ t x := by
  let : IsFiniteMeasure (sliceVolume g s) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
  let : (sliceVolume g s).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure (g s)
  obtain ⟨y,hy⟩ : ∃ y, φ y ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have hc : Continuous (fun y => K x t y s * φ y) :=
    ((hK.smooth.contMDiff_spatial has hst htb).continuous.comp
      (continuous_const.prodMk continuous_id)).mul hφ
  simp only [kernelEvolution,ite_eq_right hst.ne']
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun y => mul_nonneg
      (hK.positive s t has hst htb x y).le (hφ₀ y))
    (mul_ne_zero (hK.positive s t has hst htb x y).ne' hy)

/-- The signed C2 scalar entropy formula for actual heat evolution, including
absolute time integrability and merely continuous initial data. -/
theorem kernelEvolution_c2_entropy_of_range
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t c d : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : Continuous φ) (hrange : ∀ y, φ y ∈ Icc c d)
    (Ψ : ℝ → ℝ) {U : Set ℝ} (hU : IsOpen U) (hcd : Icc c d ⊆ U)
    (hΨ : ContDiffOn ℝ 2 Ψ U) (x : M) :
    IntervalIntegrable (fun r => kernelEvolution g K r
      (fun y => deriv (deriv Ψ) (kernelEvolution g K s φ r y) *
        (g r).inner y (gradientFun (g r) (kernelEvolution g K s φ r) y)
          (gradientFun (g r) (kernelEvolution g K s φ r) y)) t x) volume s t ∧
    kernelEvolution g K s (fun y => Ψ (φ y)) t x - Ψ (kernelEvolution g K s φ t x) =
      ∫ r in s..t, kernelEvolution g K r
        (fun y => deriv (deriv Ψ) (kernelEvolution g K s φ r y) *
          (g r).inner y (gradientFun (g r) (kernelEvolution g K s φ r) y)
            (gradientFun (g r) (kernelEvolution g K s φ r) y)) t x := by
  let u := kernelEvolution g K s φ
  let ν := conjugateKernelFiniteFamily g K hK htb x
  have hs : s ∈ Ico a b := ⟨has,hst.trans_le htb⟩
  have h := adjoint_density_c2_entropy hst g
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
    (fun r hr y => hK.kernelEvolution_mem_Icc has hr.1 (hr.2.trans htb) φ hφ hrange y)
    Ψ hU hcd hΨ
  have he (r : ℝ) (hr : r ∈ Icc s t) :
      (∫ y, deriv (deriv Ψ) (u r y) * (g r).inner y
        (gradientFun (g r) (u r) y) (gradientFun (g r) (u r) y)
        ∂(ν r : Measure M)) = kernelEvolution g K r
          (fun y => deriv (deriv Ψ) (u r y) * (g r).inner y
            (gradientFun (g r) (u r) y) (gradientFun (g r) (u r) y)) t x := by
    rw [coe_conjugateKernelFiniteFamily hK htb x ⟨has.trans hr.1,hr.2⟩]
    exact (hK.kernelEvolution_eq_integral (has.trans hr.1) hr.2 htb x _).symm
  refine ⟨h.1.congr_uIoo (fun r hr => he r (by
    rw [uIoo_of_le hst.le] at hr
    exact ⟨hr.1.le,hr.2.le⟩)), ?_⟩
  have hi := h.2
  rw [intervalIntegral.integral_congr_Ioo_of_le hst.le
    (fun r hr => he r ⟨hr.1.le,hr.2.le⟩)] at hi
  have hleft : (∫ y, Ψ (u s y) ∂(ν s : Measure M)) =
      kernelEvolution g K s (fun y => Ψ (φ y)) t x := by
    rw [coe_conjugateKernelFiniteFamily hK htb x ⟨has,hst.le⟩]
    simp only [u,kernelEvolution_self]
    exact (hK.kernelEvolution_eq_integral has hst.le htb x _).symm
  have hright : (∫ y, Ψ (u t y) ∂((diracProba x).toFiniteMeasure : Measure M)) =
      Ψ (kernelEvolution g K s φ t x) := by
    change (∫ y, Ψ (u t y) ∂Measure.dirac x) = _
    rw [integral_dirac]
  rw [hleft,hright] at hi
  exact hi

/-- Actual heat information observed from the same terminal pole; division by zero
uses Lean's zero convention and gives the stipulated zero-data integrand. -/
def kernelHeatInformation (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (φ : M → ℝ) (x : M) (r : ℝ) : ℝ :=
  kernelEvolution g K r (fun y => (g r).inner y
    (gradientFun (g r) (kernelEvolution g K s φ r) y)
    (gradientFun (g r) (kernelEvolution g K s φ r) y) /
      kernelEvolution g K s φ r y) t x

omit [I.Boundaryless] in
/-- The zero-data information integrand is identically zero, at every time. -/
theorem kernelHeatInformation_zero (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (s t : ℝ) (x : M) (r : ℝ) :
    kernelHeatInformation g K s t 0 x r = 0 := by
  simp [kernelHeatInformation,kernelEvolution]

/-- The logarithmic entropy formula allows arbitrary continuous nonnegative data,
including the zero function and zeros on the initial slice. -/
theorem kernelEvolution_log_entropy
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : Continuous φ) (hφ₀ : ∀ y, 0 ≤ φ y) (x : M) :
    IntervalIntegrable (kernelHeatInformation g K s t φ x) volume s t ∧
    kernelEvolution g K s (fun y => φ y * Real.log (φ y)) t x -
      kernelEvolution g K s φ t x * Real.log (kernelEvolution g K s φ t x) =
        ∫ r in s..t, kernelHeatInformation g K s t φ x r := by
  by_cases hzero : φ = 0
  · subst φ
    have hz : kernelHeatInformation g K s t 0 x = (fun _ => 0) :=
      funext (kernelHeatInformation_zero g K s t x)
    rw [hz]
    simp [kernelEvolution]
  let u := kernelEvolution g K s φ
  let ν := conjugateKernelFiniteFamily g K hK htb x
  have hs : s ∈ Ico a b := ⟨has,hst.trans_le htb⟩
  have h := adjoint_density_heat_entropy hst g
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
    (fun r hr y => hK.kernelEvolution_pos has hr.1 (hr.2.le.trans htb) φ hφ hφ₀ hzero y)
  have he (r : ℝ) (hr : r ∈ Icc s t) :
      (∫ y, (g r).inner y (gradientFun (g r) (u r) y)
        (gradientFun (g r) (u r) y) / u r y ∂(ν r : Measure M)) =
          kernelHeatInformation g K s t φ x r := by
    rw [coe_conjugateKernelFiniteFamily hK htb x ⟨has.trans hr.1,hr.2⟩]
    exact (hK.kernelEvolution_eq_integral (has.trans hr.1) hr.2 htb x _).symm
  refine ⟨h.1.congr_uIoo (fun r hr => he r (by
    rw [uIoo_of_le hst.le] at hr
    exact ⟨hr.1.le,hr.2.le⟩)), ?_⟩
  have hi := h.2
  rw [intervalIntegral.integral_congr_Ioo_of_le hst.le
    (fun r hr => he r ⟨hr.1.le,hr.2.le⟩)] at hi
  have hleft : (∫ y, u s y * Real.log (u s y) ∂(ν s : Measure M)) =
      kernelEvolution g K s (fun y => φ y * Real.log (φ y)) t x := by
    rw [coe_conjugateKernelFiniteFamily hK htb x ⟨has,hst.le⟩]
    simp only [u,kernelEvolution_self]
    exact (hK.kernelEvolution_eq_integral has hst.le htb x _).symm
  have hright : (∫ y, u t y * Real.log (u t y)
      ∂((diracProba x).toFiniteMeasure : Measure M)) =
      kernelEvolution g K s φ t x * Real.log (kernelEvolution g K s φ t x) := by
    change (∫ y, u t y * Real.log (u t y) ∂Measure.dirac x) = _
    rw [integral_dirac]
  rw [hleft,hright] at hi
  exact hi

omit [I.Boundaryless] in
/-- Nonnegative initial data have nonnegative actual information at every physical
time, including the two endpoints. No initial differentiability is asserted. -/
theorem kernelHeatInformation_nonneg
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsr : s ≤ r)
    (hrt : r ≤ t) (htb : t ≤ b) (φ : M → ℝ) (hφ₀ : ∀ y, 0 ≤ φ y) (x : M) :
    0 ≤ kernelHeatInformation g K s t φ x r := by
  rw [kernelHeatInformation,hK.kernelEvolution_eq_integral (has.trans hsr) hrt htb]
  apply integral_nonneg
  intro y
  apply div_nonneg (metric_inner_self_nonneg (g r) y _)
  rw [hK.kernelEvolution_eq_integral has hsr (hrt.trans htb)]
  exact integral_nonneg hφ₀

/-- The signed C2 scalar entropy formula for actual heat evolution, including
absolute time integrability and merely continuous initial data. -/
theorem kernelEvolution_c2_entropy
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : Continuous φ)
    (Ψ : ℝ → ℝ) {U : Set ℝ} (hU : IsOpen U)
    (hrange : Icc (sInf (range φ)) (sSup (range φ)) ⊆ U)
    (hΨ : ContDiffOn ℝ 2 Ψ U) (x : M) :
    IntervalIntegrable (fun r => kernelEvolution g K r
      (fun y => deriv (deriv Ψ) (kernelEvolution g K s φ r y) *
        (g r).inner y (gradientFun (g r) (kernelEvolution g K s φ r) y)
          (gradientFun (g r) (kernelEvolution g K s φ r) y)) t x) volume s t ∧
    kernelEvolution g K s (fun y => Ψ (φ y)) t x - Ψ (kernelEvolution g K s φ t x) =
      ∫ r in s..t, kernelEvolution g K r
        (fun y => deriv (deriv Ψ) (kernelEvolution g K s φ r y) *
          (g r).inner y (gradientFun (g r) (kernelEvolution g K s φ r) y)
            (gradientFun (g r) (kernelEvolution g K s φ r) y)) t x := by
  exact kernelEvolution_c2_entropy_of_range hK hg has hst htb φ hφ
    (fun y => ⟨csInf_le (isCompact_range hφ).bddBelow (mem_range_self y),
      le_csSup (isCompact_range hφ).bddAbove (mem_range_self y)⟩) Ψ hU hrange hΨ x

omit [I.Boundaryless] in
/-- At terminal time information is evaluated at the actual terminal heat value. -/
theorem kernelHeatInformation_terminal
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (φ : M → ℝ) (x : M) :
    kernelHeatInformation g K s t φ x t = (g t).inner x
      (gradientFun (g t) (kernelEvolution g K s φ t) x)
      (gradientFun (g t) (kernelEvolution g K s φ t) x) / kernelEvolution g K s φ t x := by
  rw [kernelHeatInformation,kernelEvolution_self]

/-- The actual information expectation is continuous on positive elapsed times,
including the terminal pole; no initial information limit is assumed. -/
theorem kernelHeatInformation_continuousOn_positive
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : Continuous φ) (hφ₀ : ∀ y, 0 ≤ φ y) (x : M) :
    ContinuousOn (kernelHeatInformation g K s t φ x) (Ioc s t) := by
  by_cases hzero : φ = 0
  · subst φ
    have hz : kernelHeatInformation g K s t 0 x = 0 :=
      funext (kernelHeatInformation_zero g K s t x)
    rw [hz]
    exact continuousOn_const
  have hs : s ∈ Ico a b := ⟨has,hst.trans_le htb⟩
  have hG := (hK.kernelEvolution_gradient_energy_continuousOn hg hs φ hφ).mono
    (fun p (hp : p ∈ Ioc s t ×ˢ univ) => ⟨⟨hp.1.1,hp.1.2.trans htb⟩,hp.2⟩)
  have hu := ((hK.solvesContinuousData s hs φ hφ).continuous).mono
    (fun p (hp : p ∈ Ioc s t ×ˢ univ) => ⟨⟨hp.1.1.le,hp.1.2.trans htb⟩,hp.2⟩)
  have h := hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hst) htb x (J := Ioc s t)
    (fun r hr => ⟨has.trans hr.1.le,hr.2⟩)
    (fun r y => (g r).inner y (gradientFun (g r) (kernelEvolution g K s φ r) y)
      (gradientFun (g r) (kernelEvolution g K s φ r) y) / kernelEvolution g K s φ r y)
    (hG.div hu (fun p hp =>
      (hK.kernelEvolution_pos has hp.1.1 (hp.1.2.trans htb) φ hφ hφ₀ hzero p.2).ne'))
  apply h.congr
  intro r hr
  exact hK.kernelEvolution_eq_integral (has.trans hr.1.le) hr.2 htb x _

/-- The entropy under the actual earlier probability measure equals its finite,
nonnegative information integral; the same K is retained throughout. -/
theorem entropy_conjugateKernel_eq_information
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : Continuous φ) (hφ₀ : ∀ y, 0 ≤ φ y) (x : M) :
    0 ≤ (∫ y, φ y * Real.log (φ y) ∂conjugateKernelMeasure g K t x s) -
      (∫ y, φ y ∂conjugateKernelMeasure g K t x s) *
        Real.log (∫ y, φ y ∂conjugateKernelMeasure g K t x s) ∧
    (∫ y, φ y * Real.log (φ y) ∂conjugateKernelMeasure g K t x s) -
      (∫ y, φ y ∂conjugateKernelMeasure g K t x s) *
        Real.log (∫ y, φ y ∂conjugateKernelMeasure g K t x s) =
          ∫ r in s..t, kernelHeatInformation g K s t φ x r := by
  have h := (kernelEvolution_log_entropy hK hg has hst htb φ hφ hφ₀ x).2
  rw [hK.kernelEvolution_eq_integral has hst.le htb,
    hK.kernelEvolution_eq_integral has hst.le htb] at h
  refine ⟨?_,h⟩
  rw [h]
  exact intervalIntegral.integral_nonneg hst.le (fun r hr =>
    kernelHeatInformation_nonneg hK has hr.1 hr.2 htb φ hφ₀ x)
end RicciFlow.Analysis.Heat.Evolving
