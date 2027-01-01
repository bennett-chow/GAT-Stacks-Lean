/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.Poincare

/-! # Bounded heat tests: gradient and terminal-kernel variance -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual kernel evolution preserves any constant absolute bound, including the initial slice. -/
theorem kernelEvolution_abs_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t C : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    {φ : M → ℝ} (hφ : Continuous φ) (hbound : ∀ x, |φ x| ≤ C) (x : M) :
    |kernelEvolution g K s φ t x| ≤ C := by
  let : IsProbabilityMeasure (conjugateKernelMeasure g K t x s) :=
    hK.isProbabilityMeasure_conjugate has hst htb x
  rw [hK.kernelEvolution_eq_integral has hst htb x]
  apply (abs_integral_le_integral_abs).trans
  have hh := integral_mono (μ := conjugateKernelMeasure g K t x s)
    (hφ.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const C) hbound
  simpa using hh

/-- The unit-bound specialization of actual heat evolution. -/
theorem kernelEvolution_abs_le_one
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    {φ : M → ℝ} (hφ : Continuous φ) (hbound : ∀ x, |φ x| ≤ 1) (x : M) :
    |kernelEvolution g K s φ t x| ≤ 1 :=
  kernelEvolution_abs_le hK has hst htb hφ hbound x

variable [I.Boundaryless]

/-- Reverse Poincare bounds the squared gradient of a bounded heat test. -/
theorem kernelEvolution_normGradSq_le_of_abs_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t C : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {φ : M → ℝ} (hφ : Continuous φ) (hbound : ∀ x, |φ x| ≤ C)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q) (x : M) :
    normGradSqFun (g t) (kernelEvolution g K s φ t) x ≤ C ^ 2 / (2 * (t - s)) := by
  let : IsProbabilityMeasure (conjugateKernelMeasure g K t x s) :=
    hK.isProbabilityMeasure_conjugate has hst.le htb x
  have hv : ProbabilityTheory.variance φ (conjugateKernelMeasure g K t x s) ≤ C ^ 2 := by
    have hh := ProbabilityTheory.variance_le_sq_of_bounded
      (μ := conjugateKernelMeasure g K t x s)
      (Filter.Eventually.of_forall (fun x => abs_le.mp (hbound x))) hφ.measurable.aemeasurable
    convert hh using 1
    ring
  have hp := (kernelEvolution_reverse_poincare hK hg has hst htb φ hφ hSR x).trans hv
  change 2 * (t - s) * normGradSqFun (g t) (kernelEvolution g K s φ t) x ≤ C ^ 2 at hp
  apply (le_div_iff₀ (mul_pos two_pos (sub_pos.mpr hst))).mpr
  nlinarith only [hp]

/-- The unit-bound specialization of the gradient estimate. -/
theorem kernelEvolution_normGradSq_le_of_abs_le_one
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {φ : M → ℝ} (hφ : Continuous φ) (hbound : ∀ x, |φ x| ≤ 1)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q) (x : M) :
    normGradSqFun (g t) (kernelEvolution g K s φ t) x ≤ 1 / (2 * (t - s)) := by
  simpa only [one_pow] using kernelEvolution_normGradSq_le_of_abs_le
    hK hg has hst htb hφ hbound hSR x

/-- A bounded heat test has terminal-kernel variance at most the ratio
of remaining heat time to elapsed heat time. Initial data need only be continuous. -/
theorem kernelEvolution_variance_le_time_ratio
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htT : t < T) (hTb : T ≤ b)
    {φ : M → ℝ} (hφ : Continuous φ) (hbound : ∀ x, |φ x| ≤ 1)
    (hSR : ∀ q ∈ Ioo s T, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q) (p : M) :
    ProbabilityTheory.variance (kernelEvolution g K s φ t)
      (conjugateKernelMeasure g K T p t) ≤ (T - t) / (t - s) := by
  let h := kernelEvolution g K s φ t
  let ν := conjugateKernelMeasure g K T p t
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate
    (has.trans hst.le) htT.le hTb p
  have hh : ContMDiff I 𝓘(ℝ) ∞ h := by
    rw [← contMDiffOn_univ]
    exact (hK.smoothPositiveTimeData s ⟨has, (hst.trans htT).trans_le hTb⟩ φ hφ).comp
      (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ => ⟨⟨hst, htT.le.trans hTb⟩, mem_univ x⟩)
  have hgrad (x : M) : normGradSqFun (g t) h x ≤ 1 / (2 * (t - s)) :=
    kernelEvolution_normGradSq_le_of_abs_le_one hK hg has hst (htT.le.trans hTb) hφ hbound
      (fun q hq => hSR q ⟨hq.1, hq.2.trans htT⟩) x
  have hgi : Integrable (normGradSqFun (g t) h) ν :=
    (normGradSqFun_contMDiff (g t) hh).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hgint : (∫ x, normGradSqFun (g t) h x ∂ν) ≤ 1 / (2 * (t - s)) := by
    have hi := integral_mono hgi (integrable_const _) hgrad
    simpa using hi
  have hp := (kernelEvolution_two_poincare hK hg (has.trans hst.le) htT hTb h hh
    (fun q hq => hSR q ⟨hst.trans hq.1, hq.2⟩) p).2
  change ProbabilityTheory.variance h ν ≤ 2 * (T - t) *
    (∫ x, normGradSqFun (g t) h x ∂ν) at hp
  refine hp.trans ((mul_le_mul_of_nonneg_left hgint
    (mul_nonneg (by norm_num) (sub_pos.mpr htT).le)).trans_eq ?_)
  field_simp

end RicciFlow.Analysis.Heat.Evolving
