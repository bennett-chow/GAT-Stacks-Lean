/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.EnergyInterpolation
/-!
# Separate actual Bochner components

The Hessian and metric-defect terms use the same evolving heat solution and
kernel. Closed-time continuity supplies integrability for every continuous
weight. The signed splitting assumes no curvature sign. Nonnegativity requires
super-Ricci only in the interior, retaining within derivatives at endpoints.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry.Metric.Family
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The metric derivative plus twice Ricci evaluated on the actual gradient.
Tangent vectors are frozen during differentiation; endpoints use the given slab. -/
def heatMetricDefect (g : ℝ → SmoothRiemannianMetric I M) (s t : ℝ)
    (u : ℝ → M → ℝ) (r : ℝ) (y : M) : ℝ :=
  derivWithin (fun q => (g q).inner y (gradientFun (g r) (u r) y)
    (gradientFun (g r) (u r) y)) (Icc s t) r +
    2 * ricciTensor (g r) y (gradientFun (g r) (u r) y) (gradientFun (g r) (u r) y)

/-- Hessian energy of the actual evolving test, observed through the same kernel. -/
def kernelHeatHessianEnergy (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (φ : M → ℝ) (x : M) (r : ℝ) : ℝ :=
  kernelEvolution g K r
    (fun y => normSq0S (g r) y 2 (hessTensorAt (g r) (kernelEvolution g K s φ r) y)) t x

/-- Actual metric defect of the evolving test, observed through the same kernel. -/
def kernelHeatMetricDefect (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (φ : M → ℝ) (x : M) (r : ℝ) : ℝ :=
  kernelEvolution g K r (heatMetricDefect g s t (kernelEvolution g K s φ) r) t x

/-- Joint smoothness of both actual Bochner components on the physical closed slab. -/
theorem kernelHeatBochner_components_contMDiffOn
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => normSq0S (g p.1) p.2 2
        (hessTensorAt (g p.1) (kernelEvolution g K s φ p.1) p.2)) (Icc s t ×ˢ univ) ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (heatMetricDefect g s t (kernelEvolution g K s φ))) (Icc s t ×ˢ univ) := by
  have hg' := hg.contMDiffOn.mono
    (fun p (hp : p ∈ Icc s t ×ˢ (univ : Set M)) => ⟨⟨has.trans hp.1.1,hp.1.2.trans htb⟩,hp.2⟩)
  have hu := (hK.smoothInitial s ⟨has,hst.trans_le htb⟩ φ hφ).mono
    (fun p (hp : p ∈ Icc s t ×ˢ (univ : Set M)) => ⟨⟨hp.1.1,hp.1.2.trans htb⟩,hp.2⟩)
  refine ⟨contMDiffOn_hessian_norm_sq g (uniqueDiffOn_Icc hst) hg' hu, ?_⟩
  exact (contMDiffOn_metric_derivWithin_gradient_pairing g (uniqueDiffOn_Icc hst) hg' hu).add
    (contMDiffOn_const.mul (contMDiffOn_ricci_gradient_pairing g (uniqueDiffOn_Icc hst) hg' hu))

/-- The actual observed component is continuous through both endpoints. -/
theorem kernelHeatHessianEnergy_continuousOn
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (x : M) :
    ContinuousOn (kernelHeatHessianEnergy g K s t φ x) (Icc s t) := by
  have hD := (kernelHeatBochner_components_contMDiffOn hK hg has hst htb φ hφ).1
  have h := hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hst) htb x (J := Icc s t)
    (fun r hr => ⟨has.trans hr.1,hr.2⟩)
    (fun r y => normSq0S (g r) y 2 (hessTensorAt (g r) (kernelEvolution g K s φ r) y))
    hD.continuousOn
  apply h.congr
  intro r hr
  exact hK.kernelEvolution_eq_integral (has.trans hr.1) hr.2 htb x _

/-- The actual observed component is continuous through both endpoints. -/
theorem kernelHeatMetricDefect_continuousOn
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (x : M) :
    ContinuousOn (kernelHeatMetricDefect g K s t φ x) (Icc s t) := by
  have hD := (kernelHeatBochner_components_contMDiffOn hK hg has hst htb φ hφ).2
  have h := hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hst) htb x (J := Icc s t)
    (fun r hr => ⟨has.trans hr.1,hr.2⟩)
    (heatMetricDefect g s t (kernelEvolution g K s φ)) hD.continuousOn
  apply h.congr
  intro r hr
  exact hK.kernelEvolution_eq_integral (has.trans hr.1) hr.2 htb x _

/-- The observed Bochner density splits into twice Hessian energy and metric defect. -/
theorem kernelHeatDissipation_eq_components
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (x : M) (r : ℝ) (hr : r ∈ Icc s t) :
    kernelHeatDissipation g K s t φ x r =
      2*kernelHeatHessianEnergy g K s t φ x r + kernelHeatMetricDefect g K s t φ x r := by
  let := hK.isProbabilityMeasure_conjugate (has.trans hr.1) hr.2 htb x
  have hc := kernelHeatBochner_components_contMDiffOn hK hg has hst htb φ hφ
  have hH : Continuous (fun y => normSq0S (g r) y 2
      (hessTensorAt (g r) (kernelEvolution g K s φ r) y)) :=
    continuousOn_univ.mp (hc.1.continuousOn.comp (f := fun y : M => (r,y)) (s := univ)
      (continuous_const.prodMk continuous_id).continuousOn (fun y _ => ⟨hr,mem_univ y⟩))
  have hB : Continuous (heatMetricDefect g s t (kernelEvolution g K s φ) r) :=
    continuousOn_univ.mp (hc.2.continuousOn.comp (f := fun y : M => (r,y)) (s := univ)
      (continuous_const.prodMk continuous_id).continuousOn (fun y _ => ⟨hr,mem_univ y⟩))
  unfold kernelHeatDissipation kernelHeatHessianEnergy kernelHeatMetricDefect
  simp_rw [hK.kernelEvolution_eq_integral (has.trans hr.1) hr.2 htb]
  have he : heatBochnerDissipation g s t (kernelEvolution g K s φ) r =
      fun y => 2*normSq0S (g r) y 2 (hessTensorAt (g r) (kernelEvolution g K s φ r) y) +
        heatMetricDefect g s t (kernelEvolution g K s φ) r y := by
    funext y
    unfold heatBochnerDissipation heatMetricDefect
    ring
  rw [he,integral_add
    ((hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul 2)
    (hB.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),integral_const_mul]

omit [I.Boundaryless] in
/-- Observed Hessian energy is nonnegative, including at both endpoints. -/
theorem kernelHeatHessianEnergy_nonneg
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (htb : t ≤ b) (hr : r ∈ Icc s t)
    (φ : M → ℝ) (x : M) : 0 ≤ kernelHeatHessianEnergy g K s t φ x r := by
  unfold kernelHeatHessianEnergy
  rw [hK.kernelEvolution_eq_integral (has.trans hr.1) hr.2 htb]
  exact integral_nonneg (fun y => normSq0S_nonneg (g r) y 2 _)

/-- The observed actual metric defect is nonnegative under the within-slab SR inequality. -/
theorem kernelHeatMetricDefect_nonneg
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (htb : t ≤ b) (hr : r ∈ Icc s t)
    (φ : M → ℝ) (x : M)
    (hSR : ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ derivWithin (fun q => (g q).inner y V V) (Icc s t) r) :
    0 ≤ kernelHeatMetricDefect g K s t φ x r := by
  unfold kernelHeatMetricDefect
  rw [hK.kernelEvolution_eq_integral (has.trans hr.1) hr.2 htb]
  apply integral_nonneg
  intro y
  change 0 ≤ heatMetricDefect g s t (kernelEvolution g K s φ) r y
  unfold heatMetricDefect
  linarith [hSR y (gradientFun (g r) (kernelEvolution g K s φ r) y)]

/-- Every continuous time weight gives integrable actual Bochner components. -/
theorem kernelHeatBochner_weighted_integrable
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (x : M)
    (w : ℝ → ℝ) (hw : ContinuousOn w (Icc s t)) :
    IntervalIntegrable (fun r => w r * kernelHeatHessianEnergy g K s t φ x r) volume s t ∧
    IntervalIntegrable (fun r => w r * kernelHeatMetricDefect g K s t φ x r) volume s t := by
  have hH := hw.mul (kernelHeatHessianEnergy_continuousOn hK hg has hst htb φ hφ x)
  have hB := hw.mul (kernelHeatMetricDefect_continuousOn hK hg has hst htb φ hφ x)
  exact ⟨hH.intervalIntegrable_of_Icc hst.le,hB.intervalIntegrable_of_Icc hst.le⟩

/-- Exact signed splitting of any continuously weighted observed dissipation. -/
theorem kernelHeatDissipation_weighted_components
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (x : M)
    (w : ℝ → ℝ) (hw : ContinuousOn w (Icc s t)) :
    (∫ r in s..t, w r * kernelHeatDissipation g K s t φ x r) =
      2*(∫ r in s..t, w r * kernelHeatHessianEnergy g K s t φ x r) +
        ∫ r in s..t, w r * kernelHeatMetricDefect g K s t φ x r := by
  have hi := kernelHeatBochner_weighted_integrable hK hg has hst htb φ hφ x w hw
  calc
    _ = ∫ r in s..t, 2*(w r * kernelHeatHessianEnergy g K s t φ x r) +
        w r * kernelHeatMetricDefect g K s t φ x r := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hst.le] at hr
      dsimp only
      rw [kernelHeatDissipation_eq_components hK hg has hst htb φ hφ x r hr]
      ring
    _ = _ := by rw [intervalIntegral.integral_add (hi.1.const_mul 2) hi.2,
      intervalIntegral.integral_const_mul]

/-- Nonnegative interior weights and super-Ricci give separately nonnegative
weighted components. No endpoint sign assumptions are added. -/
theorem kernelHeatBochner_weighted_nonneg
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (x : M)
    (w : ℝ → ℝ) (hw : ContinuousOn w (Icc s t))
    (hw0 : ∀ r ∈ Ioo s t, 0 ≤ w r)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r) :
    0 ≤ (∫ r in s..t, w r * kernelHeatHessianEnergy g K s t φ x r) ∧
    0 ≤ (∫ r in s..t, w r * kernelHeatMetricDefect g K s t φ x r) := by
  have hi := kernelHeatBochner_weighted_integrable hK hg has hst htb φ hφ x w hw
  constructor
  · have h := intervalIntegral.integral_mono_on_of_le_Ioo hst.le
      (intervalIntegrable_const (c := (0 : ℝ))) hi.1 (fun r hr =>
        mul_nonneg (hw0 r hr) (kernelHeatHessianEnergy_nonneg hK has htb ⟨hr.1.le,hr.2.le⟩ φ x))
    simpa using h
  · have hb (r : ℝ) (hr : r ∈ Ioo s t) : 0 ≤ kernelHeatMetricDefect g K s t φ x r := by
      apply kernelHeatMetricDefect_nonneg hK has htb ⟨hr.1.le,hr.2.le⟩ φ x
      intro y V
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
      exact hSR r hr y V
    have h := intervalIntegral.integral_mono_on_of_le_Ioo hst.le
      (intervalIntegrable_const (c := (0 : ℝ))) hi.2 (fun r hr => mul_nonneg (hw0 r hr) (hb r hr))
    simpa using h
end RicciFlow.Analysis.Heat.Evolving
