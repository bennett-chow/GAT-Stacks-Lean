/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.JointRegularity
import RicciFlow.CheegerJiangNaber.Heat.KernelIntegration
import RicciFlow.CheegerJiangNaber.Entropy.BoundaryCorrection

/-! Positive-time regularity of the localized gradient correction. Integrability
at the singular endpoint zero is an explicit additional obligation. -/

noncomputable section
open Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Analysis.Parabolic.Harnack Integral.Measure
open RicciFlow.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I M}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The localized gradient energy is differentiable at every positive time.
The proof works with the actual kernel density and a common compact support. -/
theorem PositiveHeatKernel.localizedGradientEnergy_differentiableAt
    (K : PositiveHeatKernel g) (n : ℕ) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hc : HasCompactSupport φ)
    {t : ℝ} (ht : 0 < t) (x : M) :
    DifferentiableAt ℝ (fun s => localizedGradientEnergy g n K.density φ s x) t := by
  let D := RealTimeInterval.openInfinite 0 1 (by norm_num)
  let F := fun s y => normGradSqFun g (fun z => Real.log (K.density s x z)) y *
    φ y * K.density s x y
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hG := normGradSqFun_contMDiffOn (D := D) g
    (fun s y => Real.log (K.density s x y)) (K.log_joint_smooth x)
  have hj : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => F p.1 p.2) (Ioi 0 ×ˢ univ) :=
    (hG.mul (hφ.comp contMDiff_snd).contMDiffOn).mul (K.joint_smooth x)
  have hsupp (s : ℝ) (_hs : s ∈ Ioi 0) : Function.support (F s) ⊆ tsupport φ := by
    intro y hy
    apply subset_tsupport φ
    intro hz
    apply hy
    dsimp only [F]
    rw [hz, mul_zero, zero_mul]
  have hd := hasDerivAt_integral_of_joint_smooth_compact_support μ isOpen_Ioi hc hj hsupp ht
  apply (hd.congr_of_eventuallyEq ?_).differentiableAt
  filter_upwards [Ioi_mem_nhds ht] with s hs
  unfold localizedGradientEnergy
  rw [K.integral_kernelMeasure hs x]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => by
    dsimp only [F]
    rw [K.grad_heatLogDensity n hs x y]
    simp only [map_neg, neg_apply, neg_neg, normGradSqFun_def])

/-- The weighted gradient correction is continuous on the positive-time domain. -/
theorem PositiveHeatKernel.gradientCorrection_continuousOn
    (K : PositiveHeatKernel g) (n : ℕ) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hc : HasCompactSupport φ) (δ : ℝ) (x : M) :
    ContinuousOn (fun s => 4 * s * ((n : ℝ) - 1) * δ ^ 2 *
      localizedGradientEnergy g n K.density φ s x) (Ioi 0) := by
  intro t ht
  exact (by fun_prop : ContinuousAt (fun s : ℝ => 4 * s * ((n : ℝ) - 1) * δ ^ 2) t).mul
    (K.localizedGradientEnergy_differentiableAt n hφ hc ht x).continuousAt |>.continuousWithinAt

/-- The correction has the expected endpoint derivative, provided its integral
from zero is finite. That hypothesis is not inferred from positive-time smoothness. -/
theorem PositiveHeatKernel.hasDerivAt_gradientCorrection
    (K : PositiveHeatKernel g) (n : ℕ) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hc : HasCompactSupport φ) (δ : ℝ)
    {t : ℝ} (ht : 0 < t) (x : M)
    (hInt : IntervalIntegrable (fun s => 4 * s * ((n : ℝ) - 1) * δ ^ 2 *
      localizedGradientEnergy g n K.density φ s x) volume 0 t) :
    HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, 4 * s * ((n : ℝ) - 1) * δ ^ 2 *
      localizedGradientEnergy g n K.density φ s x)
      (4 * t * ((n : ℝ) - 1) * δ ^ 2 * localizedGradientEnergy g n K.density φ t x) t := by
  have hj := K.gradientCorrection_continuousOn n hφ hc δ x
  exact intervalIntegral.integral_hasDerivAt_right hInt
    (hj.stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (hj.continuousAt (isOpen_Ioi.mem_nhds ht))

end CheegerJiangNaber
