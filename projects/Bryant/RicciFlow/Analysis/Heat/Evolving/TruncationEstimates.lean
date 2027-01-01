/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.MomentComparison
import RicciFlow.Analysis.Parabolic.TruncationResidual
import RicciFlow.Analysis.Parabolic.WithinHeatResidual
import RicciFlow.Geometry.Operator.Gradient.TruncationError
import RicciFlow.Geometry.Operator.Gradient.FamilyContinuity

/-! # Actual spacetime estimates for smooth scalar truncation

The continuous majorant |G-1|+4u²/Z² controls both the gradient error
and the additional heat residual. Every moving-kernel integral is derived
from closed-band regularity, without separate tail-indicator hypotheses.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem majorant_integral_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s d T Z δ B : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hdef : (∫ t in s..d, ∫ x, |normGradSqFun (g t) (u t) x - 1|
      ∂conjugateKernelMeasure g K T p t) ≤ δ)
    (hmoment : (∫ t in s..d, ∫ x, u t x ^ 2
      ∂conjugateKernelMeasure g K T p t) ≤ B) :
    (∫ t in s..d, ∫ x, |normGradSqFun (g t) (u t) x - 1| + (4 / Z ^ 2) * u t x ^ 2
      ∂conjugateKernelMeasure g K T p t) ≤ δ + (4 / Z ^ 2) * B := by
  let D := fun t x => |normGradSqFun (g t) (u t) x - 1| + (4 / Z ^ 2) * u t x ^ 2
  have htime : Icc s d ⊆ Icc a b := fun t ht =>
    ⟨has.trans ht.1, ht.2.trans (hdT.le.trans hTb)⟩
  have hmetric := hg.contMDiffOn.mono (prod_mono htime Subset.rfl)
  have hdefc := ((gradient_norm_sq_continuousOn_family g hmetric u hu).sub
    (continuousOn_const (c := (1 : ℝ)))).abs
  have hDc : ContinuousOn (Function.uncurry D) (Icc s d ×ˢ univ) :=
    hdefc.add ((hu.continuousOn.pow 2).const_mul (4 / Z ^ 2))
  have hh := moving_integral_le_const_mul_add hK hg has hsd hdT hTb p D
    (fun t x => |normGradSqFun (g t) (u t) x - 1|)
    (fun t x => (4 / Z ^ 2) * u t x ^ 2)
    hDc hdefc ((hu.continuousOn.pow 2).const_mul _) 1 (fun _ _ _ => by simp only [one_mul]; rfl)
  simp only [one_mul, integral_const_mul, intervalIntegral.integral_const_mul] at hh
  exact hh.trans (add_le_add hdef (mul_le_mul_of_nonneg_left hmoment
    (div_nonneg (by norm_num) (sq_nonneg _))))

/-- The actual spacetime gradient error of a smooth scalar truncation
is controlled by the original gradient defect and square moment. Only
first-derivative bounds are needed; no Ricci equation is assumed. -/
theorem integral_truncation_gradient_error_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s d T Z δ B : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hZ : 0 < Z)
    (hd : ∀ x, deriv φ x ∈ Icc (0 : ℝ) 1)
    (hinner : ∀ x, |x| < Z / 2 → deriv φ x = 1)
    (hdef : (∫ t in s..d, ∫ x, |normGradSqFun (g t) (u t) x - 1|
      ∂conjugateKernelMeasure g K T p t) ≤ δ)
    (hmoment : (∫ t in s..d, ∫ x, u t x ^ 2
      ∂conjugateKernelMeasure g K T p t) ≤ B) :
    (∫ t in s..d, ∫ x, normGradSqFun (g t) (fun y => u t y - φ (u t y)) x
      ∂conjugateKernelMeasure g K T p t) ≤ δ + (4 / Z ^ 2) * B := by
  let D := fun t x => |normGradSqFun (g t) (u t) x - 1| + (4 / Z ^ 2) * u t x ^ 2
  have htime : Icc s d ⊆ Icc a b := fun t ht =>
    ⟨has.trans ht.1, ht.2.trans (hdT.le.trans hTb)⟩
  have hmetric := hg.contMDiffOn.mono (prod_mono htime Subset.rfl)
  have hdefc := ((gradient_norm_sq_continuousOn_family g hmetric u hu).sub
    (continuousOn_const (c := (1 : ℝ)))).abs
  have hDc : ContinuousOn (Function.uncurry D) (Icc s d ×ˢ univ) :=
    hdefc.add ((hu.continuousOn.pow 2).const_mul (4 / Z ^ 2))
  have hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun z : ℝ × M => φ (u z.1 z.2)) (Icc s d ×ˢ univ) :=
    hφ.contMDiff.comp_contMDiffOn hu
  have hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun z : ℝ × M => u z.1 z.2 - φ (u z.1 z.2)) (Icc s d ×ˢ univ) := hu.sub hv
  have hGc : ContinuousOn
      (fun z : ℝ × M => normGradSqFun (g z.1) (fun y => u z.1 y - φ (u z.1 y)) z.2)
      (Icc s d ×ˢ univ) :=
    gradient_norm_sq_continuousOn_family g hmetric (fun t x => u t x - φ (u t x)) hw
  have hb := moving_integral_le_const_mul_add hK hg has hsd hdT hTb p
    (fun t x => normGradSqFun (g t) (fun y => u t y - φ (u t y)) x) D (fun _ _ => 0)
    hGc hDc continuousOn_const 1 (fun t ht x => by
      simp only [one_mul, add_zero]
      have hus : ContMDiff I 𝓘(ℝ) ∞ (u t) :=
        contMDiffOn_univ.mp (hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
          (fun _ _ => ⟨ht, mem_univ _⟩))
      have hh := normGradSqFun_sub_comp_le_abs_defect_add_sq (g t) hZ
        (hφ.differentiable (by simp) (u t x)) (hus.mdifferentiableAt (by simp))
        (hd (u t x)) (hinner (u t x))
      dsimp only [D]
      convert hh using 1
      ring)
  simp only [one_mul, integral_zero, intervalIntegral.integral_zero, add_zero] at hb
  exact hb.trans (majorant_integral_le hK hg has hsd hdT hTb p u hu hdef hmoment)

/-- The actual spacetime heat residual after smooth truncation is
bounded by the original residual and the continuous tail majorant.
The scalar slope may have either sign; only its absolute bound is used. -/
theorem integral_truncation_heat_residual_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s d T Z δ B : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    {φ : ℝ → ℝ} {C : ℝ} (hφ : ContDiff ℝ ∞ φ) (hZ : 0 < Z) (hC : 0 ≤ C)
    (hd : ∀ x, |deriv φ x| ≤ 1)
    (hsecond : ∀ x, |deriv (deriv φ) x| ≤ C / Z)
    (hsecond_inner : ∀ x, |x| < Z / 2 → deriv (deriv φ) x = 0)
    (hdef : (∫ t in s..d, ∫ x, |normGradSqFun (g t) (u t) x - 1|
      ∂conjugateKernelMeasure g K T p t) ≤ δ)
    (hmoment : (∫ t in s..d, ∫ x, u t x ^ 2
      ∂conjugateKernelMeasure g K T p t) ≤ B) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    (∫ t in s..d, ∫ x,
      |derivWithin (fun r => φ (u r x)) (Icc s d) t -
        laplacian (LeviCivita (g t)) (g t) (fun y => φ (u t y)) x| ∂ν t) ≤
      (∫ t in s..d, ∫ x,
        |derivWithin (fun r => u r x) (Icc s d) t -
          laplacian (LeviCivita (g t)) (g t) (u t) x| ∂ν t) +
        (C / Z) * (δ + (4 / Z ^ 2) * B) := by
  dsimp only
  have hc : 0 ≤ C / Z := div_nonneg hC hZ.le
  rcases hsd.eq_or_lt with rfl | hsd'
  · simp only [intervalIntegral.integral_same, zero_add] at hdef hmoment ⊢
    exact mul_nonneg hc (add_nonneg hdef (mul_nonneg
      (div_nonneg (by norm_num) (sq_nonneg _)) hmoment))
  let D := fun t x => |normGradSqFun (g t) (u t) x - 1| + (4 / Z ^ 2) * u t x ^ 2
  have htime : Icc s d ⊆ Icc a b := fun t ht =>
    ⟨has.trans ht.1, ht.2.trans (hdT.le.trans hTb)⟩
  have hmetric := hg.contMDiffOn.mono (prod_mono htime Subset.rfl)
  have hdefc := ((gradient_norm_sq_continuousOn_family g hmetric u hu).sub
    (continuousOn_const (c := (1 : ℝ)))).abs
  have hDc : ContinuousOn (Function.uncurry D) (Icc s d ×ˢ univ) :=
    hdefc.add ((hu.continuousOn.pow 2).const_mul (4 / Z ^ 2))
  let R := fun t x => derivWithin (fun r => u r x) (Icc s d) t -
    laplacian (LeviCivita (g t)) (g t) (u t) x
  let v := fun t x => φ (u t x)
  have hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Icc s d ×ˢ univ) :=
    hφ.contMDiff.comp_contMDiffOn hu
  have hRc : ContinuousOn (Function.uncurry R) (Icc s d ×ˢ univ) :=
    (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc hsd') hmetric hu).continuousOn
  have hvRc :=
    (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc hsd') hmetric hv).continuousOn.abs
  have hb := moving_integral_le_const_mul_add hK hg has hsd hdT hTb p
    (fun t x => |derivWithin (fun r => v r x) (Icc s d) t -
      laplacian (LeviCivita (g t)) (g t) (v t) x|)
    (fun t x => |R t x|) (fun t x => (C / Z) * D t x)
    hvRc hRc.abs (hDc.const_mul _) 1 (fun t ht x => by
      simp only [one_mul]
      have hus : ContMDiff I 𝓘(ℝ) ∞ (u t) :=
        contMDiffOn_univ.mp (hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
          (fun _ _ => ⟨ht, mem_univ _⟩))
      have hut : DifferentiableOn ℝ (fun r => u r x) (Icc s d) := by
        have hh : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (fun r => u r x) (Icc s d) :=
          hu.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ ht => ⟨ht, mem_univ _⟩)
        exact hh.contDiffOn.differentiableOn (by simp)
      have hh := abs_heat_residualWithin_comp_le (g t) u (hφ.of_le (by simp)) x
        ((uniqueDiffOn_Icc hsd') t ht) (hus.of_le (by simp)) (hut t ht) hZ
        (hd (u t x)) (hsecond (u t x)) (hsecond_inner (u t x))
      dsimp only [v, R, D]
      convert hh using 1
      ring)
  simp only [one_mul, integral_const_mul, intervalIntegral.integral_const_mul] at hb
  exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (majorant_integral_le hK hg has hsd hdT hTb p u hu hdef hmoment) hc))

end RicciFlow.Analysis.Heat.Evolving
