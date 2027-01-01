/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.FiniteSumAbsoluteIntegral
import RicciFlow.Analysis.Parabolic.WithinHeatResidual
import RicciFlow.Analysis.Parabolic.WithinHeatResidualFiniteCombinations
import RicciFlow.Analysis.Calculus.WithinDerivativeIntegral

/-! # Actual integrated heat errors of finite combinations -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff BigOperators

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual ordinary-derivative heat errors combine with absolute
coefficients. Smoothness only on the closed time band suffices, and all
integrability is derived using within-time residuals. Empty families,
signed coefficients and singleton time intervals are included. -/
theorem moving_heat_error_sum_smul_le {ι : Type*} [Fintype ι]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b) (p : M)
    (u : ι → ℝ → M → ℝ)
    (hu : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (u i))
      (Icc s d ×ˢ univ)) (c : ι → ℝ) :
    let w := fun t => ∑ i, c i • u i t
    (∫ t in s..d, ∫ x, |deriv (fun r => w r x) t -
      laplacian (LeviCivita (g t)) (g t) (w t) x| ∂conjugateKernelMeasure g K T p t) ≤
      ∑ i, |c i| * (∫ t in s..d, ∫ x, |deriv (fun r => u i r x) t -
        laplacian (LeviCivita (g t)) (g t) (u i t) x|
          ∂conjugateKernelMeasure g K T p t) := by
  classical
  dsimp only
  rcases hsd.eq_or_lt with rfl | hsd'
  · simp only [intervalIntegral.integral_same, mul_zero, Finset.sum_const_zero, le_refl]
  let w := fun t => ∑ i, c i • u i t
  let ν := fun t => conjugateKernelMeasure g K T p t
  let F := fun (z : ℝ → M → ℝ) t x => derivWithin (fun r => z r x) (Icc s d) t -
    laplacian (LeviCivita (g t)) (g t) (z t) x
  have htime : Icc s d ⊆ Icc a b := fun t ht =>
    ⟨has.trans ht.1, ht.2.trans (hdT.le.trans hTb)⟩
  have hmetric := hg.contMDiffOn.mono (prod_mono htime Subset.rfl)
  have hFc (i : ι) : ContinuousOn (Function.uncurry (F (u i))) (Icc s d ×ˢ univ) :=
    (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc hsd') hmetric (hu i)).continuousOn
  have hslice (i : ι) (t : ℝ) (ht : t ∈ Icc s d) : ContMDiff I 𝓘(ℝ) ∞ (u i t) :=
    contMDiffOn_univ.mp ((hu i).comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => ⟨ht, mem_univ _⟩))
  have hdiff (i : ι) (t : ℝ) (ht : t ∈ Icc s d) (x : M) :
      DifferentiableWithinAt ℝ (fun r => u i r x) (Icc s d) t := by
    have hh : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (fun r => u i r x) (Icc s d) :=
      (hu i).comp (contMDiffOn_id.prodMk contMDiffOn_const)
        (fun _ hr => ⟨hr, mem_univ x⟩)
    exact hh.contDiffOn.differentiableOn (by simp) t ht
  have hlinear (t : ℝ) (ht : t ∈ Icc s d) (x : M) :
      F w t x = ∑ i, c i * F (u i) t x := by
    have hh := heat_residualWithin_sum_mul (g t) u ((uniqueDiffOn_Icc hsd') t ht)
      (fun i => hslice i t ht) (fun i => hdiff i t ht x) c
    have hw : w = (fun r y => ∑ i, c i * u i r y) := by
      funext r y
      simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hw]
    exact hh
  have hb := moving_absolute_integral_sum_mul_le hK hg has hsd hdT hTb p
    (fun i => F (u i)) hFc c
  have hcombined : (∫ t in s..d, ∫ x, |F w t x| ∂ν t) ≤
      ∑ i, |c i| * (∫ t in s..d, ∫ x, |F (u i) t x| ∂ν t) := by
    convert hb using 1
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc s d := by simpa only [uIcc_of_le hsd] using ht
    apply integral_congr_ae
    filter_upwards with x
    rw [hlinear t ht' x]
  have htransfer (z : ℝ → M → ℝ) :
      (∫ t in s..d, ∫ x, |F z t x| ∂ν t) =
        ∫ t in s..d, ∫ x, |deriv (fun r => z r x) t -
          laplacian (LeviCivita (g t)) (g t) (z t) x| ∂ν t :=
    intervalIntegral.integral_integral_derivWithin_Icc_eq hsd ν z
      (fun t x y => |y - laplacian (LeviCivita (g t)) (g t) (z t) x|)
  simpa only [htransfer] using hcombined

end RicciFlow.Analysis.Heat.Evolving
