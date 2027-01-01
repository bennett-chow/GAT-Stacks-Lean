/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HeatResidualIntegrability
import RicciFlow.Analysis.Heat.Evolving.ScaledMomentProduct

/-! # Weighted heat-residual interpolation on a closed time band -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Calculus
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Scaled product interpolation for the ordinary heat residual and any jointly
continuous weight. Only smoothness within the original closed time band
is required; the ordinary derivative is used in every conclusion. -/
theorem heat_residual_product_time_integrable_and_le_scaled
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u w : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hw : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ)) (hr : 0 < r) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    let v := fun t x => deriv (fun r => u r x) t -
      laplacian (LeviCivita (g t)) (g t) (u t) x
    let F := fun t => ∫ x, |v t x| * |w t x| ∂ν t
    IntegrableOn F (Icc s d) ∧
      (∫ t in s..d, F t) ≤ Real.sqrt (r * ∫ t in s..d, ∫ x, |v t x| ∂ν t) *
        Real.sqrt ((r ^ 2 * (∫ t in s..d, ∫ x, v t x ^ 2 ∂ν t) +
          (∫ t in s..d, ∫ x, w t x ^ 4 ∂ν t) / r ^ 4) / 2) := by
  rcases hsd.eq_or_lt with rfl | hsd'
  · simp only [Icc_self, intervalIntegral.integral_same, mul_zero, Real.sqrt_zero, zero_mul,
      le_refl, and_true]
    exact integrableOn_singleton (hx := by rw [Real.volume_singleton]; exact ENNReal.zero_lt_top)
  let ν := fun t => conjugateKernelMeasure g K T p t
  let v := fun t x => deriv (fun r => u r x) t -
    laplacian (LeviCivita (g t)) (g t) (u t) x
  let v' := fun t x => derivWithin (fun r => u r x) (Icc s d) t -
    laplacian (LeviCivita (g t)) (g t) (u t) x
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hv := contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc hsd') hmetric hu
  have hvc : ContinuousOn (Function.uncurry v') (Icc s d ×ˢ univ) := by
    intro z hz
    exact hv.continuousOn z hz
  obtain ⟨hi, hb⟩ := moment_product_time_integrable_and_le_scaled hK hg has hsd hdT hTb
    p v' w hvc hw hr
  have heq : ∀ᵐ t ∂volume.restrict (Icc s d), v' t = v t := by
    filter_upwards [eventually_deriv_eq_derivWithin_Icc u s d] with t ht
    funext x
    dsimp only [v', v]
    rw [ht x]
  have hF : (fun t => ∫ x, |v' t x| * |w t x| ∂ν t) =ᵐ[volume.restrict (Icc s d)]
      (fun t => ∫ x, |v t x| * |w t x| ∂ν t) := by
    filter_upwards [heq] with t ht
    rw [ht]
  have hA : (∫ t in Icc s d, ∫ x, |v' t x| ∂ν t) =
      ∫ t in Icc s d, ∫ x, |v t x| ∂ν t := by
    apply integral_congr_ae
    filter_upwards [heq] with t ht
    rw [ht]
  have hB : (∫ t in Icc s d, ∫ x, v' t x ^ 2 ∂ν t) =
      ∫ t in Icc s d, ∫ x, v t x ^ 2 ∂ν t := by
    apply integral_congr_ae
    filter_upwards [heq] with t ht
    rw [ht]
  refine ⟨hi.congr hF, ?_⟩
  simp only [intervalIntegral.integral_of_le hsd, ← integral_Icc_eq_integral_Ioc] at hb ⊢
  rw [integral_congr_ae hF, hA, hB] at hb
  exact hb

/-- Product interpolation for the ordinary heat residual and any jointly
continuous weight. Only smoothness within the original closed time band
is required; the ordinary derivative is used in every conclusion. -/
theorem heat_residual_product_time_integrable_and_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u w : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hw : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ)) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    let v := fun t x => deriv (fun r => u r x) t -
      laplacian (LeviCivita (g t)) (g t) (u t) x
    let F := fun t => ∫ x, |v t x| * |w t x| ∂ν t
    IntegrableOn F (Icc s d) ∧
      (∫ t in s..d, F t) ≤ Real.sqrt (∫ t in s..d, ∫ x, |v t x| ∂ν t) *
        Real.sqrt (((∫ t in s..d, ∫ x, v t x ^ 2 ∂ν t) +
          ∫ t in s..d, ∫ x, w t x ^ 4 ∂ν t) / 2) := by
  simpa only [one_mul, one_pow, div_one] using
    heat_residual_product_time_integrable_and_le_scaled hK hg has hsd hdT hTb p u w hu hw
      (r := 1) (by norm_num)

end RicciFlow.Analysis.Heat.Evolving
