/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.WithinDerivativeIntegral
import RicciFlow.Analysis.Heat.Evolving.MomentComparison
import RicciFlow.Analysis.Heat.Evolving.GradientMoment

/-! # Producing the combined higher-moment test budget -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Bounds for the unweighted eighth potential moment, fourth gradient moment
and ordinary time-derivative square produce the source's combined test budget.
The weights are bounded by their values at the final time. All integrability
is derived from smoothness on the original closed band. -/
theorem test_large_budget_le_of_moments
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s d T A B C : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hU : (∫ t in s..d, ∫ x, u t x ^ 8 ∂conjugateKernelMeasure g K T p t) ≤ A)
    (hG : (∫ t in s..d, ∫ x, (normGradSqFun (g t) (u t) x) ^ 2
      ∂conjugateKernelMeasure g K T p t) ≤ B)
    (hD : (∫ t in s..d, ∫ x, deriv (fun r => u r x) t ^ 2
      ∂conjugateKernelMeasure g K T p t) ≤ C) :
    (∫ t in s..d, ∫ x, (T - t)⁻¹ ^ 5 * u t x ^ 8 +
      (T - t)⁻¹ * (normGradSqFun (g t) (u t) x) ^ 2 +
      deriv (fun r => u r x) t ^ 2 ∂conjugateKernelMeasure g K T p t) ≤
        (T - d)⁻¹ ^ 5 * A + (T - d)⁻¹ * B + C := by
  have hweight0 : 0 ≤ (T - d)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hdT.le)
  rcases hsd.eq_or_lt with rfl | hsd'
  · simp only [intervalIntegral.integral_same] at hU hG hD ⊢
    exact add_nonneg (add_nonneg (mul_nonneg (pow_nonneg hweight0 5) hU)
      (mul_nonneg hweight0 hG)) hD
  let ν := fun t => conjugateKernelMeasure g K T p t
  let D := fun t x => derivWithin (fun r => u r x) (Icc s d) t
  let Q := fun t x => normGradSqFun (g t) (u t) x
  let F := fun t x => (T - t)⁻¹ ^ 5 * u t x ^ 8 + (T - t)⁻¹ * Q t x ^ 2
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hDc : ContinuousOn (Function.uncurry D) (Icc s d ×ˢ univ) :=
    (hu.derivWithin_fst (uniqueDiffOn_Icc hsd') (m := ∞) (by simp)).continuousOn
  have hQc : ContinuousOn (Function.uncurry Q) (Icc s d ×ˢ univ) :=
    gradient_norm_sq_continuousOn_family g hmetric u hu
  have hwc : ContinuousOn (fun z : ℝ × M => (T - z.1)⁻¹)
      (Icc s d ×ˢ univ) :=
    (continuousOn_const.sub continuousOn_fst).inv₀
      (fun z hz => ne_of_gt (sub_pos.mpr (hz.1.2.trans_lt hdT)))
  have hFc : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ) :=
    ((hwc.pow 5).mul (hu.continuousOn.pow 8)).add (hwc.mul (hQc.pow 2))
  have hU8c : ContinuousOn (Function.uncurry (fun t x => (T - d)⁻¹ ^ 5 * u t x ^ 8))
      (Icc s d ×ˢ univ) := continuousOn_const.mul (hu.continuousOn.pow 8)
  have hQ2c : ContinuousOn (Function.uncurry (fun t x => (T - d)⁻¹ * Q t x ^ 2))
      (Icc s d ×ˢ univ) := continuousOn_const.mul (hQc.pow 2)
  have hD2c : ContinuousOn (Function.uncurry (fun t x => D t x ^ 2))
      (Icc s d ×ˢ univ) := by
    change ContinuousOn (fun z : ℝ × M => D z.1 z.2 ^ 2) (Icc s d ×ˢ univ)
    exact hDc.pow 2
  have hF := moving_integral_le_const_mul_add hK hg has hsd hdT hTb p F
    (fun t x => (T - d)⁻¹ ^ 5 * u t x ^ 8)
    (fun t x => (T - d)⁻¹ * Q t x ^ 2) hFc hU8c hQ2c 1 (by
      intro t ht x
      have hw0 : 0 ≤ (T - t)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr (ht.2.trans hdT.le))
      have hwb : (T - t)⁻¹ ≤ (T - d)⁻¹ :=
        inv_anti₀ (sub_pos.mpr hdT) (sub_le_sub_left ht.2 T)
      simp only [one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hw0 hwb 5) (by positivity))
        (mul_le_mul_of_nonneg_right hwb (sq_nonneg _)))
  simp only [one_mul, integral_const_mul, intervalIntegral.integral_const_mul] at hF
  have hFDc : ContinuousOn (Function.uncurry (fun t x => F t x + D t x ^ 2))
      (Icc s d ×ˢ univ) := by
    change ContinuousOn (fun z : ℝ × M => F z.1 z.2 + D z.1 z.2 ^ 2)
      (Icc s d ×ˢ univ)
    exact hFc.add hD2c
  have hb := moving_integral_le_const_mul_add hK hg has hsd hdT hTb p
    (fun t x => F t x + D t x ^ 2) F (fun t x => D t x ^ 2)
    hFDc hFc hD2c 1 (fun _ _ _ => by simp only [one_mul, le_refl])
  change (∫ t in s..d, ∫ x, F t x + D t x ^ 2 ∂ν t) ≤
    1 * ((∫ t in s..d, ∫ x, F t x ∂ν t) + ∫ t in s..d, ∫ x, D t x ^ 2 ∂ν t) at hb
  rw [intervalIntegral.integral_integral_derivWithin_Icc_eq hsd ν u
      (fun t x y => F t x + y ^ 2),
    intervalIntegral.integral_integral_derivWithin_Icc_eq hsd ν u
      (fun _ _ y => y ^ 2), one_mul] at hb
  exact hb.trans (add_le_add (hF.trans (add_le_add
    (mul_le_mul_of_nonneg_left hU (pow_nonneg hweight0 5))
    (mul_le_mul_of_nonneg_left hG hweight0))) hD)

end RicciFlow.Analysis.Heat.Evolving
