/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.TimeDerivativeFromResidual
import RicciFlow.Analysis.Calculus.BackwardTimeSqrtUpperBound

/-! # The small combined test budget from heat-residual and Hessian errors -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual combined small budget is produced from a heat-residual
first moment and Hessian energy. The constants expose the interval length
and distance from the kernel pole, with no outside-band smoothness. -/
theorem test_small_budget_le_of_heat_residual
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d T A δ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (hcarrier : Icc s d ⊆ J.carrier) (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hH : (∫ t in s..d, ∫ x, normSq0S (S.family.metric t) x 2
      (hessTensorAt (S.family.metric t) (u t) x)
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ δ)
    (hR : (∫ t in s..d, ∫ x, |deriv (fun r => u r x) t -
      laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (u t) x|
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ A) :
    (∫ t in s..d, ∫ x, (Real.sqrt (T - t))⁻¹ * |deriv (fun r => u r x) t| +
      normSq0S (S.family.metric t) x 2 (hessTensorAt (S.family.metric t) (u t) x)
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤
      (Real.sqrt (T - d))⁻¹ *
        (A + Real.sqrt (d - s) * Real.sqrt ((Module.finrank ℝ E : ℝ) * δ)) + δ := by
  obtain ⟨hDi, hDb⟩ := time_deriv_abs_integrable_and_le_of_heat_residual
    S hS hK hg has hsd hdT hTb hcarrier p u hu hH hR
  have hwi := intervalIntegral.inv_sqrt_weight_integrable_and_integral_le hsd hdT
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hsd).mpr hDi)
    (fun t _ => integral_nonneg (fun x => abs_nonneg _))
  rcases hsd.eq_or_lt with rfl | hsd'
  · simp only [intervalIntegral.integral_same] at hH hR ⊢
    simp only [sub_self, Real.sqrt_zero, zero_mul, add_zero]
    exact add_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hR) hH
  let ν := fun t => conjugateKernelMeasure S.family.metric K T p t
  let D := fun t x => derivWithin (fun r => u r x) (Icc s d) t
  let H₂ := fun t x => normSq0S (S.family.metric t) x 2
    (hessTensorAt (S.family.metric t) (u t) x)
  let Q := fun t x => (Real.sqrt (T - t))⁻¹ * |D t x|
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hDc : ContinuousOn (Function.uncurry D) (Icc s d ×ˢ univ) :=
    (hu.derivWithin_fst (uniqueDiffOn_Icc hsd') (m := ∞) (by simp)).continuousOn
  have hHc : ContinuousOn (Function.uncurry H₂) (Icc s d ×ˢ univ) :=
    hessTensorAt_normSq_family_continuousOn S.family.metric (uniqueDiffOn_Icc hsd') hmetric
      (hS.smoothMetric.metricTensor_cont.mono hcarrier) u hu
  have hwc : ContinuousOn (fun z : ℝ × M => (Real.sqrt (T - z.1))⁻¹)
      (Icc s d ×ˢ univ) :=
    (continuousOn_const.sub continuousOn_fst).sqrt.inv₀
      (fun z hz => ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr (hz.1.2.trans_lt hdT))))
  have hQc : ContinuousOn (Function.uncurry Q) (Icc s d ×ˢ univ) := hwc.mul hDc.abs
  have hb := moving_integral_le_const_mul_add hK hg has hsd hdT hTb p
    (fun t x => Q t x + H₂ t x) Q H₂ (hQc.add hHc) hQc hHc 1
    (fun _ _ _ => by simp only [one_mul, le_refl])
  change (∫ t in s..d, ∫ x, (Real.sqrt (T - t))⁻¹ * |D t x| + H₂ t x ∂ν t) ≤
    1 * ((∫ t in s..d, ∫ x, (Real.sqrt (T - t))⁻¹ * |D t x| ∂ν t) +
      ∫ t in s..d, ∫ x, H₂ t x ∂ν t) at hb
  rw [intervalIntegral.integral_integral_derivWithin_Icc_eq hsd ν u
      (fun t x y => (Real.sqrt (T - t))⁻¹ * |y| + H₂ t x),
    intervalIntegral.integral_integral_derivWithin_Icc_eq hsd ν u
      (fun t _ y => (Real.sqrt (T - t))⁻¹ * |y|), one_mul] at hb
  simp only [integral_const_mul] at hb
  exact hb.trans (add_le_add (hwi.2.trans
    (mul_le_mul_of_nonneg_left hDb (inv_nonneg.mpr (Real.sqrt_nonneg _)))) hH)

end DifferentialGeometry.PDE.RicciFlow
