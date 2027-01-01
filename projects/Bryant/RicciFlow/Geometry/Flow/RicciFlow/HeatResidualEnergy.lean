/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.DifferenceMoments
import RicciFlow.Analysis.Heat.Evolving.HeatResidualIntegrability
import RicciFlow.Geometry.Flow.RicciFlow.LaplacianEnergy

/-! # Heat-residual moments from time-derivative and Hessian budgets -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Calculus RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The absolute first heat-residual moment is controlled by the
ordinary time-derivative budget and the intrinsic Hessian energy. The
original closed time domain suffices, including coincident endpoints. -/
theorem heat_residual_abs_time_integrable_and_le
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
    (hD : (∫ t in s..d, ∫ x, |deriv (fun r => u r x) t|
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ A) :
    let ν := fun t => conjugateKernelMeasure S.family.metric K T p t
    let v := fun t x => deriv (fun r => u r x) t -
      laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (u t) x
    let F := fun t => ∫ x, |v t x| ∂ν t
    IntegrableOn F (Icc s d) ∧
      (∫ t in s..d, F t) ≤ A + Real.sqrt (d - s) * Real.sqrt ((Module.finrank ℝ E : ℝ) * δ) := by
  rcases hsd.eq_or_lt with rfl | hsd'
  · simp only [intervalIntegral.integral_same] at hD hH
    simp only [Icc_self, intervalIntegral.integral_same, sub_self, Real.sqrt_zero, zero_mul,
      add_zero]
    refine ⟨integrableOn_singleton
      (hx := by rw [Real.volume_singleton]; exact ENNReal.zero_lt_top), ?_⟩
    exact hD
  let ν := fun t => conjugateKernelMeasure S.family.metric K T p t
  let D := fun t x => deriv (fun r => u r x) t
  let D' := fun t x => derivWithin (fun r => u r x) (Icc s d) t
  let l := fun t => laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (u t)
  let v := fun t x => D t x - l t x
  let v' := fun t x => D' t x - l t x
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hDc : ContinuousOn (Function.uncurry D') (Icc s d ×ˢ univ) := by
    intro z hz
    exact (hu.derivWithin_fst (uniqueDiffOn_Icc hsd') (m := ∞) (by simp)).continuousOn z hz
  have hlc : ContinuousOn (Function.uncurry l) (Icc s d ×ˢ univ) :=
    (contMDiffOn_laplacian_of_joint_metric_within_normed S.family.metric hmetric hu).continuousOn
  obtain ⟨hi, hb⟩ := abs_sub_time_integrable_and_le hK hg has hsd hdT hTb p D' l hDc hlc
  have heq : ∀ᵐ t ∂volume.restrict (Icc s d), D' t = D t := by
    filter_upwards [eventually_deriv_eq_derivWithin_Icc u s d] with t ht
    funext x
    exact (ht x).symm
  have hF : (fun t => ∫ x, |v' t x| ∂ν t) =ᵐ[volume.restrict (Icc s d)]
      (fun t => ∫ x, |v t x| ∂ν t) := by
    filter_upwards [heq] with t ht
    dsimp only [v', v]
    rw [ht]
  have hA : (∫ t in s..d, ∫ x, |D' t x| ∂ν t) =
      ∫ t in s..d, ∫ x, |D t x| ∂ν t := by
    simp only [intervalIntegral.integral_of_le hsd, ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [heq] with t ht
    rw [ht]
  have hFint : (∫ t in s..d, ∫ x, |v' t x| ∂ν t) =
      ∫ t in s..d, ∫ x, |v t x| ∂ν t := by
    simp only [intervalIntegral.integral_of_le hsd, ← integral_Icc_eq_integral_Ioc]
    exact integral_congr_ae hF
  change (∫ t in s..d, ∫ x, |v' t x| ∂ν t) ≤ _ at hb
  rw [hFint, hA] at hb
  have hLap := (abs_laplacian_time_integrable_and_le S hS hK hg has hsd hdT hTb
    hcarrier p u hu).2
  refine ⟨hi.congr hF, hb.trans ?_⟩
  exact add_le_add hD (hLap.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)))
    (Real.sqrt_nonneg _)))

/-- The second heat-residual moment is controlled by the
ordinary time-derivative budget and the intrinsic Hessian energy. The
original closed time domain suffices, including coincident endpoints. -/
theorem heat_residual_sq_time_integrable_and_le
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
    (hD : (∫ t in s..d, ∫ x, (deriv (fun r => u r x) t) ^ 2
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ A) :
    let ν := fun t => conjugateKernelMeasure S.family.metric K T p t
    let v := fun t x => deriv (fun r => u r x) t -
      laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (u t) x
    let F := fun t => ∫ x, (v t x) ^ 2 ∂ν t
    IntegrableOn F (Icc s d) ∧
      (∫ t in s..d, F t) ≤ 2 * A + 2 * ((Module.finrank ℝ E : ℝ) * δ) := by
  rcases hsd.eq_or_lt with rfl | hsd'
  · simp only [intervalIntegral.integral_same] at hD hH
    simp only [Icc_self, intervalIntegral.integral_same]
    refine ⟨integrableOn_singleton
      (hx := by rw [Real.volume_singleton]; exact ENNReal.zero_lt_top), ?_⟩
    exact add_nonneg (mul_nonneg (by norm_num) hD)
      (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hH))
  let ν := fun t => conjugateKernelMeasure S.family.metric K T p t
  let D := fun t x => deriv (fun r => u r x) t
  let D' := fun t x => derivWithin (fun r => u r x) (Icc s d) t
  let l := fun t => laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (u t)
  let v := fun t x => D t x - l t x
  let v' := fun t x => D' t x - l t x
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hDc : ContinuousOn (Function.uncurry D') (Icc s d ×ˢ univ) := by
    intro z hz
    exact (hu.derivWithin_fst (uniqueDiffOn_Icc hsd') (m := ∞) (by simp)).continuousOn z hz
  have hlc : ContinuousOn (Function.uncurry l) (Icc s d ×ˢ univ) :=
    (contMDiffOn_laplacian_of_joint_metric_within_normed S.family.metric hmetric hu).continuousOn
  obtain ⟨hi, hb⟩ := sq_sub_time_integrable_and_le hK hg has hsd hdT hTb p D' l hDc hlc
  have heq : ∀ᵐ t ∂volume.restrict (Icc s d), D' t = D t := by
    filter_upwards [eventually_deriv_eq_derivWithin_Icc u s d] with t ht
    funext x
    exact (ht x).symm
  have hF : (fun t => ∫ x, (v' t x) ^ 2 ∂ν t) =ᵐ[volume.restrict (Icc s d)]
      (fun t => ∫ x, (v t x) ^ 2 ∂ν t) := by
    filter_upwards [heq] with t ht
    dsimp only [v', v]
    rw [ht]
  have hA : (∫ t in s..d, ∫ x, (D' t x) ^ 2 ∂ν t) =
      ∫ t in s..d, ∫ x, (D t x) ^ 2 ∂ν t := by
    simp only [intervalIntegral.integral_of_le hsd, ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [heq] with t ht
    rw [ht]
  have hFint : (∫ t in s..d, ∫ x, (v' t x) ^ 2 ∂ν t) =
      ∫ t in s..d, ∫ x, (v t x) ^ 2 ∂ν t := by
    simp only [intervalIntegral.integral_of_le hsd, ← integral_Icc_eq_integral_Ioc]
    exact integral_congr_ae hF
  change (∫ t in s..d, ∫ x, (v' t x) ^ 2 ∂ν t) ≤ _ at hb
  rw [hFint, hA] at hb
  have hLap := (laplacian_sq_time_integrable_and_le S hS hK hg has hsd hdT hTb
    hcarrier p u hu).2
  refine ⟨hi.congr hF, hb.trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_left hD (by norm_num))
    (mul_le_mul_of_nonneg_left
      (hLap.trans (mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _))) (by norm_num))

end DifferentialGeometry.PDE.RicciFlow
