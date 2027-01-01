/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.WithinDerivativeIntegral
import RicciFlow.Analysis.Heat.Evolving.MomentComparison
import RicciFlow.Geometry.Flow.RicciFlow.LaplacianEnergy

/-! # Weighted time-derivative square from residual and Hessian energies -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open scoped Manifold ContDiff
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A continuous band-nonnegative weight preserves the residual/Hessian control
of the actual ordinary time-derivative square, including dimension zero and
coincident time endpoints. All moving-measure integrability is derived. -/
theorem weighted_time_deriv_sq_integrable_and_le_of_heat_residual
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d T A B : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (hcarrier : Icc s d ⊆ J.carrier) (p : M) (u w : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hw : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ))
    (hw₀ : ∀ t ∈ Icc s d, ∀ x, 0 ≤ w t x)
    (hH : (∫ t in s..d, ∫ x, normSq0S (S.family.metric t) x 2
      (hessTensorAt (S.family.metric t) (u t) x) * w t x
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ B)
    (hR : (∫ t in s..d, ∫ x, (deriv (fun r => u r x) t -
      laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (u t) x) ^ 2 * w t x
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ A) :
    let F := fun t => ∫ x, (deriv (fun r => u r x) t) ^ 2 * w t x
      ∂conjugateKernelMeasure S.family.metric K T p t
    IntegrableOn F (Icc s d) ∧
      (∫ t in s..d, F t) ≤ 2 * (A + (Module.finrank ℝ E : ℝ) * B) := by
  dsimp only
  rcases eq_or_lt_of_le hsd with rfl | hsd'
  · refine ⟨?_, ?_⟩
    · rw [Icc_self]
      exact integrableOn_singleton
        (hx := by rw [Real.volume_singleton]; exact ENNReal.zero_lt_top)
    · simp only [intervalIntegral.integral_same] at hR hH ⊢
      have hnB := mul_nonneg (Nat.cast_nonneg (Module.finrank ℝ E)) hH
      linarith only [hR, hnB]
  let ν := fun t => conjugateKernelMeasure S.family.metric K T p t
  let D := fun t x => derivWithin (fun r => u r x) (Icc s d) t
  let l := fun t => laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (u t)
  let H₂ := fun t x => normSq0S (S.family.metric t) x 2
    (hessTensorAt (S.family.metric t) (u t) x)
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have haT := has.trans_lt (hsd.trans_lt hdT)
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hDc : ContinuousOn (Function.uncurry D) (Icc s d ×ˢ univ) :=
    (hu.derivWithin_fst (uniqueDiffOn_Icc hsd') (m := ∞) (by simp)).continuousOn
  have hlc : ContinuousOn (Function.uncurry l) (Icc s d ×ˢ univ) :=
    (contMDiffOn_laplacian_of_joint_metric_within_normed S.family.metric hmetric hu).continuousOn
  have hHc : ContinuousOn (Function.uncurry H₂) (Icc s d ×ˢ univ) :=
    hessTensorAt_normSq_family_continuousOn S.family.metric (uniqueDiffOn_Icc hsd')
      hmetric (hS.smoothMetric.metricTensor_cont.mono hcarrier) u hu
  have hDwc : ContinuousOn (Function.uncurry (fun t x => (D t x) ^ 2 * w t x))
      (Icc s d ×ˢ univ) := (hDc.pow 2).mul hw
  have hRwc : ContinuousOn (Function.uncurry (fun t x => (D t x - l t x) ^ 2 * w t x))
      (Icc s d ×ˢ univ) := ((hDc.sub hlc).pow 2).mul hw
  have hNwc : ContinuousOn (Function.uncurry
      (fun t x => (Module.finrank ℝ E : ℝ) * (H₂ t x * w t x)))
      (Icc s d ×ˢ univ) := (hHc.mul hw).const_mul _
  have hFi : IntegrableOn (fun t => ∫ x, (D t x) ^ 2 * w t x ∂ν t) (Icc s d) :=
    (hK.continuousOn_conjugate_moving_integral hg haT hTb p htime
      (fun t x => (D t x) ^ 2 * w t x) hDwc).integrableOn_Icc
  have heq : (fun t => ∫ x, (D t x) ^ 2 * w t x ∂ν t) =ᵐ[volume.restrict (Icc s d)]
      (fun t => ∫ x, (deriv (fun r => u r x) t) ^ 2 * w t x ∂ν t) := by
    filter_upwards [RicciFlow.Analysis.Calculus.eventually_deriv_eq_derivWithin_Icc u s d]
      with t ht
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [D]
    rw [← ht x]
  refine ⟨hFi.congr_fun_ae heq, ?_⟩
  have hb := moving_integral_le_const_mul_add hK hg has hsd hdT hTb p
    (fun t x => (D t x) ^ 2 * w t x)
    (fun t x => (D t x - l t x) ^ 2 * w t x)
    (fun t x => (Module.finrank ℝ E : ℝ) * (H₂ t x * w t x))
    hDwc hRwc hNwc 2 (fun t ht x => by
      have hut : ContMDiff I 𝓘(ℝ) ∞ (u t) :=
        hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨ht, mem_univ y⟩)
      have htrace := mul_le_mul_of_nonneg_right
        (laplacian_sq_le_dim_mul_normSq_hessTensorAt (S.family.metric t) hut x) (hw₀ t ht x)
      have hsq := mul_le_mul_of_nonneg_right
        (add_sq_le (a := D t x - l t x) (b := l t x)) (hw₀ t ht x)
      simp only [sub_add_cancel] at hsq
      dsimp only [l, H₂] at htrace ⊢
      nlinarith only [htrace, hsq])
  rw [intervalIntegral.integral_integral_derivWithin_Icc_eq hsd ν u
      (fun t x y => y ^ 2 * w t x),
    intervalIntegral.integral_integral_derivWithin_Icc_eq hsd ν u
      (fun t x y => (y - l t x) ^ 2 * w t x)] at hb
  simp only [integral_const_mul, intervalIntegral.integral_const_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left
    (add_le_add hR (mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _))) (by norm_num))

end DifferentialGeometry.PDE.RicciFlow
