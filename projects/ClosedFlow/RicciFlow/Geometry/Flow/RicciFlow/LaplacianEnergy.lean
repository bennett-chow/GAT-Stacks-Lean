/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.HessianEnergy
import RicciFlow.Geometry.Operator.Hessian.IntegralTrace
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity
import RicciFlow.Analysis.Heat.Evolving.ProductEnergy

/-! # Laplacian moments from the actual Hessian energy -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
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

/-- The intrinsic trace inequality controls the actual time-integrated
Laplacian square by the Hessian square, with integrability on the original
closed band, including coincident time endpoints. -/
theorem laplacian_sq_time_integrable_and_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (hcarrier : Icc s d ⊆ J.carrier) (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ)) :
    let ν := fun t => conjugateKernelMeasure S.family.metric K T p t
    let V := fun t => ∫ x,
      laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (u t) x ^ 2 ∂ν t
    IntegrableOn V (Icc s d) ∧
      (∫ t in s..d, V t) ≤ (Module.finrank ℝ E : ℝ) *
        ∫ t in s..d, ∫ x, normSq0S (S.family.metric t) x 2
          (hessTensorAt (S.family.metric t) (u t) x) ∂ν t := by
  rcases eq_or_lt_of_le hsd with rfl | hsd'
  · simp only [Icc_self, intervalIntegral.integral_same, mul_zero,
      le_refl, and_true]
    exact integrableOn_singleton
      (hx := by rw [Real.volume_singleton]; exact ENNReal.zero_lt_top)
  let ν := fun t => conjugateKernelMeasure S.family.metric K T p t
  let v := fun t => laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (u t)
  let H₂ := fun t x => normSq0S (S.family.metric t) x 2
    (hessTensorAt (S.family.metric t) (u t) x)
  let V := fun t => ∫ x, v t x ^ 2 ∂ν t
  let H := fun t => ∫ x, H₂ t x ∂ν t
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have haT := has.trans_lt (hsd.trans_lt hdT)
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hvc : ContinuousOn (Function.uncurry v) (Icc s d ×ˢ univ) :=
    (contMDiffOn_laplacian_of_joint_metric_within_normed S.family.metric hmetric hu).continuousOn
  have hVc : ContinuousOn V (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime
      (fun t x => v t x ^ 2) (hvc.pow 2)
  have hHc : ContinuousOn H (Icc s d) :=
    hessian_energy_continuousOn S hS hK hg has hsd' hdT hTb hcarrier p u hu
  have hp (t : ℝ) (ht : t ∈ Icc s d) : V t ≤ (Module.finrank ℝ E : ℝ) * H t := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (has.trans ht.1) (ht.2.trans hdT.le) hTb p
    have hut : ContMDiff I 𝓘(ℝ) ∞ (u t) :=
      hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht, mem_univ x⟩)
    exact integral_laplacian_sq_le_dim_mul_hessian (S.family.metric t) hut (ν t)
  have hVi : IntervalIntegrable V volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hVc)
  have hHi : IntervalIntegrable H volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hHc)
  have hV : (∫ t in s..d, V t) ≤ (Module.finrank ℝ E : ℝ) * ∫ t in s..d, H t := by
    have hh := intervalIntegral.integral_mono_on hsd hVi (hHi.const_mul _) hp
    simpa only [intervalIntegral.integral_const_mul] using hh
  exact ⟨hVc.integrableOn_Icc, hV⟩

/-- The absolute Laplacian has a space-time first moment controlled by
the interval length and the actual Hessian energy. -/
theorem abs_laplacian_time_integrable_and_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (hcarrier : Icc s d ⊆ J.carrier) (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ)) :
    let ν := fun t => conjugateKernelMeasure S.family.metric K T p t
    let F := fun t => ∫ x,
      |laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (u t) x| ∂ν t
    IntegrableOn F (Icc s d) ∧
      (∫ t in s..d, F t) ≤ Real.sqrt (d - s) *
        Real.sqrt ((Module.finrank ℝ E : ℝ) * ∫ t in s..d, ∫ x,
          normSq0S (S.family.metric t) x 2 (hessTensorAt (S.family.metric t) (u t) x) ∂ν t) := by
  let ν := fun t => conjugateKernelMeasure S.family.metric K T p t
  let v := fun t => laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (u t)
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hvc : ContinuousOn (Function.uncurry v) (Icc s d ×ˢ univ) :=
    (contMDiffOn_laplacian_of_joint_metric_within_normed S.family.metric hmetric hu).continuousOn
  obtain ⟨_, hV⟩ := laplacian_sq_time_integrable_and_le S hS hK hg has hsd hdT hTb
    hcarrier p u hu
  obtain ⟨hi, hb⟩ := abs_product_time_integrable_and_le_sqrt_energies hK hg has hsd hdT hTb
    p (fun _ _ => 1) v continuousOn_const hvc
  have hOne : (∫ t in s..d, ∫ _x : M, (1 : ℝ) ^ 2 ∂ν t) = d - s := by
    have heq : (∫ t in s..d, ∫ _x : M, (1 : ℝ) ^ 2 ∂ν t) = ∫ _t in s..d, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc s d := by simpa only [uIcc_of_le hsd] using ht
      let : IsProbabilityMeasure (ν t) :=
        hK.isProbabilityMeasure_conjugate (htime ht').1 (htime ht').2 hTb p
      simp
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one] using heq
  simp only [one_mul] at hi hb
  rw [hOne] at hb
  exact ⟨hi, hb.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hV) (Real.sqrt_nonneg _))⟩

end DifferentialGeometry.PDE.RicciFlow
