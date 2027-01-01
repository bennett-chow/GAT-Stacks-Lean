/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PolynomialMoments
import RicciFlow.Analysis.Heat.Evolving.HomogeneousMoments
import RicciFlow.Geometry.Flow.RicciFlow.LaplacianEnergy

/-! # The test-function Laplacian error from its Hessian energy

These estimates supply the `u Δu` term in Bamler III
`eq_nabu_approx_0_order`, using only time-integrated moments.
-/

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

/-- Space-time Cauchy--Schwarz and the intrinsic trace inequality control
the absolute test-Laplacian product by actual second-moment and Hessian
energies, with all integrability derived from closed-band smoothness. -/
theorem abs_mul_laplacian_time_integrable_and_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (hcarrier : Icc s d ⊆ J.carrier) (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ)) :
    let ν := fun t => conjugateKernelMeasure S.family.metric K T p t
    let F := fun t => ∫ x,
      |u t x * laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (u t) x| ∂ν t
    IntegrableOn F (Icc s d) ∧
      (∫ t in s..d, F t) ≤ Real.sqrt (∫ t in s..d, ∫ x, u t x ^ 2 ∂ν t) *
        Real.sqrt ((Module.finrank ℝ E : ℝ) * ∫ t in s..d, ∫ x,
          normSq0S (S.family.metric t) x 2 (hessTensorAt (S.family.metric t) (u t) x) ∂ν t) := by
  let v := fun t => laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (u t)
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hvc : ContinuousOn (Function.uncurry v) (Icc s d ×ˢ univ) :=
    (contMDiffOn_laplacian_of_joint_metric_within_normed S.family.metric hmetric hu).continuousOn
  obtain ⟨_, hV⟩ := laplacian_sq_time_integrable_and_le S hS hK hg has hsd hdT hTb
    hcarrier p u hu
  obtain ⟨hi, hb⟩ := abs_product_time_integrable_and_le_sqrt_energies hK hg has hsd hdT hTb
    p u v hu.continuousOn hvc
  exact ⟨hi, hb.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hV) (Real.sqrt_nonneg _))⟩

/-- The paper's time-weighted eighth moment and Hessian budget give a
uniform small bound for the test-Laplacian error, at any bounded backward
scale. No entropy or almost-selfsimilarity is needed for this estimate. -/
theorem abs_mul_laplacian_time_le_of_weighted_eighth_moment
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d T L A δ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (hcarrier : Icc s d ⊆ J.carrier) (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hL : T - s ≤ L)
    (hH : (∫ t in s..d, ∫ x, normSq0S (S.family.metric t) x 2
      (hessTensorAt (S.family.metric t) (u t) x)
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ δ)
    (hA : (∫ t in s..d, ∫ x, (T - t)⁻¹ ^ 5 * u t x ^ 8
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ A) :
    (∫ t in s..d, ∫ x,
      |u t x * laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (u t) x|
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤
        Real.sqrt (L + L ^ 5 * A) * Real.sqrt ((Module.finrank ℝ E : ℝ) * δ) := by
  have hA' : (∫ t in s..d, ∫ x, (T - t)⁻¹ ^ 5 * |u t x| ^ 8
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ A := by
    simpa only [(by decide : Even (8 : ℕ)).pow_abs] using hA
  have hU := integral_abs_pow_le_of_weighted_higher_moment hK hg has hsd hdT hTb p u
    hu.continuousOn 2 8 5 (by norm_num) hL hA'
  simp only [sq_abs] at hU
  have hlen : d - s ≤ L := (sub_le_sub_right hdT.le s).trans hL
  have hU' := hU.trans (add_le_add_left hlen (L ^ 5 * A))
  have hbound := (abs_mul_laplacian_time_integrable_and_le S hS hK hg has hsd hdT hTb
    hcarrier p u hu).2
  apply hbound.trans
  exact mul_le_mul (Real.sqrt_le_sqrt hU')
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Homogeneous test moments give the radius-square bound for the
test-Laplacian error without changing the metric, kernel, or time variable. -/
theorem abs_mul_laplacian_time_le_of_homogeneous_eighth_moment
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d T L A δ r : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (hcarrier : Icc s d ⊆ J.carrier) (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hL : T - s ≤ L * r ^ 2) (hr : 0 < r)
    (hH : (∫ t in s..d, ∫ x, normSq0S (S.family.metric t) x 2
      (hessTensorAt (S.family.metric t) (u t) x)
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ δ)
    (hA : (∫ t in s..d, ∫ x, (T - t)⁻¹ ^ 5 * u t x ^ 8
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ A) :
    (∫ t in s..d, ∫ x,
      |u t x * laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (u t) x|
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤
        r ^ 2 * (Real.sqrt (L + L ^ 5 * A) * Real.sqrt ((Module.finrank ℝ E : ℝ) * δ)) := by
  have hU := integral_abs_pow_le_of_homogeneous_weighted_moment hK hg has hsd hdT hTb p u
    hu.continuousOn 2 8 5 (by decide) (by decide) hL hr
    (by simpa only [(by decide : Even (8 : ℕ)).pow_abs] using hA)
  simp only [sq_abs] at hU
  have hb := (abs_mul_laplacian_time_integrable_and_le S hS hK hg has hsd hdT hTb
    hcarrier p u hu).2
  apply hb.trans
  have hh := mul_le_mul (Real.sqrt_le_sqrt hU)
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hH
      (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E))))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply hh.trans_eq
  rw [Real.sqrt_mul (pow_nonneg hr.le 4),
    show r ^ (2 + 2) = (r ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg r)]
  ring

end DifferentialGeometry.PDE.RicciFlow
