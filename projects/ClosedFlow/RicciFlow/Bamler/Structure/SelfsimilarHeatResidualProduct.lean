/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SelfsimilarTestPotentialMoment
import RicciFlow.Analysis.Heat.Evolving.HeatResidualProduct
import RicciFlow.Geometry.Flow.RicciFlow.HeatResidualWeightedEnergy

/-! # The potential-weighted heat-residual error at arbitrary radius

This supplies Bamler III `eq_intint_bounds_4` from the original Nash
anchor, almost-selfsimilarity and the source component budgets.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Structure

/-- Dimensionless vanishing factor for the potential-weighted heat residual. -/
def selfsimilarHeatResidualProductBound (n : ℕ) (Y ε A δ : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt ε⁻¹ * (δ + Real.sqrt ((n : ℝ) * δ))) *
    Real.sqrt ((2 * A + 2 * ((n : ℝ) * δ) +
      Real.sqrt (ε⁻¹ + ε⁻¹ ^ 5 * A) *
        Real.sqrt (ε⁻¹ * selfsimilarPotentialMomentBound n Y 8)) / 2)

/-- The error factor vanishes with the selfsimilarity parameter, with no
radius or test-interval dependence in the limiting statement. -/
theorem tendsto_selfsimilarHeatResidualProductBound_zero (n : ℕ) (Y ε A : ℝ) :
    Tendsto (selfsimilarHeatResidualProductBound n Y ε A) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (selfsimilarHeatResidualProductBound n Y ε A) := by
    unfold selfsimilarHeatResidualProductBound
    fun_prop
  simpa only [selfsimilarHeatResidualProductBound, mul_zero, Real.sqrt_zero, add_zero,
    zero_add, zero_mul] using hc.tendsto 0

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual potential-weighted heat-residual product has an integrable
radius-square bound with an explicit dimensionless vanishing factor.
The derivative is ordinary and the test smoothness is only closed-band. -/
theorem IsAlmostSelfsimilar.heat_residual_potential_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r s d Y A : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε / 2)
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p)
    (hsd : s ≤ d)
    (hband : Icc s d ⊆ Icc (splittingStart T ε r) (splittingEnd T ε r))
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hH : (∫ t in s..d, ∫ x, normSq0S (S.family.metric t) x 2
      (hessTensorAt (S.family.metric t) (u t) x)
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ δ)
    (hD : (∫ t in s..d, ∫ x, (Real.sqrt (T - t))⁻¹ * |deriv (fun r => u r x) t|
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ δ)
    (hD₂ : (∫ t in s..d, ∫ x, deriv (fun r => u r x) t ^ 2
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ A)
    (hU : (∫ t in s..d, ∫ x, (T - t)⁻¹ ^ 5 * u t x ^ 8
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ A) :
    let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
    let ν := fun t => conjugateKernelMeasure S.family.metric K T p t
    let v := fun t x => deriv (fun r => u r x) t -
      laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (u t) x
    let z := fun t x => kernelPotential S.family.metric K t T p x -
      ((Module.finrank ℝ E : ℝ) / 2 + W)
    let F := fun t => ∫ x, |u t x * v t x| * |z t x| ∂ν t
    IntegrableOn F (Icc s d) ∧
      (∫ t in s..d, F t) ≤
        r ^ 2 * selfsimilarHeatResidualProductBound (Module.finrank ℝ E) Y ε A δ := by
  let ν := fun t => conjugateKernelMeasure S.family.metric K T p t
  let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
  let n : ℝ := Module.finrank ℝ E
  let z := fun t x => kernelPotential S.family.metric K t T p x - (n / 2 + W)
  let w := fun t x => u t x * z t x
  let v := fun t x => deriv (fun r => u r x) t -
    laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (u t) x
  let C := Real.sqrt (ε⁻¹ + ε⁻¹ ^ 5 * A) *
    Real.sqrt (ε⁻¹ * selfsimilarPotentialMomentBound (Module.finrank ℝ E) Y 8)
  have hr := h.radius_pos
  have hδε : δ ≤ ε := by linarith only [hsmall, hε.1]
  have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε)
      (sq_nonneg r)) T
  have hs := (hband (left_mem_Icc.mpr hsd)).1
  have has := ha.trans (hstart.trans hs)
  have hdT := (hband (right_mem_Icc.mpr hsd)).2.trans_lt
    (splitting_time_order (T := T) hε.1 hε.2 hr).2
  have hL : T - s ≤ ε⁻¹ * r ^ 2 := by
    dsimp only [splittingStart] at hs
    linarith only [hs]
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hzc : ContinuousOn (Function.uncurry z) (Icc s d ×ˢ univ) :=
    ((kernelPotential_contMDiffOn_earlier hK hTb p).continuousOn.mono
      (fun z hz => ⟨⟨has.trans hz.1.1, hz.1.2.trans_lt hdT⟩, hz.2⟩)).sub continuousOn_const
  have hwc : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ) := by
    intro q hq
    exact (hu.continuousOn q hq).mul (hzc q hq)
  obtain ⟨hi, hb⟩ := heat_residual_product_time_integrable_and_le_scaled hK hg has hsd hdT hTb
    p u w hu hwc hr
  have hV₁ : r * (∫ t in s..d, ∫ x, |v t x| ∂ν t) ≤
      r ^ 2 * (Real.sqrt ε⁻¹ * (δ + Real.sqrt (n * δ))) := by
    have hh := heat_residual_abs_time_le_of_weighted_deriv S hS hK hg has hsd hdT hTb
      (htime.trans hcarrier) p u hu hL hH hD
    apply (mul_le_mul_of_nonneg_left hh hr.le).trans_eq
    rw [Real.sqrt_mul (inv_nonneg.mpr hε.1.le), Real.sqrt_sq hr.le]
    ring
  have hV₂ : r ^ 2 * (∫ t in s..d, ∫ x, v t x ^ 2 ∂ν t) ≤
      r ^ 2 * (2 * A + 2 * (n * δ)) :=
    mul_le_mul_of_nonneg_left (heat_residual_sq_time_integrable_and_le S hS hK hg
      has hsd hdT hTb (htime.trans hcarrier) p u hu hH hD₂).2 (sq_nonneg r)
  have hW : (∫ t in s..d, ∫ x, w t x ^ 4 ∂ν t) / r ^ 4 ≤ r ^ 2 * C := by
    have hh := (h.test_potential_fourth_moment_integrable_and_le hS hK hg ha hTb
      hflow hcarrier hε hsmall hanchor hsd hband u hu.continuousOn hU).2
    apply (div_le_div_of_nonneg_right hh (pow_nonneg hr.le 4)).trans_eq
    apply (div_eq_iff (pow_ne_zero 4 hr.ne')).2
    ring
  have hbound : (∫ t in s..d, ∫ x, |v t x| * |w t x| ∂ν t) ≤
      r ^ 2 * selfsimilarHeatResidualProductBound (Module.finrank ℝ E) Y ε A δ := by
    apply hb.trans
    have hh := mul_le_mul (Real.sqrt_le_sqrt hV₁)
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (add_le_add hV₂ hW)
        (by norm_num : (0 : ℝ) ≤ 2))) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    apply hh.trans_eq
    rw [show (r ^ 2 * (2 * A + 2 * (n * δ)) + r ^ 2 * C) / 2 =
      r ^ 2 * ((2 * A + 2 * (n * δ) + C) / 2) by ring,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
    dsimp only [selfsimilarHeatResidualProductBound, C, n]
    ring
  have heq (t : ℝ) : (∫ x, |v t x| * |w t x| ∂ν t) =
      ∫ x, |u t x * v t x| * |z t x| ∂ν t := by
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [w]
    rw [abs_mul, abs_mul]
    ring
  refine ⟨hi.congr (Eventually.of_forall heq), ?_⟩
  simpa only [heq] using hbound

end RicciFlow.Bamler.Structure
