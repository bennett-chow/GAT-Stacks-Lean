/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.GradientAlmostConstantParameters
import RicciFlow.Geometry.Flow.RicciFlow.TestSmallBudgetComponents
import RicciFlow.Analysis.Heat.Evolving.TestLargeBudgetComponents
import RicciFlow.Analysis.Heat.Evolving.ApproximateConstant
import RicciFlow.Geometry.Flow.RicciFlow.GradientFluctuation

/-! # Gradient almost constancy from the two original source budgets -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The paper's two combined budgets yield an explicit constant gradient
square up to a dimensionless integrated error. The metric, original Nash
anchor, ordinary derivatives and closed time band are unchanged. -/
theorem IsAlmostSelfsimilar.gradient_almost_constant_integrable_and_le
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
    (hδ : (∫ t in s..d, ∫ x,
      (Real.sqrt (T - t))⁻¹ * |deriv (fun r => u r x) t| +
      normSq0S (S.family.metric t) x 2 (hessTensorAt (S.family.metric t) (u t) x)
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ δ)
    (hA : (∫ t in s..d, ∫ x,
      (T - t)⁻¹ ^ 5 * u t x ^ 8 +
      (T - t)⁻¹ * (normGradSqFun (S.family.metric t) (u t) x) ^ 2 +
      deriv (fun r => u r x) t ^ 2
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ A) :
    ∃ q₀ : ℝ,
      IntegrableOn (fun t => ∫ x, (T - t)⁻¹ *
        |normGradSqFun (S.family.metric t) (u t) x - q₀|
        ∂conjugateKernelMeasure S.family.metric K T p t) (Icc s d) ∧
      (∫ t in s..d, ∫ x, (T - t)⁻¹ *
        |normGradSqFun (S.family.metric t) (u t) x - q₀|
        ∂conjugateKernelMeasure S.family.metric K T p t) ≤
        gradientAlmostConstantBound (Module.finrank ℝ E) Y ε A δ := by
  let g := S.family.metric
  let ν := fun t => conjugateKernelMeasure g K T p t
  let W := pointedNashEntropy g K (T - r ^ 2) T p
  let q := fun t => normGradSqFun (g t) (u t)
  let Z := fun t => ∫ x, (T - t)⁻¹ * u t x ^ 2 *
    (kernelPotential g K t T p x - ((Module.finrank ℝ E : ℝ) / 2 + W)) ∂ν t
  let L := ε⁻¹
  let aδ := 4 * Real.sqrt (2 * L) * Real.sqrt δ * Real.sqrt (L * (1 + A))
  let e := selfsimilarPotentialComparisonBound (Module.finrank ℝ E) Y ε A δ
  let v := selfsimilarPotentialVariationBound (Module.finrank ℝ E) Y ε A δ
  have hr := h.radius_pos
  have hδε : δ ≤ ε := by linarith only [hsmall, hε.1]
  have hstart : splittingStart T δ r ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε)
      (sq_nonneg r)) T
  have hs := (hband (left_mem_Icc.mpr hsd)).1
  have hd := (hband (right_mem_Icc.mpr hsd)).2
  have has := ha.trans (hstart.trans hs)
  have hdT := hd.trans_lt (splitting_time_order (T := T) hε.1 hε.2 hr).2
  have hL : T - s ≤ L * r ^ 2 := by
    dsimp only [splittingStart] at hs
    linarith only [hs]
  have hlen : d - s ≤ L * r ^ 2 := (sub_le_sub_right hdT.le s).trans hL
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  obtain ⟨hD, hH⟩ := test_small_budget_components S hS hK hg has hsd hdT hTb
    (htime.trans hcarrier) p u hu hδ
  obtain ⟨hU, hG, hD₂⟩ := test_large_budget_components hK hg has hsd hdT hTb p u hu hA
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hqc : ContinuousOn (Function.uncurry q) (Icc s d ×ˢ univ) :=
    gradient_norm_sq_continuousOn_family g hmetric u hu
  have hZc : ContinuousOn Z (Icc s d) :=
    integral_scaled_sq_kernelPotential_continuousOn_closed_band hK hg has hdT hTb
      p W u hu.continuousOn
  have hC := (h.potential_comparison_integrable_and_le hS hK hg ha hTb hflow hcarrier
    hε hsmall hanchor hsd hband u hu hH hU).2
  have hC' : (∫ t in s..d, |2 * (∫ x, q t x ∂ν t) - Z t|) ≤ r ^ 2 * e := by
    calc
      _ = ∫ t in s..d, |Z t - 2 * (∫ x, q t x ∂ν t)| := by
        apply intervalIntegral.integral_congr
        intro t _
        exact abs_sub_comm _ _
      _ ≤ _ := hC
  have hV : ∀ t ∈ Icc s d, |Z t - Z s| ≤ v :=
    h.potential_variation_le hS hK hg ha hTb hflow hcarrier hε hsmall hanchor
      hsd hband u hu hH hU hD hD₂ hG
  have hF : (∫ t in s..d, ∫ x, |q t x - ∫ y, q t y ∂ν t| ∂ν t) ≤ r ^ 2 * aδ := by
    have hh := gradient_sq_fluctuation_time_le_of_fourth_moment S hS hflow hg hK
      has hsd hdT hTb (htime.trans hcarrier) p u hu hL hH hG
    apply hh.trans_eq
    have h₁ : Real.sqrt (2 * (L * r ^ 2)) = r * Real.sqrt (2 * L) := by
      rw [show 2 * (L * r ^ 2) = r ^ 2 * (2 * L) by ring,
        Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
    have h₂ : Real.sqrt ((L * r ^ 2) * (1 + A)) = r * Real.sqrt (L * (1 + A)) := by
      rw [show (L * r ^ 2) * (1 + A) = r ^ 2 * (L * (1 + A)) by ring,
        Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
    rw [h₁, h₂]
    dsimp only [aδ]
    ring
  obtain ⟨hi, hb⟩ := fluctuation_from_approximate_mean_integrable_and_le hK hg
    has hsd hdT hTb p q Z hqc hZc hF hC' hV
  let c := (T - d)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (sub_nonneg.mpr hdT.le)
  have hL0 : 0 ≤ L := inv_nonneg.mpr hε.1.le
  have hv0 : 0 ≤ v := by
    simpa only [sub_self, abs_zero] using hV s (left_mem_Icc.mpr hsd)
  have hεinv : 0 ≤ ε⁻¹ := hL0
  have he0 : 0 ≤ e := by
    dsimp only [e, selfsimilarPotentialComparisonBound]
    positivity
  have ha0 : 0 ≤ aδ := by dsimp only [aδ]; positivity
  have hscale : c * r ^ 2 ≤ L := by
    have hτ : ε * r ^ 2 ≤ T - d := by
      dsimp only [splittingEnd] at hd
      linarith only [hd]
    apply (mul_le_mul_of_nonneg_right
      (inv_anti₀ (mul_pos hε.1 (sq_pos_of_pos hr)) hτ) (sq_nonneg r)).trans_eq
    dsimp only [L]
    field_simp [hε.1.ne', hr.ne']
  have hfinal : (∫ t in s..d, (T - t)⁻¹ * ∫ x, |q t x - Z s / 2| ∂ν t) ≤
      gradientAlmostConstantBound (Module.finrank ℝ E) Y ε A δ := by
    apply hb.trans
    change c * (r ^ 2 * aδ + r ^ 2 * e / 2 + (d - s) * v / 2) ≤ _
    calc
      _ ≤ c * (r ^ 2 * aδ + r ^ 2 * e / 2 + (L * r ^ 2) * v / 2) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlen hv0) (by norm_num))) hc
      _ = (c * r ^ 2) * (aδ + e / 2 + L * v / 2) := by ring
      _ ≤ L * (aδ + e / 2 + L * v / 2) := mul_le_mul_of_nonneg_right hscale
        (add_nonneg (add_nonneg ha0 (div_nonneg he0 (by norm_num)))
          (div_nonneg (mul_nonneg hL0 hv0) (by norm_num)))
      _ = _ := rfl
  refine ⟨Z s / 2, ?_, ?_⟩
  · simpa only [integral_const_mul] using hi
  · simpa only [integral_const_mul] using hfinal

end RicciFlow.Bamler.Structure
