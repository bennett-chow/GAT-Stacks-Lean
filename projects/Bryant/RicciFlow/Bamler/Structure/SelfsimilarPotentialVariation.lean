/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.SquaredPotentialVariation
import RicciFlow.Bamler.Structure.SelfsimilarPotentialMean
import RicciFlow.Bamler.Structure.SelfsimilarHeatResidualProduct
import RicciFlow.Bamler.Structure.GradientPotentialFluctuationScale
import RicciFlow.Bamler.Structure.SelfsimilarBracketProduct
import RicciFlow.Bamler.Structure.SelfsimilarTraceProduct
import RicciFlow.Analysis.Heat.Evolving.GradientMoment

/-! # Radius-independent variation of the actual potential moment -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Structure

/-- Dimensionless time-variation factor, retaining the signed potential mean. -/
def selfsimilarPotentialVariationBound (n : ℕ) (Y ε A δ : ℝ) : ℝ :=
  (ε⁻¹) ^ 2 * (Real.sqrt (ε⁻¹ * δ) * Real.sqrt
    ((selfsimilarBracketSecondMomentBound n Y ε + ε⁻¹ ^ 5 * A) / 2) +
      2 * (Real.sqrt (ε⁻¹ + ε⁻¹ ^ 5 * A) * Real.sqrt ((n : ℝ) * ε⁻¹ * δ))) +
    2 * ε⁻¹ * (selfsimilarHeatResidualProductBound n Y ε A δ +
      gradientPotentialFluctuationBound n Y ε⁻¹ A δ +
      (2 * δ * (1 + Y / ε)) * (ε⁻¹ * (1 + A)))

/-- Time variation vanishes independently of radius and the selected subinterval. -/
theorem tendsto_selfsimilarPotentialVariationBound_zero (n : ℕ) (Y ε A : ℝ) :
    Tendsto (selfsimilarPotentialVariationBound n Y ε A) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (selfsimilarPotentialVariationBound n Y ε A) := by
    unfold selfsimilarPotentialVariationBound selfsimilarHeatResidualProductBound
      gradientPotentialFluctuationBound
    fun_prop
  simpa only [selfsimilarPotentialVariationBound, selfsimilarHeatResidualProductBound,
    gradientPotentialFluctuationBound, mul_zero, Real.sqrt_zero, zero_mul, add_zero,
    zero_add] using hc.tendsto 0

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original component budgets control the potential moment throughout
its closed time band by a radius-independent factor tending to zero. -/
theorem IsAlmostSelfsimilar.potential_variation_le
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
    (hU : (∫ t in s..d, ∫ x, (T - t)⁻¹ ^ 5 * u t x ^ 8
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ A)
    (hD : (∫ t in s..d, ∫ x, (Real.sqrt (T - t))⁻¹ * |deriv (fun r => u r x) t|
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ δ)
    (hD₂ : (∫ t in s..d, ∫ x, deriv (fun r => u r x) t ^ 2
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ A)
    (hA : (∫ t in s..d, ∫ x, (T - t)⁻¹ * (normGradSqFun (S.family.metric t) (u t) x) ^ 2
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ A) :
    let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
    let Z := fun t => ∫ x, (T - t)⁻¹ * u t x ^ 2 *
      (kernelPotential S.family.metric K t T p x - ((Module.finrank ℝ E : ℝ) / 2 + W))
      ∂conjugateKernelMeasure S.family.metric K T p t
    ∀ t ∈ Icc s d, |Z t - Z s| ≤
      selfsimilarPotentialVariationBound (Module.finrank ℝ E) Y ε A δ := by
  dsimp only
  let n : ℝ := Module.finrank ℝ E
  let L := ε⁻¹
  let η := 2 * δ * (1 + Y / ε)
  let j₂ := Real.sqrt (L * δ) * Real.sqrt
    ((selfsimilarBracketSecondMomentBound (Module.finrank ℝ E) Y ε + L ^ 5 * A) / 2)
  let j₃ := Real.sqrt (L + L ^ 5 * A) * Real.sqrt (n * L * δ)
  let j₄ := selfsimilarHeatResidualProductBound (Module.finrank ℝ E) Y ε A δ
  let j₅ := gradientPotentialFluctuationBound (Module.finrank ℝ E) Y L A δ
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
  have hA0 : 0 ≤ A := (intervalIntegral.integral_nonneg hsd (fun t ht =>
    integral_nonneg (fun x => mul_nonneg
      (inv_nonneg.mpr (sub_nonneg.mpr (ht.2.trans hdT.le))) (sq_nonneg _)))).trans hA
  have hY := h.nash_lower_parameter_nonneg hS hK hg ha hTb hflow hcarrier hanchor
  have hη : 0 ≤ η := mul_nonneg (mul_nonneg (by norm_num) h.epsilon_pos.le)
    (add_nonneg (by norm_num) (div_nonneg hY hε.1.le))
  have h₂ := (h.sq_mul_abs_bracket_integrable_and_le hS hK hg ha hTb hflow hcarrier
    hε hsmall hanchor hsd hband u hu.continuousOn hU).2
  have h₃ := (h.sq_mul_abs_trace_integrable_and_le hS hK hg ha hTb hδε hε.2
    hsd hband u hu.continuousOn hU).2
  have h₄ := (h.heat_residual_potential_integrable_and_le hS hK hg ha hTb hflow hcarrier
    hε hsmall hanchor hsd hband u hu hH hD hD₂ hU).2
  have h₅ := (h.gradient_potential_fluctuation_integrable_and_le hS hK hg ha hTb
    hflow hcarrier hε hsmall hanchor hsd hband u hu hH hA).2
  rw [gradientPotentialFluctuationBound_mul_sq _ _ _ _ _ hr.le] at h₅
  have hQ : (∫ t in s..d, ∫ x, normGradSqFun (S.family.metric t) (u t) x
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ r ^ 2 * (L * (1 + A)) := by
    apply (integral_gradient_sq_le_of_weighted_fourth_moment hK hg has hsd hdT hTb
      u hu p hA).trans
    calc
      _ ≤ L * r ^ 2 + (L * r ^ 2) * A := add_le_add
        ((sub_le_sub_right hdT.le s).trans hL) (mul_le_mul_of_nonneg_right hL hA0)
      _ = _ := by ring
  have hv := sq_kernelPotential_variation_le S hS hflow hg hK has hsd hdT hTb hη p
    (pointedNashEntropy S.family.metric K (T - r ^ 2) T p) u hu
    (fun t ht => h.centered_potential_mean_abs_le hS hK hg ha hTb hflow hcarrier
      hε hδε hanchor (hband ⟨ht.1.le, ht.2.le⟩)) h₂ h₃ h₄ h₅ hQ
  let c := (T - d)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (sub_nonneg.mpr hdT.le)
  have hscale : c * r ^ 2 ≤ L := by
    have hτ : ε * r ^ 2 ≤ T - d := by
      dsimp only [splittingEnd] at hd
      linarith only [hd]
    apply (mul_le_mul_of_nonneg_right
      (inv_anti₀ (mul_pos hε.1 (sq_pos_of_pos hr)) hτ) (sq_nonneg r)).trans_eq
    dsimp only [L]
    field_simp [hε.1.ne', hr.ne']
  have hscale2 : c ^ 2 * r ^ 4 ≤ L ^ 2 := by
    have hh := mul_self_le_mul_self (mul_nonneg hc (sq_nonneg r)) hscale
    nlinarith only [hh]
  have hj₂ : 0 ≤ j₂ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hj₃ : 0 ≤ j₃ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hj₄ : 0 ≤ j₄ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hj₅ : 0 ≤ j₅ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hrest : 0 ≤ j₄ + j₅ + η * (L * (1 + A)) :=
    add_nonneg (add_nonneg hj₄ hj₅) (mul_nonneg hη
      (mul_nonneg (inv_nonneg.mpr hε.1.le) (add_nonneg (by norm_num) hA0)))
  intro t ht
  apply (hv t ht).trans
  change c ^ 2 * (r ^ 4 * j₂ + 2 * (r ^ 4 * j₃)) +
    2 * c * (r ^ 2 * j₄ + r ^ 2 * j₅ + η * (r ^ 2 * (L * (1 + A)))) ≤ _
  calc
    _ = (c ^ 2 * r ^ 4) * (j₂ + 2 * j₃) +
        2 * (c * r ^ 2) * (j₄ + j₅ + η * (L * (1 + A))) := by ring
    _ ≤ L ^ 2 * (j₂ + 2 * j₃) + 2 * L * (j₄ + j₅ + η * (L * (1 + A))) :=
      add_le_add (mul_le_mul_of_nonneg_right hscale2
        (add_nonneg hj₂ (mul_nonneg (by norm_num) hj₃)))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale (by norm_num)) hrest)
    _ = _ := rfl

end RicciFlow.Bamler.Structure
