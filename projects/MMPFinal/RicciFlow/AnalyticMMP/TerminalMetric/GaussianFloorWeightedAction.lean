/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianFloorAction

/-!
# Exact weighted nonnegative action for the actual Gaussian floor

The actual finite real action agrees with the iterated nonnegative
integral against the time-dependent weighted measures. This connects
the tensor estimates to the action convention used by survivor recovery.
-/

noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal
namespace AnalyticMMP.TerminalMetric
/-- The actual nonnegative weighted floor action equals its finite real action. -/
theorem gaussian_floor_lintegral_action_eq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ × ℝ} (hZ : Measurable Z)
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b)
    (han : ∀ x, 0 ≤ a x) (hbn : ∀ x, 0 ≤ b x)
    {f : Ω → ℝ} (hf : Integrable f μ) (hfn : ∀ x, 0 ≤ f x)
    {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) :
    let q := initiallyNormalizedFloorDensity μ
      (fun s x => gaussianPlaneProfile a b s (Z x)) ε
    (∫⁻ s in Set.Ioc 0 L, ∫⁻ x, ENNReal.ofReal (f x)
      ∂μ.withDensity (fun x => ENNReal.ofReal (q s x))) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..L, ∫ x, q s x * f x ∂μ) := by
  let w := fun s x => gaussianPlaneProfile a b s (Z x)
  let q := initiallyNormalizedFloorDensity μ w ε
  let τ : Measure ℝ := volume.restrict (Set.Ioc 0 L)
  have hdata := gaussian_floor_probability_and_action hZ ha hb hca hcb han hbn hf hε hL
  have hqm (s : ℝ) : Measurable (q s) := by
    have hc : Continuous (gaussianPlaneProfile a b s) :=
      ((contDiff_gaussianPlaneProfile ha hb).comp
        (contDiff_const.prodMk contDiff_id)).continuous
    exact ((hc.measurable.comp hZ).add measurable_const).div_const _
  have hqint : Integrable (fun p : ℝ × Ω => q p.1 p.2 * f p.2) (τ.prod μ) := hdata.2.2.1
  have hpos (s : ℝ) (x : Ω) : 0 ≤ q s x := (hdata.1 s x).le
  calc
    _ = ∫⁻ s, (∫⁻ x, ENNReal.ofReal (q s x * f x) ∂μ) ∂τ := by
      apply lintegral_congr
      intro s
      rw [lintegral_withDensity_eq_lintegral_mul₀
        (hqm s).ennreal_ofReal.aemeasurable hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
      apply lintegral_congr
      intro x
      exact (ENNReal.ofReal_mul (hpos s x)).symm
    _ = ∫⁻ p : ℝ × Ω, ENNReal.ofReal (q p.1 p.2 * f p.2) ∂τ.prod μ := by
      rw [lintegral_prod _ hqint.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    _ = ENNReal.ofReal (∫ p : ℝ × Ω, q p.1 p.2 * f p.2 ∂τ.prod μ) :=
      (ofReal_integral_eq_lintegral_ofReal hqint
        (Filter.Eventually.of_forall fun p => mul_nonneg (hpos p.1 p.2) (hfn p.2))).symm
    _ = _ := by
      rw [integral_prod _ hqint]
      rw [intervalIntegral.integral_of_le hL]
end AnalyticMMP.TerminalMetric

