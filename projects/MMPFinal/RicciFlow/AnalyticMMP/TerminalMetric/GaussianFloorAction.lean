/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.InitialFloorDensity
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianParameterDomains

/-!
# Actual positive Gaussian floor and its finite action

The floor uses a single initial normalization. It is positive everywhere
and initially a probability density. Actual product integrability and
Fubini give the exact time-integrated cost decomposition for any integrable
source factor. No boundedness of the coordinate map is assumed.
-/

noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology
namespace AnalyticMMP.TerminalMetric
/-- The actual Gaussian floor is initially a probability and has an exact finite action formula. -/
theorem gaussian_floor_probability_and_action
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ × ℝ} (hZ : Measurable Z)
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b)
    (han : ∀ x, 0 ≤ a x) (hbn : ∀ x, 0 ≤ b x)
    {f : Ω → ℝ} (hf : Integrable f μ) {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) :
    let w := fun s x => gaussianPlaneProfile a b s (Z x)
    let q := initiallyNormalizedFloorDensity μ w ε
    (∀ s x, 0 < q s x) ∧
    IsProbabilityMeasure (μ.withDensity (fun x => ENNReal.ofReal (q 0 x))) ∧
    Integrable (fun p : ℝ × Ω => q p.1 p.2 * f p.2)
      ((volume.restrict (Set.Ioc 0 L)).prod μ) ∧
    (∫ s in (0 : ℝ)..L, ∫ x, q s x * f x ∂μ) =
      ((∫ s in (0 : ℝ)..L, ∫ x, w s x * f x ∂μ) + ε * L * (∫ x, f x ∂μ)) /
        ((∫ x, w 0 x ∂μ) + ε) := by
  let w := fun s x => gaussianPlaneProfile a b s (Z x)
  let q := initiallyNormalizedFloorDensity μ w ε
  let c := (∫ x, w 0 x ∂μ) + ε
  let τ : Measure ℝ := volume.restrict (Set.Ioc 0 L)
  have hwn (s : ℝ) (x : Ω) : 0 ≤ w s x := gaussianPlaneProfile_nonneg han hbn s (Z x)
  have hw0 : Integrable (w 0) μ := integrable_gaussianPlaneProfile_comp ha hb hca hcb hZ 0
  have hτ : ∀ᵐ s ∂τ, s ∈ Set.Icc 0 L := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact ⟨hs.1.le, hs.2⟩
  have hP := integrable_gaussianPlaneProfile_mul_source_prod ha hb hca hcb isCompact_Icc hτ hZ hf
  have hF := hf.comp_snd τ
  have hq : Integrable (fun p : ℝ × Ω => q p.1 p.2 * f p.2) (τ.prod μ) := by
    convert (hP.add (hF.const_mul ε)).div_const c using 1
    funext p
    dsimp only [q, initiallyNormalizedFloorDensity, c, w, Pi.add_apply, Pi.div_apply]
    ring
  have hformula :
      (∫ p : ℝ × Ω, q p.1 p.2 * f p.2 ∂τ.prod μ) =
        ((∫ p : ℝ × Ω, w p.1 p.2 * f p.2 ∂τ.prod μ) +
          ε * (∫ p : ℝ × Ω, f p.2 ∂τ.prod μ)) / c := by
    calc
      _ = ∫ p : ℝ × Ω, (w p.1 p.2 * f p.2 + ε * f p.2) / c ∂τ.prod μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun p => by
          dsimp only [q, initiallyNormalizedFloorDensity, c]
          ring
      _ = _ := by
        rw [integral_div, integral_add hP (hF.const_mul ε), integral_const_mul]
  have hτmass : τ.real Set.univ = L := by
    simp only [τ, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hL]
  have hback : (∫ p : ℝ × Ω, f p.2 ∂τ.prod μ) = L * (∫ x, f x ∂μ) := by
    rw [integral_prod _ hF]
    dsimp only
    rw [integral_const, hτmass, smul_eq_mul]
  refine ⟨initiallyNormalizedFloorDensity_pos hwn hε,
    isProbabilityMeasure_initiallyNormalizedFloorDensity hw0 (hwn 0) hε, hq, ?_⟩
  rw [integral_prod _ hq, integral_prod _ hP, hback] at hformula
  simpa only [τ, c, intervalIntegral.integral_of_le hL, mul_assoc] using hformula
end AnalyticMMP.TerminalMetric
