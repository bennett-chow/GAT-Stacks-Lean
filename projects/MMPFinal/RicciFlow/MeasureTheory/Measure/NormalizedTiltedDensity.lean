/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Normalized real profiles under exponential tilting

The actual normalized reweighting of a tilted measure is the normalized
exponentially weighted profile on the original measure. Zero profile mass
is allowed: both normalized densities are then zero in Lean's convention.
Probability conclusions still require positive mass and a nonnegative profile.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace MeasureTheory
/-- Normalizing a profile after exponential tilting normalizes its exponential weight. -/
theorem withDensity_normalized_tilted_eq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NeZero μ]
    {f F : Ω → ℝ} (he : Integrable (fun x => Real.exp (f x)) μ)
    (hF : AEMeasurable F μ) :
    (μ.tilted f).withDensity
        (fun x => ENNReal.ofReal (F x / (∫ y, F y ∂μ.tilted f))) =
      μ.withDensity (fun x => ENNReal.ofReal
        ((Real.exp (f x) * F x) / (∫ y, Real.exp (f y) * F y ∂μ))) := by
  have hQ : 0 < ∫ x, Real.exp (f x) ∂μ := integral_exp_pos he
  have hN : (∫ x, F x ∂μ.tilted f) =
      (∫ x, Real.exp (f x) * F x ∂μ) / (∫ x, Real.exp (f x) ∂μ) := by
    rw [integral_tilted]
    simp_rw [smul_eq_mul, div_mul_eq_mul_div, div_eq_mul_inv]
    rw [integral_mul_const]
  unfold Measure.tilted
  rw [← withDensity_mul₀ (he.aestronglyMeasurable.aemeasurable.div_const _).ennreal_ofReal
    (hF.div_const _).ennreal_ofReal]
  apply withDensity_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hQ.le)]
    congr 1
    change Real.exp (f x) / (∫ x, Real.exp (f x) ∂μ) *
      (F x / (∫ y, F y ∂μ.tilted f)) = _
    rw [hN]
    by_cases hP : (∫ y, Real.exp (f y) * F y ∂μ) = 0
    · simp [hP]
    · field_simp [hP, hQ.ne']
end MeasureTheory
