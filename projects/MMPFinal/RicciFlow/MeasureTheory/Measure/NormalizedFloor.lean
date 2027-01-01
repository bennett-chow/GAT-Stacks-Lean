/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.NormalizedDensity

/-!
# Fixed-denominator floor decomposition

The actual positive profile mass expresses a floor measure as a scaled
normalized profile plus a scaled background. The denominator is any
positive fixed constant; it need not equal the current slice mass.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace MeasureTheory
/-- A fixed-denominator positive floor decomposes using the actual profile mass. -/
theorem withDensity_add_div_eq_smul_normalized_add
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → ℝ}
    (hF : ∀ᵐ x ∂μ, 0 ≤ F x) {ε c : ℝ} (hε : 0 ≤ ε) (hc : 0 < c)
    (hZ : 0 < ∫ x, F x ∂μ) :
    μ.withDensity (fun x => ENNReal.ofReal ((F x + ε) / c)) =
      ENNReal.ofReal ((∫ x, F x ∂μ) / c) •
        μ.withDensity (fun x => ENNReal.ofReal (F x / (∫ y, F y ∂μ))) +
      ENNReal.ofReal (ε / c) • μ := by
  let Z := ∫ x, F x ∂μ
  have hid : (fun x => ENNReal.ofReal ((F x + ε) / c)) =ᵐ[μ]
      ((ENNReal.ofReal (Z / c)) •
        (fun x => ENNReal.ofReal (F x / Z)) + fun _ => ENNReal.ofReal (ε / c)) := by
    filter_upwards [hF] with x hx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← ENNReal.ofReal_mul (div_nonneg hZ.le hc.le),
      ← ENNReal.ofReal_add (mul_nonneg (div_nonneg hZ.le hc.le) (div_nonneg hx hZ.le))
        (div_nonneg hε hc.le)]
    congr 1
    field_simp [ne_of_gt hZ, ne_of_gt hc]
  rw [withDensity_congr_ae hid, withDensity_add_right _ measurable_const,
    withDensity_smul' _ _ ENNReal.ofReal_ne_top, withDensity_const]
end MeasureTheory

