/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.MonotoneTests
import Mathlib.Tactic

/-! # Bounded second factors are controlled by the actual first-factor test deficit -/
noncomputable section
open Set Filter MeasureTheory
namespace RicciFlow.Analysis.Integration.Measure

/-- Multiplying a nonnegative integrable density by a globally bounded second
factor costs at most that bound times the actual discarded density mass. This
holds on the entire measure space, not just on the support of the test. -/
theorem abs_integral_product_test_deficit_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {u v q : X → ℝ} {B : ℝ}
    (hu : Integrable u μ) (hu0 : ∀ x, 0 ≤ u x)
    (hv : AEStronglyMeasurable v μ) (hvb : ∀ x, |v x| ≤ B)
    (hq : AEStronglyMeasurable q μ) (hqb : ∀ x, q x ∈ Icc 0 1) :
    |(∫ x, u x * v x ∂μ) - ∫ x, u x * v x * q x ∂μ| ≤
      B * ((∫ x, u x ∂μ) - ∫ x, u x * q x ∂μ) := by
  have huv := hu.mul_bdd hv (Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using hvb x)
  have huvq := integrable_density_mul_unit_test huv hq (Eventually.of_forall hqb)
  have huq := integrable_density_mul_unit_test hu hq (Eventually.of_forall hqb)
  have htail : Integrable (fun x => u x * (1 - q x)) μ := by
    have h := hu.sub huq
    exact h.congr (Eventually.of_forall fun x => by
      change u x - u x * q x = u x * (1 - q x)
      ring)
  have hnorm := norm_integral_le_of_norm_le (f := fun x => u x * v x - u x * v x * q x)
    (htail.const_mul B) (Eventually.of_forall fun x => by
      have hq0 : 0 ≤ 1 - q x := sub_nonneg.mpr (hqb x).2
      rw [show u x * v x - u x * v x * q x = u x * v x * (1 - q x) by ring,
        Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hu0 x), abs_of_nonneg hq0]
      calc
        _ ≤ u x * B * (1 - q x) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hvb x) (hu0 x)) hq0
        _ = B * (u x * (1 - q x)) := by ring)
  rw [integral_sub huv huvq, integral_const_mul] at hnorm
  have he : (∫ x, u x * (1 - q x) ∂μ) =
      (∫ x, u x ∂μ) - ∫ x, u x * q x ∂μ := by
    rw [← integral_sub hu huq]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by ring
  simpa only [Real.norm_eq_abs, he] using hnorm

end RicciFlow.Analysis.Integration.Measure
