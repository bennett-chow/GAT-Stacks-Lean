/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Integral.SqrtProduct
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Measurable-set pairing from an actual exponential weighted energy -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace RicciFlow.Analysis.Parabolic
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- An actual exponential weighted square integral controls the pairing over a
measurable target set on which the exponent has a lower bound. No sign of the
solution or continuity of the set is required. -/
theorem abs_setIntegral_le_exp_mul_sqrt_energy
    {u ψ : X → ℝ} {B : Set X} (hB : MeasurableSet B) {d E : ℝ}
    (hu : AEStronglyMeasurable u μ)
    (hi : Integrable (fun x => Real.exp (2 * ψ x) * u x ^ 2) μ)
    (hψ : ∀ x ∈ B, d ≤ ψ x)
    (hE : (∫ x, Real.exp (2 * ψ x) * u x ^ 2 ∂μ) ≤ E) :
    |∫ x in B, u x ∂μ| ≤ Real.exp (-d) * Real.sqrt (μ.real B) * Real.sqrt E := by
  have hb0 : ∀ x, 0 ≤ Real.exp (2 * ψ x) * u x ^ 2 :=
    fun x => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hcs := Integration.Integral.integrable_and_abs_integral_le_of_sq_le_mul
    (μ := μ.restrict B) (a := fun _ => (1 : ℝ))
    (b := fun x => Real.exp (2 * ψ x) * u x ^ 2)
    (c := fun x => Real.exp d * u x) (integrable_const 1) hi.integrableOn
    (Eventually.of_forall fun _ => zero_le_one) (Eventually.of_forall hb0)
    (hu.restrict.const_mul (Real.exp d)) (by
      filter_upwards [ae_restrict_mem hB] with x hx
      have he : Real.exp d ^ 2 ≤ Real.exp (2 * ψ x) := by
        rw [pow_two, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [hψ x hx])
      change (Real.exp d * u x) ^ 2 ≤ 1 * (Real.exp (2 * ψ x) * u x ^ 2)
      simpa only [mul_pow, one_mul] using mul_le_mul_of_nonneg_right he (sq_nonneg (u x)))
  have hsub : (∫ x in B, Real.exp (2 * ψ x) * u x ^ 2 ∂μ) ≤ E :=
    (integral_mono_measure Measure.restrict_le_self (Eventually.of_forall hb0) hi).trans hE
  have hc : Real.exp d * |∫ x in B, u x ∂μ| ≤
      Real.sqrt (μ.real B) * Real.sqrt E := by
    have hh := (hcs.2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsub)
      (Real.sqrt_nonneg _)))
    simpa only [integral_const_mul, abs_mul, abs_of_pos (Real.exp_pos d),
      integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ] using hh
  calc
    _ = Real.exp (-d) * (Real.exp d * |∫ x in B, u x ∂μ|) := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-d) * (Real.sqrt (μ.real B) * Real.sqrt E) :=
      mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
    _ = _ := by ring

end RicciFlow.Analysis.Parabolic
