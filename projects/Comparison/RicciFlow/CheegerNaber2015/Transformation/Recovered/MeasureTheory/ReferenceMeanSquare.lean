/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.MeanSquare

/-! One actual reference mean controls square errors on other nested regions. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal ProbabilityTheory
namespace ProbabilityTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Two domains in a common larger set share one actual reference mean up to
its original square error on the larger set. No square-integrability hypothesis,
absolute mass lower bound, or equality of the two domains is required. -/
theorem lintegral_cond_sub_reference_mean_sq_le
    {A B C : Set X} (hAC : A ⊆ C) (hBC : B ⊆ C)
    (hA0 : μ A ≠ 0) (hAfin : μ A ≠ ⊤) (hB0 : μ B ≠ 0)
    (hBfin : μ B ≠ ⊤) (hCfin : μ C ≠ ⊤)
    {DA DB : ℝ≥0∞} (hmA : μ C ≤ DA * μ A) (hmB : μ C ≤ DB * μ B)
    {f : X → ℝ} (hf : IntegrableOn f B μ) (c : ℝ) :
    (∫⁻ x, ‖f x - ∫ y, f y ∂μ[|B]‖ₑ ^ 2 ∂μ[|A]) ≤
      2 * (DA + DB) * ∫⁻ x, ‖f x - c‖ₑ ^ 2 ∂μ[|C] := by
  let : IsProbabilityMeasure μ[|A] := cond_isProbabilityMeasure_of_finite hA0 hAfin
  let : IsProbabilityMeasure μ[|B] := cond_isProbabilityMeasure_of_finite hB0 hBfin
  let m := ∫ y, f y ∂μ[|B]
  have hfb : Integrable f μ[|B] := hf.smul_measure (ENNReal.inv_ne_top.mpr hB0)
  have hmean : ‖c - m‖ₑ ^ 2 ≤ DB * ∫⁻ x, ‖f x - c‖ₑ ^ 2 ∂μ[|C] := by
    apply (enorm_sub_integral_sq_le_lintegral_enorm_sub_sq hfb c).trans
    simpa only [enorm_sub_rev] using
      lintegral_cond_le_of_mass_le hBC hB0 hBfin hCfin hmB
        (fun x => ‖f x - c‖ₑ ^ 2) le_rfl
  have hsq (t : ℝ) : ‖t‖ₑ ^ 2 = ENNReal.ofReal (t ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  have hpoint (x : X) : ‖f x - m‖ₑ ^ 2 ≤ 2 * ‖f x - c‖ₑ ^ 2 + 2 * ‖c - m‖ₑ ^ 2 := by
    have hh : (f x - m) ^ 2 ≤ 2 * (f x - c) ^ 2 + 2 * (c - m) ^ 2 := by
      nlinarith [sq_nonneg ((f x - c) - (c - m))]
    simp only [hsq]
    convert ENNReal.ofReal_le_ofReal hh using 1
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  calc
    _ ≤ ∫⁻ x, 2 * ‖f x - c‖ₑ ^ 2 + 2 * ‖c - m‖ₑ ^ 2 ∂μ[|A] :=
      lintegral_mono hpoint
    _ = 2 * (∫⁻ x, ‖f x - c‖ₑ ^ 2 ∂μ[|A]) + 2 * ‖c - m‖ₑ ^ 2 := by
      rw [lintegral_add_right (fun x => 2 * ‖f x - c‖ₑ ^ 2)
        (g := fun _ : X => 2 * ‖c - m‖ₑ ^ 2) measurable_const,
        lintegral_const_mul' _ _ (by norm_num),
        lintegral_const, measure_univ, mul_one]
    _ ≤ 2 * (DA * ∫⁻ x, ‖f x - c‖ₑ ^ 2 ∂μ[|C]) +
        2 * (DB * ∫⁻ x, ‖f x - c‖ₑ ^ 2 ∂μ[|C]) :=
      add_le_add (mul_le_mul' le_rfl
        (lintegral_cond_le_of_mass_le hAC hA0 hAfin hCfin hmA _ le_rfl))
        (mul_le_mul' le_rfl hmean)
    _ = _ := by ring1
end ProbabilityTheory
