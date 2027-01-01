/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! The measurable sublevel set of a small nonnegative average carries most mass. -/

noncomputable section
open Set
open scoped ENNReal NNReal
namespace MeasureTheory
variable {X : Type*} [MeasurableSpace X]

/-- An actual normalized integral bound controls both the discarded mass
and the retained sublevel mass. The observation domain must have positive
finite mass, and the threshold is positive and finite. -/
theorem measure_sublevel_of_average_le (μ : Measure X) {S : Set X}
    (hS : MeasurableSet S) (hm0 : μ S ≠ 0) (hmfin : μ S ≠ ⊤)
    {F : X → ℝ≥0∞} (hF : Measurable F) {a : ℝ≥0} (ha : 0 < a) {b : ℝ≥0∞}
    (havg : (μ S)⁻¹ * (∫⁻ x in S, F x ∂μ) ≤ (a : ℝ≥0∞) * b) :
    μ (S \ (S ∩ {x | F x ≤ (a : ℝ≥0∞)})) ≤ b * μ S ∧
    (1 - b) * μ S ≤ μ (S ∩ {x | F x ≤ (a : ℝ≥0∞)}) := by
  let G := S ∩ {x | F x ≤ (a : ℝ≥0∞)}
  have hG : MeasurableSet G := hS.inter (measurableSet_le hF measurable_const)
  have hGS : G ⊆ S := inter_subset_left
  have ha0 : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha.ne'
  have hint : (∫⁻ x in S, F x ∂μ) ≤ (a : ℝ≥0∞) * (b * μ S) := by
    have hh := mul_le_mul' (le_refl (μ S)) havg
    rw [← mul_assoc, ENNReal.mul_inv_cancel hm0 hmfin, one_mul] at hh
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hh
  have hmarkov : (a : ℝ≥0∞) * μ (S \ G) ≤ ∫⁻ x in S, F x ∂μ := by
    apply le_trans _ (mul_meas_ge_le_lintegral (μ := μ.restrict S) hF (a : ℝ≥0∞))
    apply mul_le_mul' le_rfl
    rw [Measure.restrict_apply (measurableSet_le measurable_const hF)]
    apply measure_mono
    intro x hx
    refine ⟨?_, hx.1⟩
    have hn : ¬ F x ≤ (a : ℝ≥0∞) := fun hh => hx.2 ⟨hx.1, hh⟩
    exact (lt_of_not_ge hn).le
  have hbad : μ (S \ G) ≤ b * μ S :=
    (ENNReal.mul_le_mul_iff_right ha0 ENNReal.coe_ne_top).mp (hmarkov.trans hint)
  refine ⟨hbad, ?_⟩
  rw [ENNReal.sub_mul (fun _ _ => hmfin), one_mul]
  apply tsub_le_iff_right.mpr
  have he : μ S = μ G + μ (S \ G) := by
    have hh := measure_inter_add_sdiff (μ := μ) S hG
    rw [inter_eq_right.mpr hGS] at hh
    exact hh.symm
  exact he.trans_le (add_le_add le_rfl hbad)

end MeasureTheory
