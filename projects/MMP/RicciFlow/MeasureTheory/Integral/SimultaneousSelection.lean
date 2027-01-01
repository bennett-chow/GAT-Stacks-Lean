/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Simultaneous selection from two integral budgets

Two nonnegative integrable functions on a probability space have a common sublevel set of
quantitatively positive measure whenever their normalized integral budgets sum to less than one.
The selected points also satisfy an arbitrary specified almost-everywhere predicate. No separate
measurability hypothesis on that predicate is needed.

The square-root corollary includes the zero-defect case. These lemmas select points from averaged
estimates; they do not produce the estimates or the common almost-everywhere predicate.
-/

open Set Filter

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {A B : α → ℝ} {P : α → Prop}

/-- A quantitative common sublevel-set bound, retaining any specified almost-everywhere predicate.
Nonnegativity is required only almost everywhere and holds at every point of the displayed set. -/
theorem one_sub_integral_div_sub_integral_div_le_measureReal
    (hA : Integrable A μ) (hB : Integrable B μ)
    (hA0 : 0 ≤ᵐ[μ] A) (hB0 : 0 ≤ᵐ[μ] B) (hP : ∀ᵐ x ∂μ, P x)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 - (∫ x, A x ∂μ) / a - (∫ x, B x ∂μ) / b ≤
      μ.real {x | P x ∧ 0 ≤ A x ∧ A x ≤ a ∧ 0 ≤ B x ∧ B x ≤ b} := by
  have hA_bad : μ.real {x | a < A x} ≤ (∫ x, A x ∂μ) / a := by
    apply (le_div_iff₀ ha).2
    calc
      μ.real {x | a < A x} * a ≤ μ.real {x | a ≤ A x} * a :=
        mul_le_mul_of_nonneg_right
          (measureReal_mono fun x (hx : a < A x) => show a ≤ A x from hx.le) ha.le
      _ ≤ ∫ x, A x ∂μ := by
        simpa only [mul_comm] using mul_meas_ge_le_integral_of_nonneg hA0 hA a
  have hB_bad : μ.real {x | b < B x} ≤ (∫ x, B x ∂μ) / b := by
    apply (le_div_iff₀ hb).2
    calc
      μ.real {x | b < B x} * b ≤ μ.real {x | b ≤ B x} * b :=
        mul_le_mul_of_nonneg_right
          (measureReal_mono fun x (hx : b < B x) => show b ≤ B x from hx.le) hb.le
      _ ≤ ∫ x, B x ∂μ := by
        simpa only [mul_comm] using mul_meas_ge_le_integral_of_nonneg hB0 hB b
  let H : Set α := {x | A x ≤ a ∧ B x ≤ b}
  have hbad : μ.real Hᶜ ≤ (∫ x, A x ∂μ) / a + (∫ x, B x ∂μ) / b := by
    have hcompl : Hᶜ = {x | a < A x} ∪ {x | b < B x} := by
      ext x
      simp only [H, mem_compl_iff, mem_ofPred_eq, mem_union, not_and_or, not_le]
    rw [hcompl]
    exact (measureReal_union_le _ _).trans (add_le_add hA_bad hB_bad)
  have hcover := measureReal_union_le (μ := μ) H Hᶜ
  rw [union_compl_self, probReal_univ] at hcover
  have hcongr : {x | P x ∧ 0 ≤ A x ∧ A x ≤ a ∧ 0 ≤ B x ∧ B x ≤ b} =ᵐ[μ] H := by
    filter_upwards [hP, hA0, hB0] with x hp ha0 hb0
    simp only [Pi.zero_apply] at ha0 hb0
    simp [H, hp, ha0, hb0]
  rw [measureReal_congr hcongr]
  linarith

/-- Select one point satisfying both nonnegative bounds and a prescribed almost-everywhere
predicate when the sum of the normalized integral budgets is strictly below one. -/
theorem exists_nonneg_le_nonneg_le_of_integral_div_add_lt_one
    (hA : Integrable A μ) (hB : Integrable B μ)
    (hA0 : 0 ≤ᵐ[μ] A) (hB0 : 0 ≤ᵐ[μ] B) (hP : ∀ᵐ x ∂μ, P x)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hbudget : (∫ x, A x ∂μ) / a + (∫ x, B x ∂μ) / b < 1) :
    ∃ x, P x ∧ 0 ≤ A x ∧ A x ≤ a ∧ 0 ≤ B x ∧ B x ≤ b := by
  have hbound := one_sub_integral_div_sub_integral_div_le_measureReal hA hB hA0 hB0 hP ha hb
  have hpos : 0 < μ.real {x | P x ∧ 0 ≤ A x ∧ A x ≤ a ∧ 0 ≤ B x ∧ B x ≤ b} := by
    linarith
  exact nonempty_of_measureReal_ne_zero hpos.ne'

/-- A defect with integral at most `ε < 1/4` and an energy with integral at most `C` have
a common good set of measure greater than `1/4`. When `ε = 0`, the defect vanishes almost
everywhere; the proof uses this fact rather than dividing by `sqrt ε`. -/
theorem one_fourth_lt_measureReal_le_sqrt_le_four_mul
    (hA : Integrable A μ) (hB : Integrable B μ)
    (hA0 : 0 ≤ᵐ[μ] A) (hB0 : 0 ≤ᵐ[μ] B) (hP : ∀ᵐ x ∂μ, P x)
    {ε C : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 4) (hC : 0 ≤ C)
    (hAε : (∫ x, A x ∂μ) ≤ ε) (hBC : (∫ x, B x ∂μ) ≤ C) :
    1 / 4 < μ.real {x | P x ∧ 0 ≤ A x ∧ A x ≤ Real.sqrt ε ∧
      0 ≤ B x ∧ B x ≤ 4 * (C + 1)} := by
  have hb : 0 < 4 * (C + 1) := by linarith
  have hBbudget : (∫ x, B x ∂μ) / (4 * (C + 1)) < 1 / 4 := by
    apply (div_lt_iff₀ hb).2
    linarith
  rcases hε0.eq_or_lt with hzero | hpos
  · subst ε
    have hAzero : (∫ x, A x ∂μ) = 0 :=
      le_antisymm hAε (integral_nonneg_of_ae hA0)
    have hAae : A =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hA0 hA).1 hAzero
    have hbound := one_sub_integral_div_sub_integral_div_le_measureReal hA hB hA0 hB0 hP
      (a := 1) zero_lt_one hb
    have hcongr : μ.real {x | P x ∧ 0 ≤ A x ∧ A x ≤ 1 ∧
        0 ≤ B x ∧ B x ≤ 4 * (C + 1)} =
        μ.real {x | P x ∧ 0 ≤ A x ∧ A x ≤ Real.sqrt 0 ∧
          0 ≤ B x ∧ B x ≤ 4 * (C + 1)} := by
      apply measureReal_congr
      filter_upwards [hAae] with x hx
      simp only [Pi.zero_apply] at hx
      simp [hx]
    rw [hcongr, hAzero, zero_div, sub_zero] at hbound
    linarith
  · have hsqrt : 0 < Real.sqrt ε := Real.sqrt_pos.2 hpos
    have hsqrt_lt : Real.sqrt ε < 1 / 2 :=
      (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 2)).2 (by norm_num; exact hε)
    have hratio : ε / Real.sqrt ε = Real.sqrt ε := by
      apply (div_eq_iff hsqrt.ne').2
      nlinarith [Real.sq_sqrt hε0]
    have hAbudget : (∫ x, A x ∂μ) / Real.sqrt ε ≤ Real.sqrt ε := by
      exact (div_le_div_of_nonneg_right hAε hsqrt.le).trans_eq hratio
    have hbound := one_sub_integral_div_sub_integral_div_le_measureReal hA hB hA0 hB0 hP
      hsqrt hb
    linarith

/-- Select one common point with square-root defect bound, a uniform energy bound, and all
properties carried by the specified almost-everywhere predicate, including when `ε = 0`. -/
theorem exists_le_sqrt_le_four_mul
    (hA : Integrable A μ) (hB : Integrable B μ)
    (hA0 : 0 ≤ᵐ[μ] A) (hB0 : 0 ≤ᵐ[μ] B) (hP : ∀ᵐ x ∂μ, P x)
    {ε C : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 4) (hC : 0 ≤ C)
    (hAε : (∫ x, A x ∂μ) ≤ ε) (hBC : (∫ x, B x ∂μ) ≤ C) :
    ∃ x, P x ∧ 0 ≤ A x ∧ A x ≤ Real.sqrt ε ∧ 0 ≤ B x ∧ B x ≤ 4 * (C + 1) := by
  have hbound := one_fourth_lt_measureReal_le_sqrt_le_four_mul hA hB hA0 hB0 hP
    hε0 hε hC hAε hBC
  have hpos : 0 < μ.real {x | P x ∧ 0 ≤ A x ∧ A x ≤ Real.sqrt ε ∧
      0 ≤ B x ∧ B x ≤ 4 * (C + 1)} := lt_trans (by norm_num) hbound
  exact nonempty_of_measureReal_ne_zero hpos.ne'

end MeasureTheory
