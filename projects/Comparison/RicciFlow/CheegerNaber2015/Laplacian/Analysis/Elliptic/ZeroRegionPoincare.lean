/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Removing the mean from Poincare when a function vanishes on a positive region. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace MeasureTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- An actual zero region of positive measure turns control of deviation from
any constant into control of the full L2 norm. No boundary trace is assumed. -/
theorem integral_sq_le_of_zero_on_positive_region
    {f : X → ℝ} (hf : MemLp f 2 μ) {A : Set X} (hA : MeasurableSet A)
    (hA0 : 0 < μ.real A) (hzero : EqOn f (fun _ => 0) A) (m : ℝ) :
    (∫ x, f x ^ 2 ∂μ) ≤
      2 * (1 + μ.real univ / μ.real A) * ∫ x, (f x - m) ^ 2 ∂μ := by
  have hm : MemLp (fun x => f x - m) 2 μ := hf.sub (memLp_const m)
  have hz : (∫ x in A, (f x - m) ^ 2 ∂μ) = μ.real A * m ^ 2 := by
    calc
      _ = ∫ _ in A, m ^ 2 ∂μ := by
        apply setIntegral_congr_fun hA
        intro x hx
        change (f x - m) ^ 2 = m ^ 2
        rw [hzero hx, zero_sub, neg_sq]
      _ = _ := by rw [setIntegral_const, smul_eq_mul]
  have hmb : μ.real A * m ^ 2 ≤ ∫ x, (f x - m) ^ 2 ∂μ := by
    rw [← hz]
    exact setIntegral_le_integral hm.integrable_sq (Eventually.of_forall fun x => sq_nonneg _)
  have hm2 : m ^ 2 ≤ (∫ x, (f x - m) ^ 2 ∂μ) / μ.real A :=
    (le_div_iff₀ hA0).mpr (by simpa only [mul_comm] using hmb)
  have hInt : (∫ x, f x ^ 2 ∂μ) ≤
      ∫ x, 2 * (f x - m) ^ 2 + 2 * m ^ 2 ∂μ := by
    apply integral_mono hf.integrable_sq
      ((hm.integrable_sq.const_mul 2).add (integrable_const _))
    intro x
    change f x ^ 2 ≤ 2 * (f x - m) ^ 2 + 2 * m ^ 2
    nlinarith only [sq_nonneg (f x - 2 * m)]
  rw [integral_add (hm.integrable_sq.const_mul 2) (integrable_const _),
    integral_const_mul, integral_const, smul_eq_mul] at hInt
  have hmul := mul_le_mul_of_nonneg_left hm2 (show 0 ≤ 2 * μ.real univ by positivity)
  calc
    _ ≤ 2 * (∫ x, (f x - m) ^ 2 ∂μ) + μ.real univ * (2 * m ^ 2) := hInt
    _ ≤ 2 * (∫ x, (f x - m) ^ 2 ∂μ) +
        2 * μ.real univ * ((∫ x, (f x - m) ^ 2 ∂μ) / μ.real A) := by
      nlinarith only [hmul]
    _ = _ := by ring
end MeasureTheory
