/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.CrossingPowers
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # A majorant independent of the regularization

In one coordinate let the squared section norm be a smooth positive
factor times the squared coordinate norm. Bound the factor above and
away from zero. We allow the bounds to vary with the coordinate.
-/

open Filter

namespace Real

/-- Negative exponents use the lower bound for the argument, positive
ones its upper bound. Only the negative part costs a singular power. -/
theorem section_power_le {m M r s : ℝ} (hm : 0 < m) (hr : 0 < r)
    (lo : m * r ^ 2 ≤ s) (hi : s ≤ M) (e : ℝ) :
    s ^ e ≤ max (m ^ e) (M ^ e) * r ^ (2 * min e 0) := by
  have pos : 0 < m * r ^ 2 := by positivity
  rcases le_total e 0 with he | he
  · rw [min_eq_left he, rpow_mul hr.le, rpow_two]
    refine (rpow_le_rpow_of_nonpos pos lo he).trans ?_
    rw [mul_rpow hm.le (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg (sq_nonneg _) _)
  · rw [min_eq_right he, mul_zero, rpow_zero, mul_one]
    exact (rpow_le_rpow (pos.le.trans lo) hi he).trans (le_max_right _ _)

/-- Local bounds for a squared Hermitian norm with an additive
regularization. The bounds also cover the limiting factor. -/
theorem section_regularization {m M w r δ : ℝ} (hm : 0 < m)
    (hw : m ≤ w) (hW : w ≤ M) (hr : r ∈ Set.Ioc (0 : ℝ) 1)
    (hd : δ ∈ Set.Icc (0 : ℝ) 1) :
    m * r ^ 2 ≤ w * r ^ 2 + δ ∧ w * r ^ 2 + δ ≤ M + 1 := by
  have hr' : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
  exact ⟨(mul_le_mul_of_nonneg_right hw (sq_nonneg r)).trans (le_add_of_nonneg_right hd.1),
    add_le_add ((mul_le_of_le_one_right (hm.le.trans hw) hr').trans hW) hd.2⟩

end Real

namespace MeasureTheory

variable {ι : Type*} [Fintype ι]

/-- One integrable majorant works for all the smoothed densities
raised to the chosen power. No measurability is needed for the
pointwise factors in this comparison. -/
theorem exists_crossing_envelope {a m M : ι → ℝ} {A p : ℝ}
    (hm : ∀ i, 0 < m i) (hA : 0 ≤ A)
    (hp : 0 < p) (ha : ∀ i, -1 < a i * p) :
    ∃ g : (ι → ℂ) → ℝ, Integrable g (polydiskArea ι) ∧
      ∀ᵐ z ∂polydiskArea ι, ∀ (s : ι → ℝ) (f : ℝ),
        (∀ i, m i * ‖z i‖ ^ 2 ≤ s i ∧ s i ≤ M i) →
        0 ≤ f → f ≤ A * ∏ i, (s i) ^ a i → f ^ p ≤ g z := by
  let B := fun i => max (m i ^ (a i * p)) (M i ^ (a i * p))
  have int := integrable_crossing_power
    (a := fun i => min (a i * p) 0) (fun i => lt_min (ha i) neg_one_lt_zero)
  refine ⟨_, int.const_mul (A ^ p * ∏ i, B i), ?_⟩
  filter_upwards [ae_polydisk_area (ι := ι)] with z hz
  intro s f hs hf h
  have pos (i) : 0 ≤ s i := (mul_nonneg (hm i).le (sq_nonneg _)).trans (hs i).1
  refine (Real.rpow_le_rpow hf h hp.le).trans ?_
  have pow (i) : 0 ≤ s i ^ a i := Real.rpow_nonneg (pos i) _
  rw [Real.mul_rpow hA (Finset.prod_nonneg fun i _ => pow i),
    ← Real.finsetProd_rpow _ _ (fun i _ => pow i), mul_assoc, ← Finset.prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hA _)
  refine Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (pow i) _) fun i _ => ?_
  rw [← Real.rpow_mul (pos i)]
  exact Real.section_power_le (hm i) (hz i).1 (hs i).1 (hs i).2 _

end MeasureTheory
