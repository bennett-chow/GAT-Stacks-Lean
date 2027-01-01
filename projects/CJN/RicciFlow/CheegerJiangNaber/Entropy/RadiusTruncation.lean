/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! The radius-dependent time truncation used before the good-set Fubini argument.
These are identities for an arbitrary function; they do not assert entropy
monotonicity, integrability, or a value of entropy at time zero. -/

noncomputable section
open MeasureTheory
open scoped NNReal
namespace CheegerJiangNaber

/-- Freeze a function below one quarter of the squared radius. -/
def radiusTruncatedFunction {X : Type*} (W : ℝ → X → ℝ) (r : X → ℝ≥0)
    (t : ℝ) (x : X) : ℝ := W (max t ((r x : ℝ) ^ 2 / 4)) x

theorem radiusTruncatedFunction_eq_of_floor_le {X : Type*}
    (W : ℝ → X → ℝ) (r : X → ℝ≥0) {t : ℝ} {x : X}
    (h : (r x : ℝ) ^ 2 / 4 ≤ t) : radiusTruncatedFunction W r t x = W t x := by
  simp only [radiusTruncatedFunction, max_eq_left h]

theorem radiusTruncatedFunction_eq_of_le_floor {X : Type*}
    (W : ℝ → X → ℝ) (r : X → ℝ≥0) {t : ℝ} {x : X}
    (h : t ≤ (r x : ℝ) ^ 2 / 4) :
    radiusTruncatedFunction W r t x = W ((r x : ℝ) ^ 2 / 4) x := by
  simp only [radiusTruncatedFunction, max_eq_right h]

/-- A dyadic window entirely below the radius cutoff has zero truncated difference. -/
theorem radiusTruncatedFunction_dyadic_difference_eq_zero {X : Type*}
    (W : ℝ → X → ℝ) (r : X → ℝ≥0) {s : ℝ} {x : X}
    (h : 2 * s ^ 2 ≤ (r x : ℝ) ^ 2 / 4) :
    |radiusTruncatedFunction W r (s ^ 2 / 2) x -
      radiusTruncatedFunction W r (2 * s ^ 2) x| = 0 := by
  rw [radiusTruncatedFunction_eq_of_le_floor W r (by nlinarith [sq_nonneg s]),
    radiusTruncatedFunction_eq_of_le_floor W r h, sub_self, abs_zero]

/-- A dyadic window above the radius cutoff retains the original difference. -/
theorem radiusTruncatedFunction_dyadic_difference_eq {X : Type*}
    (W : ℝ → X → ℝ) (r : X → ℝ≥0) {s : ℝ} {x : X}
    (h : (r x : ℝ) ^ 2 / 4 ≤ s ^ 2 / 2) :
    |radiusTruncatedFunction W r (s ^ 2 / 2) x -
      radiusTruncatedFunction W r (2 * s ^ 2) x| =
      |W (s ^ 2 / 2) x - W (2 * s ^ 2) x| := by
  rw [radiusTruncatedFunction_eq_of_floor_le W r h,
    radiusTruncatedFunction_eq_of_floor_le W r (by nlinarith [sq_nonneg s])]

/-- A measurable radius and a jointly measurable function give measurable
truncated spatial slices, as required before exchanging integrals. -/
theorem measurable_radiusTruncatedFunction {X : Type*} [MeasurableSpace X]
    {W : ℝ → X → ℝ} {r : X → ℝ≥0}
    (hW : Measurable (Function.uncurry W)) (hr : Measurable r) (t : ℝ) :
    Measurable (radiusTruncatedFunction W r t) := by
  have ht : Measurable (fun x => max t ((r x : ℝ) ^ 2 / 4)) :=
    measurable_const.max (((NNReal.continuous_coe.measurable.comp hr).pow_const 2).div_const 4)
  exact hW.comp (ht.prodMk measurable_id)

end CheegerJiangNaber
