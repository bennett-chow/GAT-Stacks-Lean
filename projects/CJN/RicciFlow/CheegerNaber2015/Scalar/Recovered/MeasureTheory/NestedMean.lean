/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.ConditionalAverage
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Comparing nested conditional means by actual mean oscillation. -/
open Set MeasureTheory
open scoped ENNReal ProbabilityTheory
namespace ProbabilityTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The change of mean between nested sets is controlled by oscillation on
the larger set and their relative mass, independently of absolute mass. -/
theorem abs_integral_cond_sub_le_mean_oscillation
    {A B : Set X} (hAB : A ⊆ B) (hA0 : μ A ≠ 0)
    (hAfin : μ A ≠ ∞) (hBfin : μ B ≠ ∞)
    {D : ℝ} (hD : 0 ≤ D) (hmass : μ B ≤ ENNReal.ofReal D * μ A)
    {f : X → ℝ} (hf : IntegrableOn f B μ) :
    |(∫ x, f x ∂μ[|A]) - ∫ x, f x ∂μ[|B]| ≤
      D * ∫ x, |f x - ∫ y, f y ∂μ[|B]| ∂μ[|B] := by
  have hB0 : μ B ≠ 0 := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hA0) (measure_mono hAB))
  let : IsProbabilityMeasure μ[|A] := cond_isProbabilityMeasure_of_finite hA0 hAfin
  let : IsProbabilityMeasure μ[|B] := cond_isProbabilityMeasure_of_finite hB0 hBfin
  have hfa : Integrable f μ[|A] := (hf.mono_set hAB).smul_measure (ENNReal.inv_ne_top.mpr hA0)
  have hfb : Integrable f μ[|B] := hf.smul_measure (ENNReal.inv_ne_top.mpr hB0)
  let m := ∫ y, f y ∂μ[|B]
  have hchange : (∫ x, f x - m ∂μ[|A]) = (∫ x, f x ∂μ[|A]) - m := by
    rw [integral_sub hfa (integrable_const m)]
    simp
  calc
    _ ≤ ∫ x, |f x - m| ∂μ[|A] := by
      rw [← hchange]
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => f x - m)
    _ ≤ D * ∫ x, |f x - m| ∂μ[|B] :=
      integral_cond_le_of_mass_le hAB hA0 hAfin hBfin hD hmass _ (fun x => abs_nonneg _)
        (hfb.sub (integrable_const m)).abs le_rfl

/-- The larger-set absolute error is controlled by the smaller-set absolute
error and mean oscillation of the original function. No differentiability of
an absolute value or exact normalization is required. -/
theorem integral_cond_abs_sub_le_small_set_error
    {A B : Set X} (hAB : A ⊆ B) (hA0 : μ A ≠ 0)
    (hAfin : μ A ≠ ∞) (hBfin : μ B ≠ ∞)
    {D : ℝ} (hD : 0 ≤ D) (hmass : μ B ≤ ENNReal.ofReal D * μ A)
    {f : X → ℝ} (hf : IntegrableOn f B μ) (c : ℝ) :
    (∫ x, |f x - c| ∂μ[|B]) ≤ (∫ x, |f x - c| ∂μ[|A]) +
      (1 + D) * ∫ x, |f x - ∫ y, f y ∂μ[|B]| ∂μ[|B] := by
  have hB0 : μ B ≠ 0 := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hA0) (measure_mono hAB))
  let : IsProbabilityMeasure μ[|A] := cond_isProbabilityMeasure_of_finite hA0 hAfin
  let : IsProbabilityMeasure μ[|B] := cond_isProbabilityMeasure_of_finite hB0 hBfin
  have hfa : Integrable f μ[|A] := (hf.mono_set hAB).smul_measure (ENNReal.inv_ne_top.mpr hA0)
  have hfb : Integrable f μ[|B] := hf.smul_measure (ENNReal.inv_ne_top.mpr hB0)
  let m := ∫ y, f y ∂μ[|B]
  let a := ∫ y, f y ∂μ[|A]
  have hd := abs_integral_cond_sub_le_mean_oscillation hAB hA0 hAfin hBfin hD hmass hf
  have ha : |a - c| ≤ ∫ x, |f x - c| ∂μ[|A] := by
    have heq : (∫ x, f x - c ∂μ[|A]) = a - c := by
      rw [integral_sub hfa (integrable_const c)]
      simp [a]
    rw [← heq]
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => f x - c)
  have hmc : |m - c| ≤ D * (∫ x, |f x - m| ∂μ[|B]) + ∫ x, |f x - c| ∂μ[|A] := by
    apply (abs_sub_le m a c).trans
    apply add_le_add ?_ ha
    simpa only [abs_sub_comm] using hd
  calc
    _ ≤ ∫ x, |f x - m| + |m - c| ∂μ[|B] := by
      apply integral_mono (hfb.sub (integrable_const c)).abs
        (((hfb.sub (integrable_const m)).abs).add (integrable_const _))
      exact fun x => abs_sub_le (f x) m c
    _ = (∫ x, |f x - m| ∂μ[|B]) + |m - c| := by
      have hi : Integrable (fun x => |f x - m|) μ[|B] :=
        (hfb.sub (integrable_const m)).abs
      rw [integral_add hi (integrable_const _)]
      simp
    _ ≤ (∫ x, |f x - m| ∂μ[|B]) +
        (D * (∫ x, |f x - m| ∂μ[|B]) + ∫ x, |f x - c| ∂μ[|A]) := add_le_add le_rfl hmc
    _ = _ := by ring
end ProbabilityTheory
