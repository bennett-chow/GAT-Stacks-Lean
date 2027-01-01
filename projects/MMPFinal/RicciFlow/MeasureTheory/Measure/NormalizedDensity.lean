/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import RicciFlow.Analysis.Integration.CoefficientBudget

/-!
# Positive profile normalization and L1 stability

Nonnegative integrable profiles of positive mass define actual
probabilities, even when profiles vanish. L1 normalization is stable
with an explicit denominator. A bounded common profile preserves
closeness of actual Radon--Nikodym densities after normalization.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace MeasureTheory
/-- A nonnegative integrable profile with positive mass gives an actual probability density. -/
theorem isProbabilityMeasure_withDensity_normalized
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : Integrable f μ) (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hZ : 0 < ∫ x, f x ∂μ) :
    IsProbabilityMeasure
      (μ.withDensity (fun x => ENNReal.ofReal (f x / (∫ y, f y ∂μ)))) := by
  rw [isProbabilityMeasure_iff, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
      (hf.div_const _) (hf0.mono fun x hx => div_nonneg hx hZ.le),
    integral_div, div_self hZ.ne', ENNReal.ofReal_one]
end MeasureTheory

namespace MeasureTheory
/-- Positive integral normalization is quantitatively stable in the L1 norm. -/
theorem integral_abs_normalized_sub_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p q : Ω → ℝ}
    (hp : Integrable p μ) (hq : Integrable q μ)
    (hq0 : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hP : 0 < ∫ x, p x ∂μ) (hQ : 0 < ∫ x, q x ∂μ) :
    (∫ x, |p x / (∫ y, p y ∂μ) - q x / (∫ y, q y ∂μ)| ∂μ) ≤
      2 * (∫ x, |p x - q x| ∂μ) / (∫ x, p x ∂μ) := by
  let P := ∫ x, p x ∂μ
  let Q := ∫ x, q x ∂μ
  let ell := ∫ x, |p x - q x| ∂μ
  have hPn : P ≠ 0 := ne_of_gt hP
  have hQn : Q ≠ 0 := ne_of_gt hQ
  have ha : Integrable (fun x => |p x - q x|) μ := by
    simpa only [Pi.sub_apply] using (hp.sub hq).abs
  have hnorm : |P - Q| ≤ ell := by
    dsimp [P, Q, ell]
    rw [← integral_sub hp hq]
    exact abs_integral_le_integral_abs
  have hi : Integrable (fun x => p x / P - q x / Q) μ :=
    (hp.div_const P).sub (hq.div_const Q)
  have hb : ∀ᵐ x ∂μ, |p x / P - q x / Q| ≤
      |p x - q x| / P + q x * |1 / P - 1 / Q| := by
    filter_upwards [hq0] with x hx
    have hid : p x / P - q x / Q = (p x - q x) / P + q x * (1 / P - 1 / Q) := by
      ring
    rw [hid]
    calc
      _ ≤ |(p x - q x) / P| + |q x * (1 / P - 1 / Q)| := abs_add_le _ _
      _ = _ := by rw [abs_div, abs_of_pos hP, abs_mul, abs_of_nonneg hx]
  have hInv : Q * |1 / P - 1 / Q| = |P - Q| / P := by
    have hid : 1 / P - 1 / Q = (Q - P) / (P * Q) := by
      field_simp [hPn, hQn]
    rw [hid, abs_div, abs_of_pos (mul_pos hP hQ), abs_sub_comm Q P]
    field_simp [hPn, hQn]
    dsimp [P, Q]
    ring
  calc
    _ ≤ ∫ x, |p x - q x| / P + q x * |1 / P - 1 / Q| ∂μ :=
      integral_mono_ae hi.abs ((ha.div_const P).add (hq.mul_const _)) hb
    _ = ell / P + Q * |1 / P - 1 / Q| := by
      rw [integral_add (ha.div_const P) (hq.mul_const _),
        integral_div, integral_mul_const]
    _ = ell / P + |P - Q| / P := by rw [hInv]
    _ ≤ ell / P + ell / P := add_le_add (le_refl _) (div_le_div_of_nonneg_right hnorm hP.le)
    _ = _ := by ring
end MeasureTheory

namespace MeasureTheory
/-- A bounded common profile preserves density closeness after positive normalization. -/
theorem integral_abs_normalized_reweight_sub_le
    {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hac : μ ≪ ν)
    {F : Ω → ℝ} (hF : AEStronglyMeasurable F ν)
    {K : ℝ} (hF0 : ∀ᵐ x ∂ν, 0 ≤ F x) (hFK : ∀ᵐ x ∂ν, F x ≤ K)
    (hN : 0 < ∫ x, F x ∂μ) (hZ : 0 < ∫ x, F x ∂ν) :
    (∫ x, |F x * (μ.rnDeriv ν x).toReal / (∫ y, F y ∂μ) -
      F x / (∫ y, F y ∂ν)| ∂ν) ≤
      2 * K * (∫ x, |(μ.rnDeriv ν x).toReal - 1| ∂ν) / (∫ x, F x ∂μ) := by
  have habs : ∀ᵐ x ∂ν, |F x| ≤ K := by
    filter_upwards [hF0, hFK] with x hx hk
    simpa only [abs_of_nonneg hx] using hk
  have hiF : Integrable F ν := (integrable_const K).mono' hF
    (by simpa only [Real.norm_eq_abs] using habs)
  have hr : Integrable (fun x => (μ.rnDeriv ν x).toReal) ν :=
    Measure.integrable_toReal_rnDeriv
  have hiFr := (integrable_mul_and_integral_abs_le_of_bounded hF hr habs).1
  have hmass : (∫ x, F x * (μ.rnDeriv ν x).toReal ∂ν) = ∫ x, F x ∂μ := by
    simp_rw [mul_comm (F _)]
    exact integral_toReal_rnDeriv_mul hac
  have hp := integral_abs_normalized_sub_le hiFr hiF hF0
    (by simpa only [hmass] using hN) hZ
  have hdiff : (∫ x, |F x * (μ.rnDeriv ν x).toReal - F x| ∂ν) ≤
      K * (∫ x, |(μ.rnDeriv ν x).toReal - 1| ∂ν) := by
    have hb := (integrable_mul_and_integral_abs_le_of_bounded hF
      (hr.sub (integrable_const 1)) habs).2
    simpa only [Pi.sub_apply, mul_sub, mul_one] using hb
  rw [hmass] at hp
  exact hp.trans (by
    have hh := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdiff (by norm_num : (0 : ℝ) ≤ 2)) hN.le
    simpa only [mul_assoc] using hh)
end MeasureTheory

