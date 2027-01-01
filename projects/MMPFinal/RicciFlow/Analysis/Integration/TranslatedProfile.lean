/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Translation and dilation of one-dimensional profiles

Tonelli gives the spatial mass of an integrated nonnegative translate.
Dilation preserves mass and scales the L1 second derivative by R^-2.
The longitudinal second derivative integrates exactly to boundary values.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace GaussianCalculus

/-- A nonnegative translated profile has integrated spatial mass
equal to interval length times mass. -/
theorem lintegral_integrated_translate
    {a : ℝ → ℝ} (ha : Continuous a) (han : ∀ x, 0 ≤ a x)
    {L : ℝ} (hL : 0 ≤ L) :
    (∫⁻ x : ℝ, ENNReal.ofReal (∫ s in (0 : ℝ)..L, a (x - s))) =
      ENNReal.ofReal L * ∫⁻ x : ℝ, ENNReal.ofReal (a x) := by
  have hpoint (x : ℝ) : ENNReal.ofReal (∫ s in (0 : ℝ)..L, a (x - s)) =
      ∫⁻ s in Set.Ioc 0 L, ENNReal.ofReal (a (x - s)) := by
    rw [intervalIntegral.integral_of_le hL]
    exact ofReal_integral_eq_lintegral_ofReal
      (((ha.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 L).1)
      (Filter.Eventually.of_forall (fun s => han (x - s)))
  have hj : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (a (p.1 - p.2))) :=
    (ha.comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal
  simp_rw [hpoint]
  rw [lintegral_lintegral_swap hj.aemeasurable]
  simp_rw [lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (a x))]
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ]
  simp only [Set.univ_inter, Real.volume_Ioc, sub_zero, mul_comm]
end GaussianCalculus
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace GaussianCalculus

/-- The one-dimensional density dilation preserving mass for positive scale. -/
def rescaledDensity (b : ℝ → ℝ) (R x : ℝ) : ℝ := b (x / R) / R

/-- Dilation preserves smoothness. -/
theorem contDiff_rescaledDensity {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (R : ℝ) :
    ContDiff ℝ ∞ (rescaledDensity b R) := by
  unfold rescaledDensity
  fun_prop

/-- A nonnegative profile remains nonnegative under nonnegative dilation. -/
theorem rescaledDensity_nonneg {b : ℝ → ℝ} (hb : ∀ x, 0 ≤ b x)
    {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : 0 ≤ rescaledDensity b R x :=
  div_nonneg (hb _) hR

/-- Positive dilation preserves the real profile integral. -/
theorem integral_rescaledDensity (b : ℝ → ℝ) {R : ℝ} (hR : 0 < R) :
    (∫ x, rescaledDensity b R x) = ∫ x, b x := by
  unfold rescaledDensity
  rw [integral_div, Measure.integral_comp_div, abs_of_pos hR, smul_eq_mul]
  exact mul_div_cancel_left₀ _ (ne_of_gt hR)

/-- The first derivative of a dilated profile. -/
theorem deriv_rescaledDensity {b : ℝ → ℝ} (hb : Differentiable ℝ b) (R x : ℝ) :
    deriv (rescaledDensity b R) x = deriv b (x / R) / R ^ 2 := by
  have hi : HasDerivAt (fun y : ℝ => y / R) (1 / R) x :=
    (hasDerivAt_id x).div_const R
  have hd := ((hb (x / R)).hasDerivAt.comp x hi).div_const R
  change HasDerivAt (rescaledDensity b R)
    ((deriv b (x / R) * (1 / R)) / R) x at hd
  rw [hd.deriv]
  ring

/-- The second derivative carries the cubic dilation denominator. -/
theorem deriv_twice_rescaledDensity {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (R x : ℝ) :
    deriv (deriv (rescaledDensity b R)) x = deriv (deriv b) (x / R) / R ^ 3 := by
  have heq : deriv (rescaledDensity b R) = fun x => deriv b (x / R) / R ^ 2 := by
    funext y
    exact deriv_rescaledDensity (hb.differentiable (by simp)) R y
  rw [heq]
  have hi : HasDerivAt (fun y : ℝ => y / R) (1 / R) x :=
    (hasDerivAt_id x).div_const R
  have hd := ((((contDiff_infty_iff_deriv.mp hb).2.differentiable (by simp))
    (x / R)).hasDerivAt.comp x hi).div_const (R ^ 2)
  change HasDerivAt (fun y => deriv b (y / R) / R ^ 2)
    (deriv (deriv b) (x / R) * (1 / R) / R ^ 2) x at hd
  rw [hd.deriv]
  ring

/-- The L1 size of the second derivative scales by the inverse square. -/
theorem integral_abs_secondDerivative_rescaledDensity
    {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) {R : ℝ} (hR : 0 < R) :
    (∫ x, |deriv (deriv (rescaledDensity b R)) x|) =
      (∫ x, |deriv (deriv b) x|) / R ^ 2 := by
  simp_rw [deriv_twice_rescaledDensity hb R, abs_div, abs_of_pos (pow_pos hR 3)]
  rw [integral_div, Measure.integral_comp_div (fun x => |deriv (deriv b) x|),
    abs_of_pos hR, smul_eq_mul]
  field_simp
end GaussianCalculus
noncomputable section
namespace GaussianCalculus
/-- Positive dilation preserves compact support. -/
theorem hasCompactSupport_rescaledDensity
    {b : ℝ → ℝ} (hb : HasCompactSupport b) {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (rescaledDensity b R) := by
  have hcomp : HasCompactSupport (fun x => b (x / R)) := by
    simpa only [Function.comp_def, Homeomorph.smul_apply, Units.smul_def,
      Units.val_inv_eq_inv_val, Units.val_mk0, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      hb.comp_homeomorph (Homeomorph.smul (Units.mk0 R (ne_of_gt hR))⁻¹)
  apply hcomp.mono
  intro x hx
  change rescaledDensity b R x ≠ 0 at hx
  change b (x / R) ≠ 0
  intro hz
  exact hx (by simp only [rescaledDensity, hz, zero_div])
end GaussianCalculus
noncomputable section
open MeasureTheory
namespace GaussianCalculus
/-- Longitudinal integration of a translated second derivative leaves two boundary terms. -/
theorem integral_translated_secondDerivative
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (L x : ℝ) :
    (∫ s in (0 : ℝ)..L, deriv (deriv a) (x - s)) =
      deriv a x - deriv a (x - L) := by
  rw [intervalIntegral.integral_comp_sub_left]
  simp only [sub_zero]
  have ha' := (contDiff_infty_iff_deriv.mp ha).2
  exact intervalIntegral.integral_deriv_eq_sub
    (fun u _ => ha'.differentiable (by simp) u)
    ((ha'.continuous_deriv (by simp)).intervalIntegrable _ _)
end GaussianCalculus

