import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

/-! The coefficient of the outer negative-part average in journal (3.10)
fails already for smooth strictly positive scalar functions on the flat line. -/

noncomputable section
open MeasureTheory Real
open scoped ContDiff

namespace DifferentialGeometry.CheegerNaber2015

private theorem period_one_abs_cos (m : ℕ) :
    Function.Periodic (fun x : ℝ => |cos (((4 * m + 1) * π) * x)|) 1 := by
  intro x
  dsimp only
  rw [show ((4 * (m : ℝ) + 1) * π) * (x + 1) =
      (((4 * m + 1) * π) * x + π) + ((2 * m : ℕ) : ℝ) * (2 * π) by push_cast; ring,
    cos_add_nat_mul_two_pi, cos_add_pi, abs_neg]

private theorem integral_period_one (f : ℝ → ℝ) (h : Function.Periodic f 1) (hf : Continuous f)
    (a : ℝ) (n : ℤ) : (∫ x in a..a + (n : ℝ), f x) = n * ∫ x in (0:ℝ)..1, f x := by
  have hI := h.intervalIntegral_add_zsmul_eq n a (fun u v => hf.intervalIntegrable u v)
  rw [h.intervalIntegral_add_eq a 0] at hI
  simpa only [zsmul_eq_mul, mul_one, zero_add] using hI

private theorem outer_cos_integral (m : ℕ) :
    let k := (4 * (m : ℝ) + 1) * π
    k * (∫ x in (-3 / 2 : ℝ)..3 / 2, cos (k * x)) = -2 := by
  intro k
  have hs : sin (k * (3 / 2)) = -1 := by
    rw [show k * (3 / 2) = (π / 2 + π) + ((3 * m : ℕ) : ℝ) * (2 * π) by
      dsimp only [k]; push_cast; ring, sin_add_nat_mul_two_pi, sin_add_pi, sin_pi_div_two]
  rw [intervalIntegral.mul_integral_comp_mul_left, integral_cos, hs,
    show k * (-3 / 2) = -(k * (3 / 2)) by ring, sin_neg, hs]
  norm_num

private theorem deriv_deriv_positive_cos (k : ℝ) :
    deriv (deriv (fun x : ℝ => 2 + cos (k * x))) = fun x => -(k ^ 2) * cos (k * x) := by
  have hsin (x : ℝ) := ((hasDerivAt_id x).const_mul k).sin
  have hcos (x : ℝ) := ((hasDerivAt_id x).const_mul k).cos
  have hfirst : deriv (fun x : ℝ => 2 + cos (k * x)) = fun x => -sin (k * x) * k := by
    funext x
    simpa using ((hcos x).const_add 2).deriv
  rw [hfirst]
  funext x
  convert ((hsin x).neg.mul_const k).deriv using 1 <;> simp
  ring

/-- On `B₁(0)` and `B_{3/2}(0)` in the Euclidean line, every proposed
nonnegative oscillation constant in (3.10) fails. All sections here are
strictly positive, so their classical second derivative is their full signed
Laplacian and the forcing quotient is that same second derivative. The trial
constant `2` bounds the infimum in the paper from above. -/
theorem exists_positive_smooth_violating_section_norm_mass (C : ℝ) (hC : 0 ≤ C) :
    ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ (∀ x, 0 < w x) ∧
      C * ((∫ x in (-3 / 2 : ℝ)..3 / 2, |w x - 2|) / 3) -
        2 * ((∫ x in (-3 / 2 : ℝ)..3 / 2, min 0 (deriv (deriv w) x)) / 3) <
        (∫ x in (-1 : ℝ)..1, |deriv (deriv w) x|) / 2 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (C / π)
  let k := (4 * (m : ℝ) + 1) * π
  have hk : 0 < k := by dsimp [k]; positivity
  have hCk : 3 * C < 2 * k := by
    have hh := (div_lt_iff₀ pi_pos).mp hm
    dsimp only [k]
    nlinarith only [hh, pi_pos, show 0 ≤ (m : ℝ) * π by positivity]
  let f : ℝ → ℝ := fun x => cos (k * x)
  let a : ℝ → ℝ := fun x => |f x|
  have hf : Continuous f := continuous_cos.comp (continuous_const.mul continuous_id)
  have ha : Continuous a := hf.abs
  have hp : Function.Periodic a 1 := period_one_abs_cos m
  let J := ∫ x in (0 : ℝ)..1, a x
  have hA : (∫ x in (-1 : ℝ)..1, a x) = 2 * J := by
    convert integral_period_one a hp ha (-1) 2 using 1
    norm_num
  have hB : (∫ x in (-3 / 2 : ℝ)..3 / 2, a x) = 3 * J := by
    convert integral_period_one a hp ha (-3 / 2) 3 using 1
    norm_num
  have hJ : J ≤ 1 := by
    change (∫ x in (0:ℝ)..1, a x) ≤ 1
    have hh := intervalIntegral.integral_mono_on (μ := volume) (a := (0:ℝ)) (b := 1)
      (f := a) (g := fun _ => (1:ℝ)) (by norm_num) (ha.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (fun x _ => abs_cos_le_one (k * x))
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] using hh
  let w : ℝ → ℝ := fun x => 2 + f x
  refine ⟨w, ?_, fun x => by dsimp [w, f]; linarith only [neg_one_le_cos (k * x)], ?_⟩
  · exact contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hd : deriv (deriv w) = fun x => -(k ^ 2) * f x := deriv_deriv_positive_cos k
  have hosc : (fun x => |w x - 2|) = a := by funext x; simp [w, a]
  have hmass : (fun x => |deriv (deriv w) x|) = fun x => k ^ 2 * a x := by
    funext x
    simp only [hd, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg k), a]
  have hneg (x : ℝ) : 2 * min 0 (deriv (deriv w) x) = -(k ^ 2) * (a x + f x) := by
    rw [hd]
    dsimp only [a]
    have hk2 : -(k ^ 2) ≤ 0 := neg_nonpos.mpr (sq_nonneg k)
    rcases le_total 0 (f x) with hx | hx
    · rw [abs_of_nonneg hx, min_eq_right (mul_nonpos_of_nonpos_of_nonneg hk2 hx)]
      ring
    · rw [abs_of_nonpos hx, min_eq_left (mul_nonneg_of_nonpos_of_nonpos hk2 hx)]
      ring
  have hni : 2 * (∫ x in (-3 / 2 : ℝ)..3 / 2, min 0 (deriv (deriv w) x)) =
      -(k ^ 2) * (3 * J + ∫ x in (-3 / 2 : ℝ)..3 / 2, f x) := by
    rw [← intervalIntegral.integral_const_mul, show (fun x => 2 * min 0 (deriv (deriv w) x)) = _
      from funext hneg, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (ha.intervalIntegrable _ _) (hf.intervalIntegrable _ _), hB]
  have hfi : k * (∫ x in (-3 / 2 : ℝ)..3 / 2, f x) = -2 := outer_cos_integral m
  have hfi2 := congrArg (· * k) hfi
  rw [hosc, hB, hmass, intervalIntegral.integral_const_mul, hA]
  nlinarith only [hni, hfi2, hCk, mul_le_mul_of_nonneg_left hJ hC]

end DifferentialGeometry.CheegerNaber2015
