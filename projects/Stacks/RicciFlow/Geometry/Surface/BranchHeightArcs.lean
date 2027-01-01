/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Explicit steps at an interior branch point

Source page: `minimal-submanifolds/meeks-yau/height.html` ("Where the sheets intersect").
The page studies a nonconstant weakly conformal harmonic disk near an interior branch point
of order `m - 1`, compares the heights of two sheets, and finds `2k` arcs of equality.
This file checks only the following explicit algebraic and calculus steps. The analytic
statements of the page (existence of the frame `L`, regularity of `w`, the height estimate,
the arcs) are not proved here.

* Section `#power`: on the punctured disk, `w = z (1 + σ / z ^ m) ^ (1 / m)` satisfies
  `w ^ m = z ^ m + σ` (`power_coordinate_pow`). Here `^ (1 / m)` is the principal complex
  power; the identity needs no smallness of `σ`. The page's "root near one" matters only
  for the regularity of `w`, which is not proved here.
* Section `#power`: the angular part `a θ = A cos (m θ) + B sin (m θ)` of a homogeneous
  harmonic polynomial satisfies `a'' + m ^ 2 a = 0` (`angular_part_ode`). The converse
  (every solution has this form) is not proved here.
* Fold-out `#frame`: if `‖T(B ·)‖ ≤ q` with `3 q < 1` and `x = ‖L - I‖` obeys
  `x ≤ q (1 + x)`, then `x < 1 / 2` (`frame_correction_lt_half`). This is only the scalar
  inequality; the bound `x ≤ q (1 + x)` from `L - I = T(B (L - I)) + T(B)` is not
  proved here.
* Figure `#alternative` and section `#zeros`: for complex `c` and natural `k`,
  `Re (c e ^ {i k θ}) = |c| cos (k θ + arg c)` (`re_mul_exp_eq`), and for `c ≠ 0` it vanishes
  exactly when `k θ + arg c = π / 2 + j π` for an integer `j` (`re_mul_exp_eq_zero_iff`).
  The count of `2k` zeros in one turn is not proved here.
* Fold-out `#frame`: the absolute Cauchy kernel integral
  `∫_{|z| < R} 1 / (π |z|) dz = 2 R` for `R ≥ 0`, which is `4 s` at `R = 2 s`
  (`integral_ball_inv_pi_norm`).
-/

namespace RicciFlow.Geometry.Surface.BranchHeightArcs

open _root_.MeasureTheory

/-- The power coordinate of section `#power`. For a natural number `m ≥ 1`, a nonzero
complex parameter `z` and any complex remainder `σ`, put
`w = z * (1 + σ / z ^ m) ^ (1 / m)`, with the principal complex power. Then
`w ^ m = z ^ m + σ`. The hypothesis `1 ≤ m` makes `(·) ^ (1 / m)` an `m`-th root
(`Complex.cpow_nat_inv_pow`), and `z ≠ 0` cancels `z ^ m` against `σ / z ^ m`. No
smallness of `σ` is used. -/
theorem power_coordinate_pow (m : ℕ) (hm : 1 ≤ m) (z σ : ℂ) (hz : z ≠ 0) :
    (z * (1 + σ / z ^ m) ^ ((m : ℂ)⁻¹)) ^ m = z ^ m + σ := by
  have hm0 : m ≠ 0 := by omega
  have hzm : z ^ m ≠ 0 := pow_ne_zero m hz
  rw [mul_pow, Complex.cpow_nat_inv_pow _ hm0]
  field_simp

/-- The scalar step behind `‖L - I‖ < 1 / 2` in fold-out `#frame`. Let `q` bound the
operator `T(B ·)` (on the page `q = 4 s ‖B‖`), and let `x = ‖L - I‖` satisfy
`x ≤ q * (1 + x)`, which comes from `L - I = T(B (L - I)) + T(B)`. If `3 * q < 1` then
`x < 1 / 2`: indeed `x (1 - q) ≤ q` and `q / (1 - q) < 1 / 2`. No sign condition on `q`
or `x` is needed. -/
theorem frame_correction_lt_half (q x : ℝ) (hq : 3 * q < 1) (hx : x ≤ q * (1 + x)) :
    x < 1 / 2 := by
  by_contra h
  have h' : 1 / 2 ≤ x := not_lt.mp h
  nlinarith [mul_pos (show 0 < 1 - 3 * q by linarith) (show 0 < 1 + x by linarith)]

/-- Polar form of the leading term `Re (c z ^ k)` on the circle `z = e ^ {i θ}`
(figure `#alternative`, section `#zeros`): for every complex `c`, natural `k` and real `θ`,
`Re (c e ^ {i k θ}) = |c| cos (k θ + arg c)`. It uses `c = |c| e ^ {i arg c}`; no
hypothesis on `c` or `k` is needed. -/
theorem re_mul_exp_eq (c : ℂ) (k : ℕ) (θ : ℝ) :
    (c * Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ)))).re
      = ‖c‖ * Real.cos (k * θ + Complex.arg c) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I c]
  rw [mul_assoc, ← Complex.exp_add]
  have h : (c.arg : ℂ) * Complex.I + Complex.I * ((k : ℂ) * (θ : ℂ))
      = ((k * θ + c.arg : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Zeros of the leading term on the unit circle (figure `#alternative`, section `#zeros`).
For `c ≠ 0`, natural `k` and real `θ`, `Re (c e ^ {i k θ}) = 0` exactly when
`k θ + arg c = π / 2 + j π` for some integer `j`. The hypothesis `c ≠ 0` makes the factor
`|c|` nonzero; then the zeros are those of the cosine. -/
theorem re_mul_exp_eq_zero_iff (c : ℂ) (hc : c ≠ 0) (k : ℕ) (θ : ℝ) :
    (c * Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ)))).re = 0
      ↔ ∃ j : ℤ, k * θ + Complex.arg c = Real.pi / 2 + j * Real.pi := by
  rw [re_mul_exp_eq, mul_eq_zero, Real.cos_eq_zero_iff]
  have hn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  constructor
  · rintro (h | ⟨j, hj⟩)
    · exact absurd h hn
    · exact ⟨j, by rw [hj]; ring⟩
  · rintro ⟨j, hj⟩
    exact Or.inr ⟨j, by rw [hj]; ring⟩

/-- The angular equation of section `#power`. For real `m`, `A`, `B`, the function
`a t = A cos (m t) + B sin (m t)` has derivative `a' t = m (B cos (m t) - A sin (m t))`,
and `a'` has derivative `-m ^ 2 a`; that is, `a'' + m ^ 2 a = 0` at every `θ`. -/
theorem angular_part_ode (m A B θ : ℝ) :
    HasDerivAt (fun t => A * Real.cos (m * t) + B * Real.sin (m * t))
        (m * (B * Real.cos (m * θ) - A * Real.sin (m * θ))) θ ∧
      HasDerivAt (fun t => m * (B * Real.cos (m * t) - A * Real.sin (m * t)))
        (-(m ^ 2) * (A * Real.cos (m * θ) + B * Real.sin (m * θ))) θ := by
  have hl : HasDerivAt (fun t => m * t) m θ := by
    simpa using (hasDerivAt_id θ).const_mul m
  have hc := hl.cos
  have hs := hl.sin
  constructor
  · convert (hc.const_mul A).add (hs.const_mul B) using 1
    ring
  · convert ((hc.const_mul B).sub (hs.const_mul A)).const_mul m using 1
    ring

/-- The absolute Cauchy kernel integral of fold-out `#frame`. For `R ≥ 0`,
`∫_{|z| < R} 1 / (π |z|) dz = 2 R` with respect to Lebesgue measure on `ℂ`; in polar
coordinates it is `∫₀^{2π} ∫₀^R (1 / (π r)) r dr dθ`. With `R = 2 s` this gives `4 s`. The
hypothesis `0 ≤ R` is used for the length `R - 0` of the radial interval `(0, R)`; for
`R < 0` the disk is empty. (At `z = 0` Lean's value `1 / 0 = 0` is irrelevant: a point has
measure zero.) -/
theorem integral_ball_inv_pi_norm (R : ℝ) (hR : 0 ≤ R) :
    (∫ z in Metric.ball (0 : ℂ) R, 1 / (Real.pi * ‖z‖)) = 2 * R := by
  have h1 : (∫ z in Metric.ball (0 : ℂ) R, 1 / (Real.pi * ‖z‖))
      = ∫ z : ℂ, (Set.Iio R).indicator (fun r : ℝ => 1 / (Real.pi * r)) ‖z‖ := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    congr 1
    ext z
    simp [Set.indicator]
  have h2 : (∫ y in Set.Ioi (0 : ℝ), y ^ (Module.finrank ℝ ℂ - 1) •
      (Set.Iio R).indicator (fun r : ℝ => 1 / (Real.pi * r)) y)
      = ∫ y in Set.Ioi (0 : ℝ), (Set.Iio R).indicator (fun _ : ℝ => 1 / Real.pi) y := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
    have hy' : 0 < y := hy
    by_cases hyR : y < R
    · simp [Set.indicator, hyR, Complex.finrank_real_complex]
      field_simp
    · simp [Set.indicator, hyR]
  rw [h1, integral_fun_norm_addHaar, h2, integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, setIntegral_const]
  simp only [Complex.finrank_real_complex, one_div, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    mul_eq_mul_left_iff, OfNat.ofNat_ne_zero, or_false]
  have hb : volume.real (Metric.ball (0 : ℂ) 1) = Real.pi := by
    simp [Measure.real, Complex.volume_ball]
  rw [Set.Iio_inter_Ioi, Real.volume_real_Ioo_of_le hR, sub_zero, hb]
  field_simp

end RicciFlow.Geometry.Surface.BranchHeightArcs
