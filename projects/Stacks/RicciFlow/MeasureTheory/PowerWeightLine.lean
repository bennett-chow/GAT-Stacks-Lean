/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # A weighted line with unbounded mean curvature and a power correction

This file checks the explicit example of the lesson "Monotonicity under integral curvature
bounds" (page `/geometric-measure-theory/power-error.html`: section `#weight`, figure
`#power-weight` and the fold-out `#readings`).

Give the line `(-1, 1) × {0}` in the plane the weight `θ(x) = v(x)²`, where the profile is
`v(x) = 1 - a |x|^{3/4}`; the page takes `a = 1/2`. The weight measure is `μ = θ dx`.

* Curvature density (`#readings`). For `x ≠ 0` the profile has derivative
  `v'(x) = -(3a/4) |x|^{-1/4} sign x` (`hasDerivAt_profile`), so `|v'| = (3|a|/4) |x|^{-1/4}`
  (`abs_profileDeriv`). The weight has derivative `θ' = 2 v v'`, and when `a ≤ 1` and
  `0 < |x| < 1` (so that `v(x) > 0`) the curvature density is
  `(θ')² / θ = 4 (v')² = (9/4) a² |x|^{-1/2}` (`curvature_density`). With `H = θ'/θ` this is
  the page's formula `|H|² θ = (9/4) a² |x|^{-1/2}`. For `a ≠ 0`, `|v'|` and
  `|H| = 2|v'|/|v|` blow up at `0` (as `v → 1`), so `H` is unbounded near `0`; at `a = 0`,
  `v' ≡ 0` and `θ ≡ 1`.
* Total (`#readings`). `∫_{-1}^{1} (9/4) a² |x|^{-1/2} dx = 9 a²`
  (`integral_curvature_density`), and for `a ≥ 0` its square root is `3a`
  (`sqrt_integral_curvature_density`): this is the page's `L²(μ)` bound `K = 3a` for `H`, and
  `K = 3/2` at `a = 1/2`. The identification of this integral with `∫ |H|² dμ`, and of `H` with
  the generalized mean curvature (integration by parts on each side of `0`), is not proved here;
  see the weighted-line lesson.
* Mass ratio (`#readings`). For `t > 0` let `A(t) = μ([-t, t]) / t` (`massRatio`), where here
  `μ = θ dx` is the extension of the weight to all of `ℝ`. The page's measure lives on
  `(-1, 1)`; the two mass ratios agree for `0 < t ≤ 1` (at `a = 0`, `t = 2` the extension gives
  `2` and the page's measure gives `1`). For `x ≥ 0`,
  `θ(x) = 1 - 2a x^{3/4} + a² x^{3/2}` (`weight_eq_of_nonneg`), and
  `A(t) = 2 (1 - (8a/7) t^{3/4} + (2a²/5) t^{3/2})` (`massRatio_eq`), for every real `a`.
  Hence `A(t) → 2` as `t ↓ 0` (`tendsto_massRatio`); since `ω₁ = 2`, the density at `0` is one.
* Monotonicity (question in section `#weight`, figure `#power-weight`). For `0 < a ≤ 1` the square
  root `√A(t)` is strictly decreasing on `(0, 1]` (`strictAntiOn_sqrt_massRatio`). For
  `a = 1/2` the corrected quantity `√A(t) + (3/2) √t` (the correction
  `K t^{1 - m/p} / (p - m)` with `m = 1`, `p = 2`, `K = 3/2`) is nondecreasing on `(0, 1]`
  (`monotoneOn_corrected`). This is the conclusion of the page's theorem (`#theorem`) for this
  example; the general theorem is not proved here.

The proof of `monotoneOn_corrected` uses `u = t^{1/4}`, so that `t^{3/4} = u³`, `t^{3/2} = u⁶`
and `√t = u²`, and `A = 2 - (8/7) u³ + (1/5) u⁶ ≥ 1` on `(0, 1]`. For `0 < u ≤ w ≤ 1`,
`A(u) - A(w) ≤ (8/7)(w³ - u³) ≤ (12/7)(w² - u²)`, using `w² + w u + u² ≤ (3/2)(w + u)`, and
`√A(u) - √A(w) ≤ (A(u) - A(w)) / 2` because both roots are at least one. So the square root
drops by at most `(6/7)(w² - u²)`, which the correction `(3/2)(w² - u²)` absorbs.
-/

namespace RicciFlow.MeasureTheory.PowerWeightLine

open _root_.MeasureTheory Filter Set

/-- The profile `v(x) = 1 - a |x|^{3/4}` of the weighted line; the weight is its square. -/
noncomputable def profile (a x : ℝ) : ℝ := 1 - a * |x| ^ (3 / 4 : ℝ)

/-- The weight (multiplicity) `θ(x) = v(x)² = (1 - a |x|^{3/4})²` on the line. -/
noncomputable def weight (a x : ℝ) : ℝ := profile a x ^ 2

/-- The derivative of the profile away from `0`: `v'(x) = -(3a/4) |x|^{-1/4} sign x`. -/
noncomputable def profileDeriv (a x : ℝ) : ℝ :=
  -(3 * a / 4) * |x| ^ (-(1 / 4) : ℝ) * (SignType.sign x : ℝ)

/-- The mass ratio `A(t) = μ([-t, t]) / t` of the weight measure `μ = θ dx` on the closed
interval of radius `t` about `0`. -/
noncomputable def massRatio (a t : ℝ) : ℝ := (∫ x in (-t)..t, weight a x) / t

/-- Away from `0` the profile `v(x) = 1 - a |x|^{3/4}` is differentiable with derivative
`v'(x) = -(3a/4) |x|^{-1/4} sign x`. The hypothesis `x ≠ 0` is where `|x|` is differentiable. -/
theorem hasDerivAt_profile (a : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (profile a) (profileDeriv a x) x := by
  have h := (((hasDerivAt_abs hx).rpow_const (p := (3 / 4 : ℝ))
    (Or.inl (abs_ne_zero.mpr hx))).const_mul a).const_sub 1
  have hp : profile a = fun y => 1 - a * |y| ^ (3 / 4 : ℝ) := rfl
  rw [hp]
  convert h using 1
  rw [profileDeriv, show (3 / 4 : ℝ) - 1 = -(1 / 4) by norm_num]
  ring

/-- The size of the profile's slope: `|v'(x)| = (3|a|/4) |x|^{-1/4}` for `x ≠ 0` (there the
sign of `x` is `±1`). For `a ≠ 0` it blows up as `x → 0`; for `a = 0` it is `0`. -/
theorem abs_profileDeriv (a : ℝ) {x : ℝ} (hx : x ≠ 0) :
    |profileDeriv a x| = 3 * |a| / 4 * |x| ^ (-(1 / 4) : ℝ) := by
  have hs : |((SignType.sign x : SignType) : ℝ)| = 1 := by
    rcases hx.lt_or_gt with h | h <;> simp [h]
  rw [profileDeriv, abs_mul, abs_mul, hs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _),
    abs_neg, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
    abs_of_pos (by norm_num : (0 : ℝ) < 4), mul_one]

/-- For `a ≤ 1` and `|x| < 1` the profile is positive: `a |x|^{3/4} < 1`. -/
private lemma profile_pos {a x : ℝ} (ha : a ≤ 1) (hx1 : |x| < 1) : 0 < profile a x := by
  have hr0 : 0 ≤ |x| ^ (3 / 4 : ℝ) := Real.rpow_nonneg (abs_nonneg x) _
  have hr1 : |x| ^ (3 / 4 : ℝ) < 1 := Real.rpow_lt_one (abs_nonneg x) hx1 (by norm_num)
  rw [profile]
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) hr0]

/-- Curvature density of the weighted line. For `a ≤ 1`, `x ≠ 0` and `|x| < 1`, the weight
`θ = v²` has derivative `θ'(x) = 2 v(x) v'(x)`, and
`(θ')² / θ = 4 (v')² = (9/4) a² |x|^{-1/2}`.
The hypothesis `x ≠ 0` gives the derivative; `a ≤ 1` and `|x| < 1` give `v(x) > 0`, so the
division by `θ(x) = v(x)²` is a genuine division. With `H = θ'/θ`, the left side is `|H|² θ`. -/
theorem curvature_density {a x : ℝ} (ha : a ≤ 1) (hx0 : x ≠ 0) (hx1 : |x| < 1) :
    HasDerivAt (weight a) (2 * profile a x * profileDeriv a x) x ∧
      (2 * profile a x * profileDeriv a x) ^ 2 / weight a x =
        9 / 4 * a ^ 2 * |x| ^ (-(1 / 2) : ℝ) := by
  have hv : 0 < profile a x := profile_pos ha hx1
  refine ⟨?_, ?_⟩
  · have h := (hasDerivAt_profile a hx0).pow 2
    have hw : weight a = profile a ^ 2 := by
      funext y
      simp [weight]
    rw [hw]
    convert h using 1
    norm_num
  · have hr : (|x| ^ (-(1 / 4) : ℝ)) ^ 2 = |x| ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]
      norm_num
    have hs : ((SignType.sign x : SignType) : ℝ) ^ 2 = 1 := by
      rcases hx0.lt_or_gt with h | h <;> simp [h]
    rw [weight, profileDeriv, div_eq_iff (pow_ne_zero 2 hv.ne')]
    calc (2 * profile a x * (-(3 * a / 4) * |x| ^ (-(1 / 4) : ℝ) *
          ((SignType.sign x : SignType) : ℝ))) ^ 2
        = 9 / 4 * a ^ 2 * (|x| ^ (-(1 / 4) : ℝ)) ^ 2 *
            ((SignType.sign x : SignType) : ℝ) ^ 2 * profile a x ^ 2 := by ring
      _ = 9 / 4 * a ^ 2 * |x| ^ (-(1 / 2) : ℝ) * profile a x ^ 2 := by
        rw [hr, hs, mul_one]

/-- `∫_{-1}^{1} |x|^{-1/2} dx = 4`: each half contributes `∫_0^1 x^{-1/2} dx = 2`. -/
private lemma integral_abs_rpow_neg_half :
    (∫ x in (-1 : ℝ)..1, |x| ^ (-(1 / 2) : ℝ)) = 4 := by
  have h01 : (∫ x in (0 : ℝ)..1, |x| ^ (-(1 / 2) : ℝ)) = 2 := by
    rw [intervalIntegral.integral_congr (g := fun x : ℝ => x ^ (-(1 / 2) : ℝ))]
    · rw [integral_rpow (Or.inl (by norm_num))]
      norm_num
    · intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      simp only [abs_of_nonneg hx.1]
  have hint : IntervalIntegrable (fun x : ℝ => |x| ^ (-(1 / 2) : ℝ)) volume 0 1 := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(1 / 2))
      (by norm_num)
    rw [intervalIntegrable_iff, uIoc_of_le zero_le_one] at h ⊢
    refine h.congr_fun (fun x hx => ?_) measurableSet_Ioc
    simp only [abs_of_pos hx.1]
  have hint' : IntervalIntegrable (fun x : ℝ => |x| ^ (-(1 / 2) : ℝ)) volume (-1) 0 := by
    have h := (IntervalIntegrable.iff_comp_neg (a := 0) (b := 1)).mp hint
    simp only [abs_neg, neg_zero] at h
    exact h.symm
  have hneg : (∫ x in (-1 : ℝ)..0, |x| ^ (-(1 / 2) : ℝ)) =
      ∫ x in (0 : ℝ)..1, |x| ^ (-(1 / 2) : ℝ) := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := 1)
      (fun x : ℝ => |x| ^ (-(1 / 2) : ℝ))
    simp only [abs_neg, neg_zero] at h
    exact h.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hint' hint, hneg, h01]
  norm_num

/-- The total of the curvature density: `∫_{-1}^{1} (9/4) a² |x|^{-1/2} dx = 9 a²`, because
`∫_{-1}^{1} |x|^{-1/2} dx = 2 ∫_0^1 x^{-1/2} dx = 4`. By `curvature_density` the integrand is
`|H|² θ` at every `x` with `0 < |x| < 1` when `a ≤ 1`, so this is `∫ |H|² dμ` on `(-1, 1)`; that
identification of the two integrals is not stated in Lean. -/
theorem integral_curvature_density (a : ℝ) :
    (∫ x in (-1 : ℝ)..1, 9 / 4 * a ^ 2 * |x| ^ (-(1 / 2) : ℝ)) = 9 * a ^ 2 := by
  rw [intervalIntegral.integral_const_mul, integral_abs_rpow_neg_half]
  ring

/-- The `L²` norm of the curvature: for `a ≥ 0`, `(∫_{-1}^{1} (9/4) a² |x|^{-1/2} dx)^{1/2} = 3a`,
the constant `K = 3a` of the page (`K = 3/2` at `a = 1/2`). The sign hypothesis `0 ≤ a` is
used to take the square root of `9 a²`. -/
theorem sqrt_integral_curvature_density {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (∫ x in (-1 : ℝ)..1, 9 / 4 * a ^ 2 * |x| ^ (-(1 / 2) : ℝ)) = 3 * a := by
  rw [integral_curvature_density, show 9 * a ^ 2 = (3 * a) ^ 2 by ring,
    Real.sqrt_sq (by linarith)]

/-- Expanding the square: for `x ≥ 0`, `θ(x) = 1 - 2a x^{3/4} + a² x^{3/2}`
(using `(x^{3/4})² = x^{3/2}`, valid for `x ≥ 0`). -/
theorem weight_eq_of_nonneg (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    weight a x = 1 - 2 * a * x ^ (3 / 4 : ℝ) + a ^ 2 * x ^ (3 / 2 : ℝ) := by
  have h : (x ^ (3 / 4 : ℝ)) ^ 2 = x ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  rw [weight, profile, abs_of_nonneg hx]
  linear_combination a ^ 2 * h

/-- The weight is even. -/
private lemma weight_neg (a x : ℝ) : weight a (-x) = weight a x := by
  simp only [weight, profile, abs_neg]

/-- The weight is continuous (the exponent `3/4` is nonnegative). -/
private lemma continuous_weight (a : ℝ) : Continuous (weight a) := by
  have h : Continuous (profile a) :=
    continuous_const.sub (continuous_const.mul
      (continuous_abs.rpow_const fun _ => Or.inr (by norm_num)))
  exact h.pow 2

/-- The closed form of the mass ratio: for `t > 0` and every real `a`,
`A(t) = μ([-t, t]) / t = 2 (1 - (8a/7) t^{3/4} + (2a²/5) t^{3/2})`, with `μ = θ dx` the
extension of the weight to `ℝ`. It is the page's mass ratio (measure on `(-1, 1)`) only for
`0 < t ≤ 1`. The weight is even, so
`μ([-t, t]) = 2 ∫_0^t θ`, and `∫_0^t x^r dx = t^{r+1} / (r + 1)` for `r = 3/4, 3/2`. -/
theorem massRatio_eq (a : ℝ) {t : ℝ} (ht : 0 < t) :
    massRatio a t =
      2 * (1 - 8 * a / 7 * t ^ (3 / 4 : ℝ) + 2 * a ^ 2 / 5 * t ^ (3 / 2 : ℝ)) := by
  have hc := continuous_weight a
  have heven : (∫ x in (-t)..t, weight a x) = 2 * ∫ x in (0 : ℝ)..t, weight a x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
    have hn : (∫ x in (-t)..0, weight a x) = ∫ x in (0 : ℝ)..t, weight a x := by
      have h := intervalIntegral.integral_comp_neg (a := 0) (b := t) (weight a)
      simp only [weight_neg, neg_zero] at h
      exact h.symm
    rw [hn]
    ring
  have hpoly : (∫ x in (0 : ℝ)..t, weight a x) =
      ∫ x in (0 : ℝ)..t, (1 - 2 * a * x ^ (3 / 4 : ℝ) + a ^ 2 * x ^ (3 / 2 : ℝ)) := by
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [uIcc_of_le ht.le] at hx
    exact weight_eq_of_nonneg a hx.1
  have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 t := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun x : ℝ => 2 * a * x ^ (3 / 4 : ℝ)) volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  have h3 : IntervalIntegrable (fun x : ℝ => a ^ 2 * x ^ (3 / 2 : ℝ)) volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  have e1 : t ^ ((3 / 4 : ℝ) + 1) = t ^ (3 / 4 : ℝ) * t := by
    rw [Real.rpow_add ht, Real.rpow_one]
  have e2 : t ^ ((3 / 2 : ℝ) + 1) = t ^ (3 / 2 : ℝ) * t := by
    rw [Real.rpow_add ht, Real.rpow_one]
  have z1 : (0 : ℝ) ^ ((3 / 4 : ℝ) + 1) = 0 := Real.zero_rpow (by norm_num)
  have z2 : (0 : ℝ) ^ ((3 / 2 : ℝ) + 1) = 0 := Real.zero_rpow (by norm_num)
  rw [massRatio, heven, hpoly, intervalIntegral.integral_add (h1.sub h2) h3,
    intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
    integral_rpow (Or.inl (by norm_num)), intervalIntegral.integral_const, smul_eq_mul,
    e1, e2, z1, z2]
  field_simp
  ring

/-- Density one at the centre: `A(t) → 2` as `t ↓ 0`, for every real `a`. Since `ω₁ = 2`, the
density `Θ¹(μ, 0) = lim A(t) / ω₁` equals one. Uses the closed form `massRatio_eq` and the
continuity of `t ↦ t^{3/4}` and `t ↦ t^{3/2}` at `0` (positive exponents). -/
theorem tendsto_massRatio (a : ℝ) :
    Filter.Tendsto (massRatio a) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
  have h1 := Real.continuousAt_rpow_const 0 (3 / 4) (Or.inr (by norm_num))
  have h2 := Real.continuousAt_rpow_const 0 (3 / 2) (Or.inr (by norm_num))
  have hg : ContinuousAt (fun t : ℝ =>
      2 * (1 - 8 * a / 7 * t ^ (3 / 4 : ℝ) + 2 * a ^ 2 / 5 * t ^ (3 / 2 : ℝ))) 0 :=
    continuousAt_const.mul ((continuousAt_const.sub (continuousAt_const.mul h1)).add
      (continuousAt_const.mul h2))
  have hval : (2 : ℝ) =
      2 * (1 - 8 * a / 7 * (0 : ℝ) ^ (3 / 4 : ℝ) + 2 * a ^ 2 / 5 * (0 : ℝ) ^ (3 / 2 : ℝ)) := by
    rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    ring
  rw [hval]
  refine Tendsto.congr' ?_ (hg.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (massRatio_eq a ht).symm

/-- Without a correction the root of the mass ratio is strictly decreasing: for `0 < a ≤ 1`,
`t ↦ √A(t)` is strictly antitone on `(0, 1]`. With `s = t^{3/4} ∈ (0, 1]`,
`A = 2 (1 - (8a/7) s + (2a²/5) s²)` is positive (as a quadratic in `a s` it has negative
discriminant), and for `s < s' ≤ 1`,
`A(s) - A(s') = 2 (s' - s) (8a/7 - (2a²/5)(s + s')) > 0` because `(2a²/5)(s + s') ≤ 4a/5 < 8a/7`;
this is where `0 < a ≤ 1` is used. -/
theorem strictAntiOn_sqrt_massRatio {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    StrictAntiOn (fun t => Real.sqrt (massRatio a t)) (Set.Ioc 0 1) := by
  intro t ht u hu htu
  have e : ∀ {r : ℝ}, 0 < r → r ^ (3 / 2 : ℝ) = (r ^ (3 / 4 : ℝ)) ^ 2 := by
    intro r hr
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    norm_num
  have hss : t ^ (3 / 4 : ℝ) < u ^ (3 / 4 : ℝ) := Real.rpow_lt_rpow ht.1.le htu (by norm_num)
  have hs0 : 0 ≤ t ^ (3 / 4 : ℝ) := Real.rpow_nonneg ht.1.le _
  have hs1 : u ^ (3 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hu.1.le hu.2 (by norm_num)
  simp only
  rw [massRatio_eq a ht.1, massRatio_eq a hu.1, e ht.1, e hu.1]
  generalize t ^ (3 / 4 : ℝ) = s at hss hs0 hs1 ⊢
  generalize u ^ (3 / 4 : ℝ) = s' at hss hs0 hs1 ⊢
  have hk : 0 < 8 * a / 7 - 2 * a ^ 2 / 5 * (s + s') := by
    nlinarith [mul_nonneg (mul_nonneg ha0.le (sub_nonneg.mpr ha1)) (by linarith : 0 ≤ s + s'),
      mul_nonneg ha0.le (by linarith : 0 ≤ 2 - s - s')]
  apply Real.sqrt_lt_sqrt
  · nlinarith [sq_nonneg (a * s' - 10 / 7)]
  · nlinarith [mul_pos (sub_pos.mpr hss) hk]

/-- The power correction makes the ratio monotone. For the page's weight (`a = 1/2`), the
corrected quantity `√A(t) + (3/2) √t` is nondecreasing on `(0, 1]`. Here `3/2 = K/(p - m)` with
`K = 3a = 3/2`, `m = 1`, `p = 2`, and `√t = t^{1 - m/p}`. The proof (see the module docstring)
substitutes `u = t^{1/4}` and uses `A ≥ 1` on `(0, 1]`; it shows the root drops by at most
`(6/7)(√t' - √t)` between `t ≤ t'`. -/
theorem monotoneOn_corrected :
    MonotoneOn (fun t => Real.sqrt (massRatio (1 / 2) t) + 3 / 2 * Real.sqrt t)
      (Set.Ioc 0 1) := by
  have hsub : ∀ {r : ℝ}, 0 < r →
      massRatio (1 / 2) r = 2 - 8 / 7 * (r ^ (1 / 4 : ℝ)) ^ 3 + 1 / 5 * (r ^ (1 / 4 : ℝ)) ^ 6 ∧
        Real.sqrt r = (r ^ (1 / 4 : ℝ)) ^ 2 := by
    intro r hr
    have e3 : r ^ (3 / 4 : ℝ) = (r ^ (1 / 4 : ℝ)) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
      norm_num
    have e6 : r ^ (3 / 2 : ℝ) = (r ^ (1 / 4 : ℝ)) ^ 6 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
      norm_num
    refine ⟨?_, ?_⟩
    · rw [massRatio_eq _ hr, e3, e6]
      ring
    · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
      norm_num
  intro t ht t' ht' htt'
  have hu0 : 0 < t ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos ht.1 _
  have huw : t ^ (1 / 4 : ℝ) ≤ t' ^ (1 / 4 : ℝ) := Real.rpow_le_rpow ht.1.le htt' (by norm_num)
  have hw1 : t' ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one ht'.1.le ht'.2 (by norm_num)
  simp only
  rw [(hsub ht.1).1, (hsub ht.1).2, (hsub ht'.1).1, (hsub ht'.1).2]
  generalize t ^ (1 / 4 : ℝ) = u at hu0 huw hw1 ⊢
  generalize t' ^ (1 / 4 : ℝ) = w at hu0 huw hw1 ⊢
  have hA : ∀ {y : ℝ}, 0 ≤ y → y ≤ 1 → 1 ≤ 2 - 8 / 7 * y ^ 3 + 1 / 5 * y ^ 6 := by
    intro y hy0 hy1
    have h3 : y ^ 3 ≤ 1 := pow_le_one₀ hy0 hy1
    have h30 : 0 ≤ y ^ 3 := pow_nonneg hy0 3
    nlinarith [mul_nonneg (sub_nonneg.mpr h3) (by linarith : 0 ≤ 1 - y ^ 3 / 5)]
  have hX := hA hu0.le (huw.trans hw1)
  have hY := hA (hu0.le.trans huw) hw1
  have hq : w ^ 2 + w * u + u ^ 2 ≤ 3 / 2 * (w + u) := by
    nlinarith [mul_le_mul_of_nonneg_left hw1 (hu0.le.trans huw),
      mul_le_mul_of_nonneg_left (huw.trans hw1) hu0.le,
      mul_le_mul_of_nonneg_right hw1 hu0.le]
  have h6 : u ^ 6 ≤ w ^ 6 := pow_le_pow_left₀ hu0.le huw 6
  have hdiff : (2 - 8 / 7 * u ^ 3 + 1 / 5 * u ^ 6) - (2 - 8 / 7 * w ^ 3 + 1 / 5 * w ^ 6) ≤
      12 / 7 * (w ^ 2 - u ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr huw)]
  have hsq : u ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hu0.le huw 2
  generalize hp : Real.sqrt (2 - 8 / 7 * u ^ 3 + 1 / 5 * u ^ 6) = p
  generalize hq' : Real.sqrt (2 - 8 / 7 * w ^ 3 + 1 / 5 * w ^ 6) = q
  have hp2 : p ^ 2 = 2 - 8 / 7 * u ^ 3 + 1 / 5 * u ^ 6 := by
    rw [← hp, Real.sq_sqrt (by linarith)]
  have hq2 : q ^ 2 = 2 - 8 / 7 * w ^ 3 + 1 / 5 * w ^ 6 := by
    rw [← hq', Real.sq_sqrt (by linarith)]
  have hp0 : 0 ≤ p := hp ▸ Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := hq' ▸ Real.sqrt_nonneg _
  have hp1 : 1 ≤ p := by nlinarith
  have hq1 : 1 ≤ q := by nlinarith
  have hroot : p - q ≤ 6 / 7 * (w ^ 2 - u ^ 2) := by
    rcases le_or_gt p q with h | h
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ p + q)
        (sub_nonneg.mpr h.le)]
  linarith

end RicciFlow.MeasureTheory.PowerWeightLine
