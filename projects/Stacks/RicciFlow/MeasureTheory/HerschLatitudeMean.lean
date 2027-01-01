/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The conformal maps of the sphere and the latitude mean in the round width example

Source page: `/geometric-measure-theory/round-width.html` ("Sphere width of a round space
form", Chapter 14 §6). This file checks the explicit calculations of the round example. The
topological centering argument (`#center-proof`), the sharp Poincaré inequality (`#sharp`,
`#modes`) and the degree classification (`#classification`) are not formalized here.

**The conformal maps (`#center-proof` heading, `#inversion` fold-out).** In a real inner
product space `E` (the page uses `E = ℝ³`), for a vector `b` with `‖b‖ < 1` put
`T_b(x) = b + (1 - ‖b‖²) (x + b) / ‖x + b‖²` (`conformalMap b x`). Write `d = 1 - ‖b‖²` and
`y = x + b`. For a unit vector `x` we prove `y ≠ 0`, `‖y‖² = 2⟪b, y⟫ + d`, `‖T_b(x)‖ = 1`
and `T_{-b}(T_b(x)) = x`. That `T_b` is conformal is not proved here.

**The height formula (`#mean-formula` fold-out).** For unit vectors `N` and `x`, the original
height `u = ⟪x, N⟫` and `|r| < 1` (the page takes `0 ≤ r < 1`), the denominator
`1 + r² + 2ru` is positive, the new height is
`⟪T_{rN}(x), N⟫ = ((1 + r²)u + 2r) / (1 + r² + 2ru)`, and the change of height is
`2r(1 - u²) / (1 + r² + 2ru)`, which is positive when `0 < r < 1` and `|u| < 1`.

**The mean (`#mean-formula` fold-out, `#conformal-mean` figure).** For `0 < r < 1` and
`-1 ≤ u ≤ 1` the height quotient has the partial-fraction form
`(1 + r²)/(2r) - (1 - r²)² / (2r(1 + r² + 2ru))`; we prove
`∫_{-1}^{1} du / (1 + r² + 2ru) = (1/(2r)) log((1 + r)²/(1 - r)²)` and hence
`(1/2) ∫_{-1}^{1} ((1 + r²)u + 2r)/(1 + r² + 2ru) du = m(r)` with
`m(r) = (1 + r²)/(2r) - ((1 - r²)²/(4r²)) log((1 + r)/(1 - r))` (`latitudeMean`). The widget
value is `m(1/2) = 5/4 - (9/16) log 3 ≈ 0.632`. The centre `r = 0`, where `T_0` is the
identity and the mean is `0`, is treated separately (the formula for `m` divides by `r`).
That the mean of `T_{rN}` over the unit sphere equals half this one-variable integral (area
`2π du` in a strip of heights, and the rotation symmetry giving a multiple of `N`) is not
proved here.

**Latitudes and sharpness (`#upper` and `#equality` sections, `#two-answers` fold-out,
`#two-profiles` figure).** For `a ≥ 0` the largest of the latitude areas `4πa sin²θ` is
`4πa`, attained at `θ = π/2`. For `a ≠ 0`, `-2(2/a)a = -4` (the rate `a' = -4` of the round
Ricci flow `g = a g₀`, from `a' g₀ = -2 Ric(g) = -4 g₀`), `-4π - (1/2)(6/a)(4πa) = -16π`,
which is the derivative of `4π(a₀ - 4t)`, and for the degree-two family
`-4π - 2π·2 - (1/2)(6/a)(8πa) = -32π`, the derivative of `8π(a₀ - 4t)`. In units of `4πa`
the doubled profile `2 sin²(πs)` has largest value `2`, while `sin²(3πs)`, which the page
uses on the outer thirds of the twice-run family, never exceeds `1` (only these whole-line
maxima are proved; the piecewise profile is not formalized). The curvature identities
`Ric = (2/a)g`, `R = 6/a` and the area derivative formula are not proved here; only the
scalar arithmetic is.

The centering family adapts Joseph Hersch's Lemma 1.1, as the page records.
-/

namespace RicciFlow.MeasureTheory.HerschLatitudeMean

open _root_.MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The conformal map `T_b(x) = b + (1 - ‖b‖²) (x + b) / ‖x + b‖²` of the unit sphere, for a
parameter `b` in the open unit ball (`#center-proof` on the round-width page). -/
noncomputable def conformalMap (b x : E) : E :=
  b + ((1 - ‖b‖ ^ 2) / ‖x + b‖ ^ 2) • (x + b)

/-- The mean height `m(r) = (1 + r²)/(2r) - ((1 - r²)²/(4r²)) log((1 + r)/(1 - r))` of the
image of the unit sphere under `T_{rN}`, for `0 < r < 1` (`#mean-formula`). -/
noncomputable def latitudeMean (r : ℝ) : ℝ :=
  (1 + r ^ 2) / (2 * r) - (1 - r ^ 2) ^ 2 / (4 * r ^ 2) * Real.log ((1 + r) / (1 - r))

omit [InnerProductSpace ℝ E] in
/-- For a unit vector `x` and `‖b‖ < 1`, the vector `y = x + b` is not zero, so `T_b(x)`
is defined by a genuine division. Only the norm is used, so the statement is made in any
normed additive group; the frozen form with an inner product is a special case. -/
theorem add_ne_zero_of_norm_lt {b x : E} (hx : ‖x‖ = 1)
    (hb : ‖b‖ < 1) : x + b ≠ 0 := by
  intro h
  have hxb : x = -b := eq_neg_of_add_eq_zero_left h
  rw [hxb, norm_neg] at hx
  linarith

/-- For a unit vector `x`, `y = x + b` satisfies `‖y‖² = 2⟪b, y⟫ + d` with `d = 1 - ‖b‖²`
(`#inversion`). Only `‖x‖ = 1` is used. -/
theorem norm_add_sq_eq {b x : E} (hx : ‖x‖ = 1) :
    ‖x + b‖ ^ 2 = 2 * inner ℝ b (x + b) + (1 - ‖b‖ ^ 2) := by
  rw [norm_add_sq_real, inner_add_right, real_inner_self_eq_norm_sq, real_inner_comm b x, hx]
  ring

/-- `T_b` maps the unit sphere to itself: `‖T_b(x)‖ = 1` when `‖x‖ = 1` and `‖b‖ < 1`
(`#inversion`). The identity `‖y‖² = 2⟪b, y⟫ + d` gives
`‖T_b(x)‖² = ‖b‖² + d (2⟪b, y⟫ + d)/‖y‖² = ‖b‖² + d = 1`. -/
theorem norm_conformalMap {b x : E} (hx : ‖x‖ = 1) (hb : ‖b‖ < 1) :
    ‖conformalMap b x‖ = 1 := by
  have hn : ‖x + b‖ ≠ 0 := norm_ne_zero_iff.mpr (add_ne_zero_of_norm_lt hx hb)
  have hi : inner ℝ b (x + b) = (‖x + b‖ ^ 2 - (1 - ‖b‖ ^ 2)) / 2 := by
    rw [norm_add_sq_eq hx]; ring
  have h2 : ‖conformalMap b x‖ ^ 2 = 1 := by
    rw [conformalMap, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, hi]
    field_simp
    ring
  nlinarith [norm_nonneg (conformalMap b x)]

/-- `T_{-b}` inverts `T_b` on the unit sphere: `T_{-b}(T_b(x)) = x` when `‖x‖ = 1` and
`‖b‖ < 1` (`#inversion`). Since `T_b(x) - b = d y/‖y‖²` has squared length `d²/‖y‖²`,
applying `T_{-b}` gives `-b + y = x`; here `d = 1 - ‖b‖² ≠ 0` uses `‖b‖ < 1`. -/
theorem conformalMap_neg_conformalMap {b x : E} (hx : ‖x‖ = 1) (hb : ‖b‖ < 1) :
    conformalMap (-b) (conformalMap b x) = x := by
  have hn : ‖x + b‖ ≠ 0 := norm_ne_zero_iff.mpr (add_ne_zero_of_norm_lt hx hb)
  have hd : 1 - ‖b‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg b]
  have hzb : conformalMap b x + -b = ((1 - ‖b‖ ^ 2) / ‖x + b‖ ^ 2) • (x + b) := by
    rw [conformalMap]; abel
  have hc : (1 - ‖-b‖ ^ 2) / ‖((1 - ‖b‖ ^ 2) / ‖x + b‖ ^ 2) • (x + b)‖ ^ 2 *
      ((1 - ‖b‖ ^ 2) / ‖x + b‖ ^ 2) = 1 := by
    rw [norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
  rw [show conformalMap (-b) (conformalMap b x) = -b + ((1 - ‖-b‖ ^ 2) /
      ‖conformalMap b x + -b‖ ^ 2) • (conformalMap b x + -b) from rfl, hzb, smul_smul, hc,
    one_smul]
  abel

/-- For unit vectors `N`, `x` and `|r| < 1`, the denominator `1 + r² + 2r⟪x, N⟫` equals
`‖x + rN‖²` and is positive: by Cauchy–Schwarz `|⟪x, N⟫| ≤ 1`, so it is at least
`(1 - |r|)² > 0` (`#mean-formula`). -/
theorem denom_pos {N x : E} {r : ℝ} (hN : ‖N‖ = 1) (hx : ‖x‖ = 1) (hr : |r| < 1) :
    0 < 1 + r ^ 2 + 2 * r * inner ℝ x N := by
  have hu : |inner ℝ x N| ≤ 1 := by
    have := abs_real_inner_le_norm x N
    rwa [hN, hx, one_mul] at this
  have hru : |r * inner ℝ x N| ≤ |r| := by
    rw [abs_mul]; nlinarith [abs_nonneg r, abs_nonneg (inner ℝ x N)]
  have h1 := neg_abs_le (r * inner ℝ x N)
  have h2 : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
  nlinarith [sq_pos_of_pos (sub_pos.mpr hr)]

/-- `‖x + rN‖² = 1 + r² + 2r⟪x, N⟫` for unit vectors `x`, `N`. -/
theorem norm_add_smul_sq {N x : E} {r : ℝ} (hN : ‖N‖ = 1) (hx : ‖x‖ = 1) :
    ‖x + r • N‖ ^ 2 = 1 + r ^ 2 + 2 * r * inner ℝ x N := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    hx, hN]
  ring

/-- The height formula of `#mean-formula`: for unit vectors `N`, `x`, the original height
`u = ⟪x, N⟫` and `|r| < 1`, the new height is
`⟪T_{rN}(x), N⟫ = ((1 + r²)u + 2r)/(1 + r² + 2ru)`. The bound `|r| < 1` keeps the
denominator positive (`denom_pos`). -/
theorem inner_conformalMap_smul {N x : E} {r : ℝ} (hN : ‖N‖ = 1) (hx : ‖x‖ = 1)
    (hr : |r| < 1) :
    inner ℝ (conformalMap (r • N) x) N =
      ((1 + r ^ 2) * inner ℝ x N + 2 * r) / (1 + r ^ 2 + 2 * r * inner ℝ x N) := by
  have hD := (denom_pos hN hx hr).ne'
  have hbn : ‖r • N‖ ^ 2 = r ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hN, one_pow, mul_one]
  rw [conformalMap, hbn, norm_add_smul_sq hN hx]
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hN]
  generalize inner ℝ x N = u at hD ⊢
  generalize hDd : 1 + r ^ 2 + 2 * r * u = D at hD ⊢
  field_simp
  subst hDd
  ring

/-- The change of height `⟪T_{rN}(x), N⟫ - u = 2r(1 - u²)/(1 + r² + 2ru)` for unit vectors
`N`, `x`, `u = ⟪x, N⟫` and `|r| < 1` (`#mean-formula`). -/
theorem inner_conformalMap_smul_sub {N x : E} {r : ℝ} (hN : ‖N‖ = 1) (hx : ‖x‖ = 1)
    (hr : |r| < 1) :
    inner ℝ (conformalMap (r • N) x) N - inner ℝ x N =
      2 * r * (1 - inner ℝ x N ^ 2) / (1 + r ^ 2 + 2 * r * inner ℝ x N) := by
  have hD := (denom_pos hN hx hr).ne'
  rw [inner_conformalMap_smul hN hx hr]
  generalize inner ℝ x N = u at hD ⊢
  generalize hDd : 1 + r ^ 2 + 2 * r * u = D at hD ⊢
  field_simp
  subst hDd
  ring

/-- For `0 < r < 1` the height strictly increases at every point off the poles: if
`|⟪x, N⟫| < 1` then `⟪T_{rN}(x), N⟫ - ⟪x, N⟫ > 0` (`#mean-formula`). The numerator
`2r(1 - u²)` is positive by `0 < r` and `|u| < 1`; the denominator by `denom_pos`. -/
theorem inner_conformalMap_smul_sub_pos {N x : E} {r : ℝ} (hN : ‖N‖ = 1) (hx : ‖x‖ = 1)
    (hr : 0 < r) (hr1 : r < 1) (hu : |inner ℝ x N| < 1) :
    0 < inner ℝ (conformalMap (r • N) x) N - inner ℝ x N := by
  have hra : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  rw [inner_conformalMap_smul_sub hN hx hra]
  have hu2 : inner ℝ x N ^ 2 < 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (inner ℝ x N)]
  exact div_pos (mul_pos (by linarith) (by linarith)) (denom_pos hN hx hra)

/-- The partial-fraction form of the height quotient (`#mean-formula`): for `0 < r < 1` and
`-1 ≤ u`,
`((1 + r²)u + 2r)/(1 + r² + 2ru) = (1 + r²)/(2r) - (1 - r²)²/(2r(1 + r² + 2ru))`.
The hypotheses `0 < r` and `-1 ≤ u` give `1 + r² + 2ru ≥ (1 - r)² > 0`; the upper bound
`u ≤ 1` is not needed. -/
theorem height_eq_partial_fractions {r u : ℝ} (hr : 0 < r) (hr1 : r < 1) (hu : -1 ≤ u)
    (_hu1 : u ≤ 1) :
    ((1 + r ^ 2) * u + 2 * r) / (1 + r ^ 2 + 2 * r * u) =
      (1 + r ^ 2) / (2 * r) - (1 - r ^ 2) ^ 2 / (2 * r * (1 + r ^ 2 + 2 * r * u)) := by
  have hD : 0 < 1 + r ^ 2 + 2 * r * u := by
    nlinarith [mul_le_mul_of_nonneg_left hu hr.le, sq_pos_of_pos (sub_pos.mpr hr1)]
  have hr0 : r ≠ 0 := hr.ne'
  have hD0 := hD.ne'
  generalize hDd : 1 + r ^ 2 + 2 * r * u = D at hD0 ⊢
  field_simp
  subst hDd
  ring

/-- The denominator `1 + r² + 2ru` is positive for `0 < r < 1` and `u ∈ [-1, 1]`. -/
theorem denom_pos_of_mem {r u : ℝ} (hr : 0 < r) (hr1 : r < 1) (hu : u ∈ Set.uIcc (-1 : ℝ) 1) :
    0 < 1 + r ^ 2 + 2 * r * u := by
  rw [Set.uIcc_of_le (by norm_num)] at hu
  nlinarith [mul_le_mul_of_nonneg_left hu.1 hr.le, sq_pos_of_pos (sub_pos.mpr hr1)]

/-- The function `u ↦ 1/(1 + r² + 2ru)` is integrable on `[-1, 1]` for `0 < r < 1`. -/
theorem intervalIntegrable_one_div_denom {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    IntervalIntegrable (fun u => 1 / (1 + r ^ 2 + 2 * r * u)) volume (-1) 1 := by
  apply ContinuousOn.intervalIntegrable
  exact ContinuousOn.div continuousOn_const (by fun_prop)
    (fun u hu => (denom_pos_of_mem hr hr1 hu).ne')

/-- The integral `∫_{-1}^{1} du/(1 + r² + 2ru) = (1/(2r)) log((1 + r)²/(1 - r)²)` for
`0 < r < 1` (`#mean-formula`): the antiderivative is `log(1 + r² + 2ru)/(2r)`, and the
endpoint values of `1 + r² + 2ru` are `(1 + r)²` and `(1 - r)²`. -/
theorem integral_one_div_denom {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∫ u in (-1 : ℝ)..1, 1 / (1 + r ^ 2 + 2 * r * u) =
      1 / (2 * r) * Real.log ((1 + r) ^ 2 / (1 - r) ^ 2) := by
  have hr0 : r ≠ 0 := hr.ne'
  have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun v => Real.log (1 + r ^ 2 + 2 * r * v) / (2 * r))
        (1 / (1 + r ^ 2 + 2 * r * u)) u := by
    intro u hu
    have hD := (denom_pos_of_mem hr hr1 hu).ne'
    have h1 : HasDerivAt (fun v => 1 + r ^ 2 + 2 * r * v) (2 * r) u := by
      simpa using ((hasDerivAt_id' u).const_mul (2 * r)).const_add (1 + r ^ 2)
    convert (h1.log hD).div_const (2 * r) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_one_div_denom hr hr1)]
  have hA : (1 + r) ^ 2 ≠ 0 := (pow_pos (by linarith) 2).ne'
  have hB : (1 - r) ^ 2 ≠ 0 := (pow_pos (sub_pos.mpr hr1) 2).ne'
  change Real.log (1 + r ^ 2 + 2 * r * 1) / (2 * r) -
    Real.log (1 + r ^ 2 + 2 * r * (-1)) / (2 * r) = _
  rw [show 1 + r ^ 2 + 2 * r * 1 = (1 + r) ^ 2 by ring,
    show 1 + r ^ 2 + 2 * r * (-1) = (1 - r) ^ 2 by ring, Real.log_div hA hB]
  ring

/-- The mean of the animation (`#mean-formula`): for `0 < r < 1`,
`(1/2) ∫_{-1}^{1} ((1 + r²)u + 2r)/(1 + r² + 2ru) du = m(r)`. The proof integrates the
partial-fraction form term by term and uses `integral_one_div_denom`. The identification of
this integral with the mean over the unit sphere is not proved here. -/
theorem half_integral_height {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    1 / 2 * (∫ u in (-1 : ℝ)..1, ((1 + r ^ 2) * u + 2 * r) / (1 + r ^ 2 + 2 * r * u)) =
      latitudeMean r := by
  have hcongr : Set.EqOn (fun u => ((1 + r ^ 2) * u + 2 * r) / (1 + r ^ 2 + 2 * r * u))
      (fun u => (1 + r ^ 2) / (2 * r) -
        (1 - r ^ 2) ^ 2 / (2 * r) * (1 / (1 + r ^ 2 + 2 * r * u))) (Set.uIcc (-1) 1) := by
    intro u hu
    have hu' := hu
    rw [Set.uIcc_of_le (by norm_num)] at hu'
    simp only
    rw [height_eq_partial_fractions hr hr1 hu'.1 hu'.2, div_mul_div_comm, mul_one]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub
    intervalIntegrable_const ((intervalIntegrable_one_div_denom hr hr1).const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_one_div_denom hr hr1]
  have hlog : Real.log ((1 + r) ^ 2 / (1 - r) ^ 2) = 2 * Real.log ((1 + r) / (1 - r)) := by
    rw [← div_pow, Real.log_pow]; norm_num
  rw [hlog, smul_eq_mul, latitudeMean]
  ring

/-- The widget value `m(1/2) = 5/4 - (9/16) log 3` (about `0.632`; `#conformal-mean`). -/
theorem latitudeMean_half : latitudeMean (1 / 2) = 5 / 4 - 9 / 16 * Real.log 3 := by
  rw [latitudeMean]
  norm_num

/-- The latitude areas `4πa sin²θ` (`#upper`) have largest value `4πa`, attained at the
equator `θ = π/2`, for `a ≥ 0`. -/
theorem isGreatest_latitude_area {a : ℝ} (ha : 0 ≤ a) :
    IsGreatest (Set.range fun θ : ℝ => 4 * Real.pi * a * Real.sin θ ^ 2) (4 * Real.pi * a) := by
  refine ⟨⟨Real.pi / 2, by simp⟩, ?_⟩
  rintro _ ⟨θ, rfl⟩
  have h4 : 0 ≤ 4 * Real.pi * a := mul_nonneg (by positivity) ha
  nlinarith [mul_nonneg h4 (sub_nonneg.mpr (Real.sin_sq_le_one θ))]

/-- The scale rate of the round Ricci flow (`#equality`): write `g = a g₀` with `a > 0` and
`g₀` the unit round metric, so `Ric(g) = Ric(g₀) = 2 g₀ = (2/a) g`. The equation
`∂ₜ g = a' g₀ = -2 Ric(g) = -2 (2/a) g = -4 g₀` gives `a' = -2(2/a)a = -4` for `a ≠ 0`
(only this arithmetic is proved). -/
theorem round_scale_rate {a : ℝ} (ha : a ≠ 0) : -2 * (2 / a) * a = -4 := by
  have h : 2 / a * a = 2 := div_mul_cancel₀ 2 ha
  linear_combination (-2) * h

/-- The scalar upper bound for the width derivative in the round case (`#equality`):
`-4π - (1/2)(6/a)(4πa) = -16π` for `a ≠ 0`, with `R = 6/a` and width `4πa`. -/
theorem round_derivative_bound {a : ℝ} (ha : a ≠ 0) :
    -4 * Real.pi - 1 / 2 * (6 / a) * (4 * Real.pi * a) = -16 * Real.pi := by
  have h : 6 / a * a = 6 := div_mul_cancel₀ 6 ha
  linear_combination (-2 * Real.pi) * h

/-- The equator area `4πa(t) = 4π(a₀ - 4t)` has derivative exactly `-16π` (`#equality`). -/
theorem hasDerivAt_equator_area (a₀ t : ℝ) :
    HasDerivAt (fun s : ℝ => 4 * Real.pi * (a₀ - 4 * s)) (-16 * Real.pi) t := by
  have h := (((hasDerivAt_id' t).const_mul 4).const_sub a₀).const_mul (4 * Real.pi)
  convert h using 1
  ring

/-- The degree-two family (`#two-answers`): with branch order `B = 2`, zero second
fundamental form and `R = 6/a`, the area derivative bound is
`-4π - 2π·2 - (1/2)(6/a)(8πa) = -32π` for `a ≠ 0`. -/
theorem degree_two_derivative_bound {a : ℝ} (ha : a ≠ 0) :
    -4 * Real.pi - 2 * Real.pi * 2 - 1 / 2 * (6 / a) * (8 * Real.pi * a) = -32 * Real.pi := by
  have h : 6 / a * a = 6 := div_mul_cancel₀ 6 ha
  linear_combination (-4 * Real.pi) * h

/-- The doubled equator area `8πa(t) = 8π(a₀ - 4t)` has derivative `-32π` (`#two-answers`),
twice the width derivative `-16π`. -/
theorem hasDerivAt_degree_two_area (a₀ t : ℝ) :
    HasDerivAt (fun s : ℝ => 8 * Real.pi * (a₀ - 4 * s)) (-32 * Real.pi) t := by
  have h := (((hasDerivAt_id' t).const_mul 4).const_sub a₀).const_mul (8 * Real.pi)
  convert h using 1
  ring

/-- The copper profile of `#two-profiles`, `2 sin²(πs)` in units of `4πa`, has largest
value `2`, attained at `s = 1/2`. -/
theorem isGreatest_doubled_profile :
    IsGreatest (Set.range fun s : ℝ => 2 * Real.sin (Real.pi * s) ^ 2) 2 := by
  refine ⟨⟨1 / 2, ?_⟩, ?_⟩
  · change 2 * Real.sin (Real.pi * (1 / 2)) ^ 2 = 2
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num
  · rintro _ ⟨s, rfl⟩
    nlinarith [Real.sin_sq_le_one (Real.pi * s)]

/-- On the page, the green profile of `#two-profiles` takes the values `sin²(3πs)` on its outer
thirds (that piecewise profile is not formalized here); over all real `s` this function has
largest value `1` (one unit of `4πa`), attained at `s = 1/6`. -/
theorem isGreatest_repeated_profile :
    IsGreatest (Set.range fun s : ℝ => Real.sin (3 * Real.pi * s) ^ 2) 1 := by
  refine ⟨⟨1 / 6, ?_⟩, ?_⟩
  · change Real.sin (3 * Real.pi * (1 / 6)) ^ 2 = 1
    rw [show 3 * Real.pi * (1 / 6) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num
  · rintro _ ⟨s, rfl⟩
    exact Real.sin_sq_le_one (3 * Real.pi * s)

end RicciFlow.MeasureTheory.HerschLatitudeMean
