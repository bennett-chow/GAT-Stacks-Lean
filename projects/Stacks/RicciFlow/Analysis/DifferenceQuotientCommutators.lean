/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Difference quotients and cutoff commutators in one spatial variable

Source: `foundations/parabolic-systems/difference-quotients.html` (sections `differentiate`,
`segments`, `cutoff`, `limit`). To gain a spatial derivative for a solution of
`u_t = a u_yy + b`, one applies the forward difference quotient
`δ_h g (x) = (g (x + h) - g x) / h` to the equation, localizes with a cutoff `χ`, and lets
`h → 0`. This file records the exact one-variable identities used there (the direction `e` is
the unit vector `1` of `ℝ`).

* `mul_shift_sub`, `diffQuot_mul`: the shifted product rule
  `δ_h (a U) = a · δ_h U + δ_h a · U(· + h)`. The last factor is evaluated at the shifted point.
* `hasDerivAt_diffQuot_time`: if `u_t = a U + b` at `x` and at `x + h`, then
  `∂_t (δ_h u) = a · δ_h U + δ_h a · U(· + h) + δ_h b` at `x`. With `U = u_yy` this is the
  equation for `v_h = δ_h u`.
* `diffQuot_eq_integral`, `abs_diffQuot_le`: `δ_h a (x) = ∫₀¹ a' (x + s h) ds`, and
  `|δ_h a (x)| ≤ M` when `|a'| ≤ M` on the segment from `x` to `x + h`.
* `cutoff_commutator`:
  `∂_t (χ f) - a ∂_yy (χ f) = χ (f_t - a f_yy) + χ_t f - 2 a χ_y f_y - a χ_yy f`.
* `tendsto_diffQuot`: `δ_h g (x) → g' (x)` as `h → 0`, `h ≠ 0`.

The estimates for `v_h` that the page builds from these identities are not proved here.
-/

namespace RicciFlow.Analysis.DifferenceQuotient

/-- The forward difference quotient `δ_h g (x) = (g (x + h) - g x) / h` of `g : ℝ → ℝ` in the
direction `+1` with step `h`. For `h = 0` Lean's convention `r / 0 = 0` gives the value `0`;
the identities below hold for every `h` unless a hypothesis `h ≠ 0` is stated. -/
noncomputable def diffQuot (h : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ := (g (x + h) - g x) / h

/-- The shifted product rule before division by `h`: for any functions `a, U : ℝ → ℝ`,
`(aU)(x + h) - (aU)(x) = a(x) (U(x + h) - U(x)) + (a(x + h) - a(x)) U(x + h)`.
In the source `U = D²u`; no hypothesis on `a` or `U` is needed. -/
theorem mul_shift_sub (a U : ℝ → ℝ) (x h : ℝ) :
    a (x + h) * U (x + h) - a x * U x =
      a x * (U (x + h) - U x) + (a (x + h) - a x) * U (x + h) := by
  ring

/-- The shifted product rule for difference quotients:
`δ_h (aU)(x) = a(x) δ_h U(x) + δ_h a(x) U(x + h)` for all `a, U : ℝ → ℝ` and every `h`
(both sides are `0` when `h = 0`). The second factor `U` is shifted; without the shift the
two sides differ by `h δ_h a(x) δ_h U(x)`. -/
theorem diffQuot_mul (a U : ℝ → ℝ) (h x : ℝ) :
    diffQuot h (fun y => a y * U y) x = a x * diffQuot h U x + diffQuot h a x * U (x + h) := by
  simp only [diffQuot]
  ring

/-- The equation for `v_h = δ_h u`. Let `u, a, U, b : ℝ → ℝ → ℝ` be functions of time `s` and
position `y`. Suppose that at time `t` the functions `s ↦ u s x` and `s ↦ u s (x + h)` are
differentiable with derivatives `a U + b` evaluated at `(t, x)` and at `(t, x + h)`
(the equation `u_t = a U + b` at the two points; in the source `U = u_yy`). Then
`s ↦ δ_h (u s) x` is differentiable at `t` with derivative
`a(t,x) δ_h U(t,·)(x) + δ_h a(t,·)(x) U(t, x + h) + δ_h b(t,·)(x)`.
No hypothesis `h ≠ 0` is needed. -/
theorem hasDerivAt_diffQuot_time (u a U b : ℝ → ℝ → ℝ) (t x h : ℝ)
    (hx : HasDerivAt (fun s => u s x) (a t x * U t x + b t x) t)
    (hxh : HasDerivAt (fun s => u s (x + h)) (a t (x + h) * U t (x + h) + b t (x + h)) t) :
    HasDerivAt (fun s => diffQuot h (u s) x)
      (a t x * diffQuot h (U t) x + diffQuot h (a t) x * U t (x + h) + diffQuot h (b t) x) t := by
  refine ((hxh.sub hx).div_const h).congr_deriv ?_
  simp only [diffQuot]
  ring

/-- The averaged derivative. If `h ≠ 0`, `a` has derivative `a' y` at every point `y` of the
closed segment between `x` and `x + h`, and `a'` is integrable on that segment (continuity of
`a'` there suffices), then `δ_h a(x) = ∫₀¹ a'(x + s h) ds`. The proof is the fundamental
theorem of calculus on the segment followed by the substitution `y = x + s h`. -/
theorem diffQuot_eq_integral (a a' : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0)
    (hderiv : ∀ y ∈ Set.uIcc x (x + h), HasDerivAt a (a' y) y)
    (hint : IntervalIntegrable a' MeasureTheory.volume x (x + h)) :
    diffQuot h a x = ∫ s in (0 : ℝ)..1, a' (x + s * h) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have e : (∫ s in (0 : ℝ)..1, a' (x + s * h)) = ∫ s in (0 : ℝ)..1, a' (x + h * s) := by
    congr 1
    funext s
    rw [mul_comm]
  rw [e, intervalIntegral.integral_comp_add_mul a' hh x, mul_zero, add_zero, mul_one, hftc,
    smul_eq_mul, diffQuot]
  ring

/-- The difference quotient is bounded by the derivative along the segment. If `a` has
derivative `a' y` at every point `y` of the closed segment between `x` and `x + h` and
`|a' y| ≤ M` there, then `|δ_h a(x)| ≤ M`, for every `h` (for `h = 0` the left side is `0` and
`M ≥ |a' x| ≥ 0`). This is the mean value inequality; no continuity of `a'` is used.
Differentiability along the whole segment matters: for `a = |·|`, `x = -1/2`, `h = 1` one has
`δ_h a(x) = 0`, while `a` has no derivative at `0`. -/
theorem abs_diffQuot_le (a a' : ℝ → ℝ) (x h M : ℝ)
    (hderiv : ∀ y ∈ Set.uIcc x (x + h), HasDerivAt a (a' y) y)
    (hM : ∀ y ∈ Set.uIcc x (x + h), |a' y| ≤ M) :
    |diffQuot h a x| ≤ M := by
  have hx : x ∈ Set.uIcc x (x + h) := Set.left_mem_uIcc
  have hxh : x + h ∈ Set.uIcc x (x + h) := Set.right_mem_uIcc
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x hx)
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy => (hderiv y hy).hasDerivWithinAt)
    (fun y hy => by rw [Real.norm_eq_abs]; exact hM y hy) (convex_uIcc x (x + h)) hx hxh
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at key
  rcases eq_or_ne h 0 with rfl | hh
  · simp [diffQuot, hM0]
  · rw [diffQuot, abs_div]
    exact (div_le_iff₀ (abs_pos.mpr hh)).mpr key

/-- The cutoff commutator. Let `χ, f : ℝ → ℝ → ℝ` be functions of time `s` and position `z`,
and fix a point `(t, y)` and a real number `a` (the coefficient at that point). Assume:
`χ_t, f_t` are the time derivatives of `χ, f` at `(t, y)`; near `y` the spatial derivatives of
`χ(t,·), f(t,·)` are `χy, fy`, and these have derivatives `χyy, fyy` at `y`. Let `Pt` be the
time derivative of `χ f` at `(t, y)`, `Py` its spatial derivative near `y`, and `Pyy` the
derivative of `Py` at `y`. Then
`Pt - a Pyy = χ (f_t - a f_yy) + χ_t f - 2 a χ_y f_y - a χ_yy f` at `(t, y)`.
The product rules `Pt = χ_t f + χ f_t` and `Pyy = χ_yy f + 2 χ_y f_y + χ f_yy` come from
uniqueness of derivatives. -/
theorem cutoff_commutator (χ f : ℝ → ℝ → ℝ) (χy fy Py : ℝ → ℝ)
    (a t y χt ft χyy fyy Pt Pyy : ℝ)
    (hχt : HasDerivAt (fun s => χ s y) χt t)
    (hft : HasDerivAt (fun s => f s y) ft t)
    (hχy : ∀ᶠ z in nhds y, HasDerivAt (χ t) (χy z) z)
    (hfy : ∀ᶠ z in nhds y, HasDerivAt (f t) (fy z) z)
    (hχyy : HasDerivAt χy χyy y)
    (hfyy : HasDerivAt fy fyy y)
    (hPt : HasDerivAt (fun s => χ s y * f s y) Pt t)
    (hPy : ∀ᶠ z in nhds y, HasDerivAt (fun w => χ t w * f t w) (Py z) z)
    (hPyy : HasDerivAt Py Pyy y) :
    Pt - a * Pyy =
      χ t y * (ft - a * fyy) + χt * f t y - 2 * a * χy y * fy y - a * χyy * f t y := by
  have hPt' : Pt = χt * f t y + χ t y * ft := hPt.unique (hχt.mul hft)
  have hPy' : ∀ᶠ z in nhds y, Py z = χy z * f t z + χ t z * fy z := by
    filter_upwards [hχy, hfy, hPy] with z h1 h2 h3
    exact h3.unique (h1.mul h2)
  have hD : HasDerivAt (fun z => χy z * f t z + χ t z * fy z)
      (χyy * f t y + χy y * fy y + (χy y * fy y + χ t y * fyy)) y :=
    (hχyy.mul hfy.self_of_nhds).add (hχy.self_of_nhds.mul hfyy)
  have hPyy' : Pyy = χyy * f t y + χy y * fy y + (χy y * fy y + χ t y * fyy) :=
    hPyy.unique (hD.congr_of_eventuallyEq hPy')
  rw [hPt', hPyy']
  ring

/-- Passage to the limit: if `g` has derivative `g'` at `x`, then `δ_h g(x) → g'` as `h → 0`
with `h ≠ 0` (the filter `nhdsWithin 0 {0}ᶜ`). -/
theorem tendsto_diffQuot (g : ℝ → ℝ) (g' x : ℝ) (hg : HasDerivAt g g' x) :
    Filter.Tendsto (fun h => diffQuot h g x) (nhdsWithin 0 {0}ᶜ) (nhds g') := by
  refine Filter.Tendsto.congr (fun h => ?_) hg.tendsto_slope_zero
  simp only [diffQuot, smul_eq_mul]
  ring

end RicciFlow.Analysis.DifferenceQuotient
