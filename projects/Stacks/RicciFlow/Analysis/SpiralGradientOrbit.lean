/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # A gradient orbit that spirals: the explicit calculus

Source: DG Stacks, Geometric Analysis, Harmonic Maps, "Convergence without a limiting direction"
(`geometric-analysis/harmonic-maps/spiral.html`: figure `#equation`, section `#radius`, figure
`#radial` in section `#motion`, fold-out `#clock`, section `#length`).

On that page a loop in a tube `|dz|² + A(z)² dx²` solves harmonic map heat flow exactly when its
position `z` in a plane disk solves `z' = -A(z) ∇A(z) = -∇(A²/2)(z)` (Euclidean gradient). The page
takes, in polar coordinates `(r, φ)` with `r > 0` and a constant `c > 0`,

* the profile `h(ψ) = 1 + (3/10) sin ψ`, so `h'(ψ) = (3/10) cos ψ`;
* the uneven radius `q = r h(ψ)` with phase `ψ = φ - (log r)/3`;
* the fiber scale `A = 1 + c + exp(-1/q)`.

This file proves the explicit one-variable calculus of that example.

* Polar gradient of `q` (`hasDerivAt_unevenRadius`): `∂_r q = h - h'/3` and
  `(1/r) ∂_φ q = h'`. On the curve `φ = (log r)/3 + 2πk` these are `9/10` and `3/10`, and
  `q = r` (`gradient_unevenRadius_onCurve`). The ratio `1/3` equals `r dφ/dr` along the curve.
* Motion (`gradient_halfSqScale_onCurve`): on the curve, `∂_r (A²/2)` and `∂_φ (A²/2)` equal
  `-r'` and `-r² φ'` with `r' = -(9/10)(1 + c + e^{-1/r}) e^{-1/r}/r²` and `φ' = r'/(3r)`.
  So the polar components of `-∇(A²/2)` are `r'` and `r φ'`. Also `r' < 0` for `c > 0`, `r ≠ 0`
  (`radialVelocity_neg`), and one turn inward along the curve replaces `r` by `e^{-6π} r`
  (`log_turn`).
* Lengths (`speed_eq`, `length_and_angle_of_hasDerivAt`, `tendsto_angleVariation`): the plane
  speed `√(r'² + (r'/3)²)` is `(√10/3)|r'|`. Along any decreasing positive differentiable radius
  `r(t)` with integrable derivative, the length `∫ √(r'² + (r'/3)²)` is `(√10/3)(r(t₀) - r(t₁))`
  while the angular variation `∫ |r'/(3r)|` is `(log r(t₀) - log r(t₁))/3`, which tends to `+∞`
  as the final radius tends to `0`. The unit velocity `-(3e_r + e_φ)/√10` has length one
  (`unitVelocity_norm`).
* Clock (`clockIntegral_le`, `clockIntegral_ge`, `tendsto_log_clock`, `hasDerivAt_clock`): with
  `y = 1/r`, the page's heat time is `t = (10/9) F(y)`,
  `F(y) = ∫_{y₀}^{y} e^v/((1 + c + e^{-v}) v⁴) dv`. For `c > 0`, `y₀ > 0`, `r > 0` the
  derivative of `r ↦ (10/9) F(1/r)` is `1/r'`. For `c > 0`, `y₀ ≥ 1`: `F(y) ≤ e^y/(1 + c)` when
  `y ≥ y₀`, `F(y) ≥ e^{y-1}/((2 + c) y⁴)` when `y ≥ y₀ + 1`, and `log t / y → 1`.

The geometric inputs are hypotheses of the page and are not proved here: the reduction of harmonic
map heat flow on the tube to `z' = -A ∇A`, the smoothness and convexity of `A` near the origin,
the nonpositive curvature of the target, the existence and uniqueness of the orbit, and the
embedding into closed manifolds. In particular this file does not construct the solution curve;
`length_and_angle_of_hasDerivAt` takes its radius as a hypothesis.
-/

namespace RicciFlow.Analysis.SpiralGradientOrbit

open Real Filter Topology

/-- The profile `h(ψ) = 1 + (3/10) sin ψ` of the uneven radius. Its derivative is
`h'(ψ) = (3/10) cos ψ`; `h(0) = 1` and `h'(0) = 3/10`. -/
noncomputable def profile (ψ : ℝ) : ℝ := 1 + 3 / 10 * Real.sin ψ

/-- The uneven radius `q(r, φ) = r h(φ - (log r)/3)` in polar coordinates `(r, φ)` of the plane
disk. It is meaningful for `r > 0`; the phase `ψ = φ - (log r)/3` rotates as `r` changes. -/
noncomputable def unevenRadius (r φ : ℝ) : ℝ := r * profile (φ - Real.log r / 3)

/-- The fiber scale `A(q) = 1 + c + exp(-1/q)` as a function of the uneven radius `q > 0`; the
constant `c > 0` is fixed. Its derivative is `exp(-1/q)/q² > 0` (`hasDerivAt_scale`). -/
noncomputable def scale (c q : ℝ) : ℝ := 1 + c + Real.exp (-(1 / q))

/-- The radial velocity `r' = -(9/10)(1 + c + e^{-1/r}) e^{-1/r}/r²` of the spiral orbit at
radius `r`, as on the page (`#radial`). It is negative for `c > 0`, `r ≠ 0`. -/
noncomputable def radialVelocity (c r : ℝ) : ℝ :=
  -(9 / 10) * scale c r * (Real.exp (-(1 / r)) / r ^ 2)

/-- The clock integral `F(y) = ∫_{y₀}^{y} e^v/((1 + c + e^{-v}) v⁴) dv`. With `y = 1/r`, the
function `t(r) = (10/9) F(1/r)` has `dt/dr = 1/r'` (`hasDerivAt_clock`); the page reads it as
the heat time from radius `1/y₀` to radius `r` (that identification with the orbit is not proved
here). -/
noncomputable def clockIntegral (c y₀ y : ℝ) : ℝ :=
  ∫ v in y₀..y, Real.exp v / ((1 + c + Real.exp (-v)) * v ^ 4)

/-- The profile has derivative `h'(ψ) = (3/10) cos ψ`. -/
theorem hasDerivAt_profile (ψ : ℝ) : HasDerivAt profile (3 / 10 * Real.cos ψ) ψ :=
  ((Real.hasDerivAt_sin ψ).const_mul (3 / 10)).const_add 1

/-- The clock integrand `e^v/((1 + c + e^{-v}) v⁴)` is continuous at every `v ≠ 0` when
`c > 0` (the factor `1 + c + e^{-v}` is positive). -/
theorem continuousAt_clockIntegrand (c v : ℝ) (hc : 0 < c) (hv : v ≠ 0) :
    ContinuousAt (fun v => Real.exp v / ((1 + c + Real.exp (-v)) * v ^ 4)) v := by
  have hD : (0 : ℝ) < 1 + c + Real.exp (-v) := by have := Real.exp_pos (-v); linarith
  exact Real.continuous_exp.continuousAt.div (by fun_prop) (mul_ne_zero hD.ne' (pow_ne_zero 4 hv))

/-- The clock integrand is continuous on the positive half-line when `c > 0`. -/
theorem continuousOn_clockIntegrand (c : ℝ) (hc : 0 < c) :
    ContinuousOn (fun v => Real.exp v / ((1 + c + Real.exp (-v)) * v ^ 4)) (Set.Ioi 0) :=
  fun v hv => (continuousAt_clockIntegrand c v hc (ne_of_gt hv)).continuousWithinAt

/-- The clock integrand is interval integrable between two positive numbers when `c > 0`. -/
theorem intervalIntegrable_clockIntegrand (c a b : ℝ) (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun v => Real.exp v / ((1 + c + Real.exp (-v)) * v ^ 4))
      MeasureTheory.volume a b := by
  refine ((continuousOn_clockIntegrand c hc).mono ?_).intervalIntegrable
  intro v hv
  rcases Set.mem_uIcc.mp hv with h | h
  · exact lt_of_lt_of_le ha h.1
  · exact lt_of_lt_of_le hb h.1

/-- **Polar gradient of the uneven radius** (section `#radius`). For `r > 0` and any angle `φ`, with
phase `ψ = φ - (log r)/3`:
* `∂_r q = h(ψ) - h'(ψ)/3`, where `h'(ψ) = (3/10) cos ψ` (the term `-h'/3` comes from
  `∂_r ψ = -1/(3r)`, which needs `r ≠ 0`);
* `∂_φ q = r h'(ψ)`, so the angular component `(1/r) ∂_φ q` of the gradient is `h'(ψ)`. -/
theorem hasDerivAt_unevenRadius (r φ : ℝ) (hr : 0 < r) :
    HasDerivAt (fun s => unevenRadius s φ)
        (profile (φ - Real.log r / 3) - 3 / 10 * Real.cos (φ - Real.log r / 3) / 3) r ∧
      HasDerivAt (fun θ => unevenRadius r θ)
        (r * (3 / 10 * Real.cos (φ - Real.log r / 3))) φ := by
  have hψ : HasDerivAt (fun s => φ - Real.log s / 3) (-(r⁻¹ / 3)) r :=
    ((Real.hasDerivAt_log hr.ne').div_const 3).const_sub φ
  have hθ : HasDerivAt (fun θ => θ - Real.log r / 3) 1 φ := (hasDerivAt_id' φ).sub_const _
  refine ⟨?_, ?_⟩
  · refine ((hasDerivAt_id' r).mul ((hasDerivAt_profile _).comp r hψ)).congr_deriv ?_
    simp only [Function.comp_apply]
    field_simp
    ring
  · refine (((hasDerivAt_profile _).comp φ hθ).const_mul r).congr_deriv ?_
    ring

/-- **The gradient of `q` on the spiral** (section `#radius`). On the curve `φ = (log r)/3 + 2πk`
(`k` an integer, `r > 0`) the phase is `ψ = 2πk`, so `q = r`, `∂_r q = 1 - 1/10 = 9/10` and
`∂_φ q = r · 3/10`. Thus `∇q = (9/10) e_r + (3/10) e_φ`; the ratio `1/3` of the angular to the
radial component equals `r dφ/dr = 1/3` for the curve, so the curve is tangent to `∇q`. -/
theorem gradient_unevenRadius_onCurve (r : ℝ) (k : ℤ) (hr : 0 < r) :
    unevenRadius r (Real.log r / 3 + (k : ℝ) * (2 * Real.pi)) = r ∧
      HasDerivAt (fun s => unevenRadius s (Real.log r / 3 + (k : ℝ) * (2 * Real.pi))) (9 / 10) r ∧
      HasDerivAt (fun θ => unevenRadius r θ) (r * (3 / 10))
        (Real.log r / 3 + (k : ℝ) * (2 * Real.pi)) := by
  have hψ :
      Real.log r / 3 + (k : ℝ) * (2 * Real.pi) - Real.log r / 3 = (k : ℝ) * (2 * Real.pi) := by
    ring
  have hs : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
    rw [show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_int_mul_pi _
  obtain ⟨h1, h2⟩ := hasDerivAt_unevenRadius r (Real.log r / 3 + (k : ℝ) * (2 * Real.pi)) hr
  refine ⟨?_, h1.congr_deriv ?_, h2.congr_deriv ?_⟩
  · simp only [unevenRadius, profile, hψ, hs]
    ring
  · simp only [profile, hψ, hs, Real.cos_int_mul_two_pi]
    norm_num
  · rw [hψ, Real.cos_int_mul_two_pi]
    ring

/-- **Derivative of the fiber scale.** For `q ≠ 0`, `A(q) = 1 + c + exp(-1/q)` has derivative
`exp(-1/q)/q²`, which is positive. -/
theorem hasDerivAt_scale (c q : ℝ) (hq : q ≠ 0) :
    HasDerivAt (scale c) (Real.exp (-(1 / q)) / q ^ 2) q := by
  have h1 : HasDerivAt (fun q => -(1 / q)) (q ^ 2)⁻¹ q := by
    have := (hasDerivAt_inv hq).neg
    simp only [neg_neg] at this
    simp only [one_div]
    exact this
  exact (h1.exp.const_add (1 + c)).congr_deriv (div_eq_mul_inv _ _).symm

/-- **The motion on the spiral** (`#radial`). At a point `(r, φ)` of the curve
`φ = (log r)/3 + 2πk` with `r > 0`, the potential `A(q)²/2` has
* `∂_r (A²/2) = -r'` and
* `∂_φ (A²/2) = -r² φ'`, where `r' = radialVelocity c r` and `φ' = r'/(3r)`.

By the chain rule `∂(A²/2) = A(q) A'(q) ∂q` with `q = r`, `A'(r) = e^{-1/r}/r²` and the polar
gradient `(9/10, 3/10)` of `q`. Since the Euclidean gradient in polar coordinates is
`∂_r e_r + r⁻¹ ∂_φ e_φ`, the vector `-∇(A²/2)` has components `r'` and `r φ'`: the curve with
`r' = radialVelocity c r`, `φ' = r'/(3r)` is the gradient line. No sign hypothesis on `c` is
used here. -/
theorem gradient_halfSqScale_onCurve (c r : ℝ) (k : ℤ) (hr : 0 < r) :
    HasDerivAt
        (fun s => scale c (unevenRadius s (Real.log r / 3 + (k : ℝ) * (2 * Real.pi))) ^ 2 / 2)
        (-radialVelocity c r) r ∧
      HasDerivAt (fun θ => scale c (unevenRadius r θ) ^ 2 / 2)
        (-(r ^ 2 * (radialVelocity c r / (3 * r)))) (Real.log r / 3 + (k : ℝ) * (2 * Real.pi)) := by
  obtain ⟨hq0, hQr, hQθ⟩ := gradient_unevenRadius_onCurve r k hr
  have hA := hasDerivAt_scale c (unevenRadius r (Real.log r / 3 + (k : ℝ) * (2 * Real.pi)))
    (by rw [hq0]; exact hr.ne')
  have hr0 : r ≠ 0 := hr.ne'
  have h1 := ((hA.comp r hQr).fun_pow 2).div_const 2
  have h2 := ((hA.comp _ hQθ).fun_pow 2).div_const 2
  refine ⟨h1.congr_deriv ?_, h2.congr_deriv ?_⟩
  · simp only [Function.comp_apply, hq0, radialVelocity, Nat.cast_ofNat]
    ring
  · simp only [Function.comp_apply, hq0, radialVelocity, Nat.cast_ofNat]
    field_simp
    ring

/-- **The radius strictly decreases.** For `c > 0` and `r ≠ 0`, `r' < 0`, since
`1 + c + e^{-1/r} > 0` (uses `c > 0`) and `e^{-1/r}/r² > 0` (uses `r ≠ 0`). -/
theorem radialVelocity_neg (c r : ℝ) (hc : 0 < c) (hr : r ≠ 0) : radialVelocity c r < 0 := by
  have hA : 0 < scale c r := by
    unfold scale
    have := Real.exp_pos (-(1 / r))
    linarith
  have he : 0 < Real.exp (-(1 / r)) / r ^ 2 :=
    div_pos (Real.exp_pos _) (lt_of_le_of_ne (sq_nonneg r) (Ne.symm (pow_ne_zero 2 hr)))
  have := mul_pos hA he
  unfold radialVelocity
  linarith

/-- **One turn per factor `e^{-6π}`.** For `r > 0`, the curve angle `(log r)/3` at the radius
`e^{-6π} r` is the angle at `r` minus `2π`. -/
theorem log_turn (r : ℝ) (hr : 0 < r) :
    Real.log (Real.exp (-(6 * Real.pi)) * r) / 3 = Real.log r / 3 - 2 * Real.pi := by
  rw [Real.log_mul (Real.exp_pos _).ne' hr.ne', Real.log_exp]
  ring

/-- **Plane speed** (`#length`). On the curve `r φ' = r'/3`, so the speed
`√(r'² + (r φ')²)` is `(√10/3)|r'|`. Stated for any real `v = r'`. -/
theorem speed_eq (v : ℝ) : Real.sqrt (v ^ 2 + (v / 3) ^ 2) = Real.sqrt 10 / 3 * |v| := by
  have h : v ^ 2 + (v / 3) ^ 2 = (Real.sqrt 10 / 3 * |v|) ^ 2 := by
    rw [mul_pow, div_pow (Real.sqrt 10) 3 2, Real.sq_sqrt (by norm_num), sq_abs]
    ring
  rw [h, Real.sqrt_sq (by positivity)]

/-- **The unit velocity has length one.** The transported unit velocity on the page is
`-(3 e_r + e_φ)/√10`; in the orthonormal frame its squared length is
`(3/√10)² + (1/√10)² = 1`. -/
theorem unitVelocity_norm : (3 / Real.sqrt 10) ^ 2 + (1 / Real.sqrt 10) ^ 2 = 1 := by
  rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- **Finite length, linear in the radius; angular variation logarithmic** (`#length`).
Let `r : ℝ → ℝ` be a radius along the orbit on `[t₀, t₁]` (`t₀ ≤ t₁`) with derivative `r'`
at every point (hypothesis `hderiv`), `r'` interval integrable (`hint`), `r > 0` (`hpos`) and
`r' ≤ 0` (`hdec`). On the curve `r φ' = r'/3` and `φ' = r'/(3r)`. Then
* the length `∫_{t₀}^{t₁} √(r'² + (r'/3)²) dt` equals `(√10/3)(r(t₀) - r(t₁))`
  (uses `hdec` to write `|r'| = -r'`, then the fundamental theorem of calculus);
* the angular variation `∫_{t₀}^{t₁} |r'/(3r)| dt` equals `(log r(t₀) - log r(t₁))/3`
  (uses `hpos` and `hdec`, and `(log r)' = r'/r`).
The orbit itself is not constructed here; it enters only through these hypotheses. -/
theorem length_and_angle_of_hasDerivAt (r r' : ℝ → ℝ) (t₀ t₁ : ℝ) (ht : t₀ ≤ t₁)
    (hderiv : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt r (r' t) t)
    (hint : IntervalIntegrable r' MeasureTheory.volume t₀ t₁)
    (hpos : ∀ t ∈ Set.Icc t₀ t₁, 0 < r t) (hdec : ∀ t ∈ Set.Icc t₀ t₁, r' t ≤ 0) :
    (∫ t in t₀..t₁, Real.sqrt (r' t ^ 2 + (r' t / 3) ^ 2)) = Real.sqrt 10 / 3 * (r t₀ - r t₁) ∧
      (∫ t in t₀..t₁, |r' t / (3 * r t)|) = (Real.log (r t₀) - Real.log (r t₁)) / 3 := by
  have hu : Set.uIcc t₀ t₁ = Set.Icc t₀ t₁ := Set.uIcc_of_le ht
  have hd' : ∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt r (r' t) t := by
    rw [hu]
    exact hderiv
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd' hint
  have hrc : ContinuousOn r (Set.uIcc t₀ t₁) :=
    fun t ht' => (hd' t ht').continuousAt.continuousWithinAt
  have hlogd : ∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt (fun s => Real.log (r s)) (r' t / r t) t := by
    intro t ht'
    rw [hu] at ht'
    exact (hderiv t ht').log (hpos t ht').ne'
  have hint' : IntervalIntegrable (fun t => r' t / r t) MeasureTheory.volume t₀ t₁ := by
    have hinv : ContinuousOn (fun t => (r t)⁻¹) (Set.uIcc t₀ t₁) := by
      refine hrc.inv₀ ?_
      intro t ht'
      rw [hu] at ht'
      exact (hpos t ht').ne'
    simpa only [div_eq_mul_inv] using hint.mul_continuousOn hinv
  have hlog := intervalIntegral.integral_eq_sub_of_hasDerivAt hlogd hint'
  constructor
  · have hcongr : Set.EqOn (fun t => Real.sqrt (r' t ^ 2 + (r' t / 3) ^ 2))
        (fun t => -(Real.sqrt 10 / 3) * r' t) (Set.uIcc t₀ t₁) := by
      intro t ht'
      rw [hu] at ht'
      simp only [speed_eq, abs_of_nonpos (hdec t ht')]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, hFTC]
    ring
  · have hcongr : Set.EqOn (fun t => |r' t / (3 * r t)|) (fun t => -(1 / 3) * (r' t / r t))
        (Set.uIcc t₀ t₁) := by
      intro t ht'
      rw [hu] at ht'
      have h3 : 0 ≤ 3 * r t := by linarith [hpos t ht']
      change |r' t / (3 * r t)| = -(1 / 3) * (r' t / r t)
      rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (hdec t ht') h3)]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, hlog]
    ring

/-- **The angular variation is unbounded.** For a fixed starting radius `r₀`, the angular
variation `(log r₀ - log ρ)/3` tends to `+∞` as the final radius `ρ` tends to `0⁺`.
By contrast the length `(√10/3)(r₀ - ρ)` of `length_and_angle_of_hasDerivAt` is at most
`(√10/3) r₀` for `ρ ≥ 0` (that comparison is not part of this statement). -/
theorem tendsto_angleVariation (r₀ : ℝ) :
    Tendsto (fun ρ => (Real.log r₀ - Real.log ρ) / 3) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun ρ => -Real.log ρ) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have h2 := (tendsto_atTop_add_const_left _ (Real.log r₀) h1).atTop_div_const
    (by norm_num : (0 : ℝ) < 3)
  exact h2.congr fun ρ => by ring

/-- **Upper bound for the clock** (`#clock`). For `c > 0`, `1 ≤ y₀ ≤ y`:
`F(y) ≤ e^y/(1 + c)`. On `[y₀, y]` we have `v ≥ 1`, so `v⁴ ≥ 1`, and
`1 + c + e^{-v} ≥ 1 + c > 0`; hence the integrand is at most `e^v/(1 + c)`, whose integral is
`(e^y - e^{y₀})/(1 + c) ≤ e^y/(1 + c)`. -/
theorem clockIntegral_le (c y₀ y : ℝ) (hc : 0 < c) (hy₀ : 1 ≤ y₀) (hy : y₀ ≤ y) :
    clockIntegral c y₀ y ≤ Real.exp y / (1 + c) := by
  have hy0 : 0 < y := by linarith
  have hint := intervalIntegrable_clockIntegrand c y₀ y hc (by linarith) hy0
  have hint2 : IntervalIntegrable (fun v => Real.exp v / (1 + c)) MeasureTheory.volume y₀ y :=
    (Real.continuous_exp.div_const _).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on hy hint hint2 (fun v hv => by
    have hv1 : 1 ≤ v := le_trans hy₀ hv.1
    have hD : 1 + c ≤ 1 + c + Real.exp (-v) := by have := Real.exp_pos (-v); linarith
    have hv4 : 1 ≤ v ^ 4 := one_le_pow₀ hv1
    have hprod : 1 + c ≤ (1 + c + Real.exp (-v)) * v ^ 4 := by nlinarith
    exact div_le_div_of_nonneg_left (Real.exp_pos v).le (by linarith) hprod)
  unfold clockIntegral
  refine hmono.trans ?_
  rw [intervalIntegral.integral_div, integral_exp]
  exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos y₀]) (by linarith)

/-- **Lower bound for the clock** (`#clock`). For `c > 0`, `1 ≤ y₀` and `y₀ + 1 ≤ y`:
`F(y) ≥ e^{y-1}/((2 + c) y⁴)`. The integrand is nonnegative, so `F(y)` is at least the integral
over `[y - 1, y]`; there `e^v ≥ e^{y-1}`, `1 + c + e^{-v} ≤ 2 + c` (as `v ≥ 0`) and
`0 < v⁴ ≤ y⁴`. -/
theorem clockIntegral_ge (c y₀ y : ℝ) (hc : 0 < c) (hy₀ : 1 ≤ y₀) (hy : y₀ + 1 ≤ y) :
    Real.exp (y - 1) / ((2 + c) * y ^ 4) ≤ clockIntegral c y₀ y := by
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y - 1 := by linarith
  have hA := intervalIntegrable_clockIntegrand c y₀ (y - 1) hc (by linarith) (by linarith)
  have hB := intervalIntegrable_clockIntegrand c (y - 1) y hc (by linarith) hy0
  unfold clockIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals hA hB]
  have hnonneg : 0 ≤ ∫ v in y₀..(y - 1), Real.exp v / ((1 + c + Real.exp (-v)) * v ^ 4) := by
    refine intervalIntegral.integral_nonneg (by linarith) (fun v hv => ?_)
    have hv0 : 0 < v := by linarith [hv.1]
    have := Real.exp_pos (-v)
    positivity
  have hlow : (∫ _ in (y - 1)..y, Real.exp (y - 1) / ((2 + c) * y ^ 4)) ≤
      ∫ v in (y - 1)..y, Real.exp v / ((1 + c + Real.exp (-v)) * v ^ 4) := by
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hB
      (fun v hv => ?_)
    have hv0 : 0 ≤ v := by linarith [hv.1]
    have hvpos : 0 < v := by linarith [hv.1]
    have he : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hD0 : 0 < 1 + c + Real.exp (-v) := by have := Real.exp_pos (-v); linarith
    have hv4 : v ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ hv0 hv.2 4
    have hden : (1 + c + Real.exp (-v)) * v ^ 4 ≤ (2 + c) * y ^ 4 :=
      mul_le_mul (by linarith) hv4 (by positivity) (by linarith)
    calc Real.exp (y - 1) / ((2 + c) * y ^ 4)
        ≤ Real.exp v / ((2 + c) * y ^ 4) :=
          div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hv.1) (by positivity)
      _ ≤ Real.exp v / ((1 + c + Real.exp (-v)) * v ^ 4) :=
          div_le_div_of_nonneg_left (Real.exp_pos v).le (by positivity) hden
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
  linarith

/-- **The precise asymptotic rate** (`#clock`). For `c > 0` and `y₀ ≥ 1`, the heat time
`t = (10/9) F(y)` satisfies `log t / y → 1` as `y = 1/r → ∞`. From the two bounds,
`log t ≤ log(10/9) + y - log(1 + c)` and
`log t ≥ log(10/9) + y - 1 - log(2 + c) - 4 log y`, and `log y / y → 0`. -/
theorem tendsto_log_clock (c y₀ : ℝ) (hc : 0 < c) (hy₀ : 1 ≤ y₀) :
    Tendsto (fun y => Real.log (10 / 9 * clockIntegral c y₀ y) / y) atTop (𝓝 1) := by
  set K₁ : ℝ := Real.log (10 / 9) - 1 - Real.log (2 + c) with hK₁
  set K₂ : ℝ := Real.log (10 / 9) - Real.log (1 + c) with hK₂
  have hl : Tendsto (fun y => 1 + K₁ / y - 4 * (Real.log y / y)) atTop (𝓝 (1 + 0 - 4 * 0)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).sub
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul 4)
  have hu : Tendsto (fun y => 1 + K₂ / y) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  rw [show (1 : ℝ) + 0 - 4 * 0 = 1 by norm_num] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_ge_atTop (y₀ + 1)] with y hy
    have hy0 : 0 < y := by linarith
    have hL : 0 < Real.exp (y - 1) / ((2 + c) * y ^ 4) := by positivity
    have hF := clockIntegral_ge c y₀ y hc hy₀ hy
    have hlog : Real.log (10 / 9 * (Real.exp (y - 1) / ((2 + c) * y ^ 4))) ≤
        Real.log (10 / 9 * clockIntegral c y₀ y) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) hL.ne', Real.log_div (Real.exp_pos _).ne' (by positivity),
      Real.log_exp, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
    rw [le_div_iff₀ hy0]
    have e : (1 + K₁ / y - 4 * (Real.log y / y)) * y = y + K₁ - 4 * Real.log y := by
      rw [sub_mul, add_mul, div_mul_cancel₀ _ hy0.ne', mul_assoc, div_mul_cancel₀ _ hy0.ne']
      ring
    rw [e, hK₁]
    push_cast at hlog
    linarith
  · filter_upwards [eventually_ge_atTop (y₀ + 1)] with y hy
    have hy0 : 0 < y := by linarith
    have hFpos : 0 < clockIntegral c y₀ y :=
      lt_of_lt_of_le (by positivity) (clockIntegral_ge c y₀ y hc hy₀ hy)
    have hF := clockIntegral_le c y₀ y hc hy₀ (by linarith)
    have hlog : Real.log (10 / 9 * clockIntegral c y₀ y) ≤
        Real.log (10 / 9 * (Real.exp y / (1 + c))) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (x := 10 / 9) (y := Real.exp y / (1 + c)) (by norm_num) (by positivity),
      Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp] at hlog
    rw [div_le_iff₀ hy0]
    have e : (1 + K₂ / y) * y = y + K₂ := by
      rw [add_mul, div_mul_cancel₀ _ hy0.ne']
      ring
    rw [e, hK₂]
    linarith

/-- **The clock runs the spiral** (`#clock`). For `c > 0`, `y₀ > 0` and `r > 0`, the time
`t(r) = (10/9) F(1/r)` has `dt/dr = 1/r'` with `r' = radialVelocity c r`; by the inverse function
rule `t` is then the time along a solution of `dr/dt = r'` (separation of variables with
`y = 1/r`; this reading is not proved here). Uses the
continuity of the integrand on `[y₀, 1/r]` (both ends positive, and `1 + c + e^{-v} > 0` by
`c > 0`) and the fundamental theorem of calculus. -/
theorem hasDerivAt_clock (c y₀ r : ℝ) (hc : 0 < c) (hy₀ : 0 < y₀) (hr : 0 < r) :
    HasDerivAt (fun s => 10 / 9 * clockIntegral c y₀ (1 / s)) (1 / radialVelocity c r) r := by
  have hr' : 0 < 1 / r := by positivity
  have hF : HasDerivAt (fun Y => clockIntegral c y₀ Y)
      (Real.exp (1 / r) / ((1 + c + Real.exp (-(1 / r))) * (1 / r) ^ 4)) (1 / r) :=
    intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_clockIntegrand c y₀ (1 / r) hc hy₀ hr')
      ((continuousOn_clockIntegrand c hc).stronglyMeasurableAtFilter isOpen_Ioi (1 / r) hr')
      (continuousAt_clockIntegrand c (1 / r) hc hr'.ne')
  have hinv : HasDerivAt (fun s : ℝ => 1 / s) (-(r ^ 2)⁻¹) r := by
    have := hasDerivAt_inv hr.ne'
    simp only [one_div]
    exact this
  refine ((hF.comp r hinv).const_mul (10 / 9)).congr_deriv ?_
  simp only [radialVelocity, scale]
  have hD0 : 0 < 1 + c + Real.exp (-(1 / r)) := by have := Real.exp_pos (-(1 / r)); linarith
  set D := 1 + c + Real.exp (-(1 / r)) with hD
  have hE : Real.exp (1 / r) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.exp_neg]
  field_simp

end RicciFlow.Analysis.SpiralGradientOrbit
