/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Scalar steps of rigidity from volume growth on two ends

Source: Geometric Analysis, Harmonic Functions, "Rigidity from volume growth on two ends"
(`geometric-analysis/harmonic-functions/end-volume.html`). The page compares the volumes reached
by normal geodesics from one patch of a separating hypersurface, on both sides, with the model
`dt ^ 2 + cosh (a t) ^ 2 g_Σ`, where `a > 0` and `m = n - 1`. Write `C t = cosh (a t)`; its
derivative is `C' t = a sinh (a t)` and `C'' = a ^ 2 C`.

This file checks the one-variable steps of that argument. The geometric statements (the
volume criterion, the Bochner inequality `y'' ≤ a ^ 2 y`, the global normal coordinates, the
curvature blocks of the warped metrics) are not proved here.

* Opposite slopes (`#average-first`, `#rigidity`). For `|c| ≤ 1`,
  `((1 + c)(1 - c)) ^ m ≤ 1`, with equality for `m ≥ 1` only at `c = 0`. Averaging the slopes
  `b` and `-b` instead gives `((1 + b) ^ 2 + (1 - b) ^ 2) / 2 = 1 + b ^ 2`.
* The variable `s = tanh (a t)` (`#concave`). We prove `ds/dt = a / C ^ 2`; for `w = y / C`
  we prove `dw/dt = ((C y' - C' y) / a) · (ds/dt)`, which is the chain-rule form of
  `w_s = (C y' - C' y) / a`; and `(C y' - C' y)' = C (y'' - a ^ 2 y)`.
* Tangent bound (`#rigidity`). A function `v` concave on `(-1, 1)` with `v 0 = 1` and
  `v'(0) = c` satisfies `v s ≤ 1 + c s` there; if `v > 0` on `(-1, 1)` then `|c| ≤ 1`.
* Volume floor (`#ceiling`). `sinh x ≤ e ^ x / 2`, and for `m ≥ 1`, `R ≥ 0`:
  `(e ^ (m a R) - 1) / (2 ^ m m a) ≤ ∫₀ᴿ C ^ m`.
* Two-ended example (`#far`). For continuous `q`, `f t = cosh t - ∫₀ᵗ sinh (t - u) q u du`
  has derivative `f' t = sinh t - ∫₀ᵗ cosh (t - u) q u du`, and `f'' = f - q`;
  `f + f' = e ^ t (1 - ∫₀ᵗ e ^ (-u) q)`, `f - f' = e ^ (-t) (1 + ∫₀ᵗ e ^ u q)`. If `q ≥ 0`,
  `q = 0` on `[1, ∞)` and `∫₀¹ e ^ u q < 1`, then `|f'| < f` for `t ≥ 0`. Finally
  `(A e ^ t + B e ^ (-t)) / 2 = √(A B) cosh (t - log (B / A) / 2)` for `A, B > 0`.
* Rotated density (`#rotation`, `#strict`). For `Q (s, x) = cos (ε s) + √2 cos x sin (ε s)`
  the mean of `Q ^ 2` over `[0, 2π]` is `1` for every `ε, s`. For `ε = 1/40` and `|s| ≤ 1`,
  `Q > 1/2`. For `ε ≥ 0` and `|s| ≤ 1`, `|∂_s Q| ≤ ε (ε + √2)`.
* Ricci-block algebra (`#strict`). With `δ = 1 - s ^ 2`, `b = s + δ u` and
  `b_t = δ - 2 s δ u + δ ^ 2 u_s`: `b_t + b ^ 2 = 1 - D δ ^ 2` where `D = -(u_s + u ^ 2)`,
  and `1 - b ^ 2 = δ (1 - 2 s u - δ u ^ 2)`, which is at least `δ / 2` when `|s| ≤ 1` and
  `|u| ≤ 1/10`. Only the algebra is proved: that `b_t` is the `t`-derivative of `b` along
  `s = tanh t`, and that `D = -w_ss / w`, are not proved here.
* Power rule (`#strict`). For `Q > 0`, `w = Q ^ α` with `Q_ss = -ε ^ 2 Q`, the expression
  `-w_ss / w` (with `w_ss` written out by the chain rule) equals
  `α ε ^ 2 + α (1 - α) (Q_s / Q) ^ 2`, hence is at least `α ε ^ 2` when `0 < α ≤ 1`.
-/

namespace RicciFlow.Analysis.EndVolumeCoshModel

/-! ## Opposite slopes -/

/-- The product `(1 + c)(1 - c) = 1 - c ^ 2` of two opposite relative growth rates is at most
one, and so is its `m`-th power, whenever `|c| ≤ 1` (which makes the base nonnegative). -/
theorem opposite_slopes_pow_le_one (c : ℝ) (m : ℕ) (hc : |c| ≤ 1) :
    ((1 + c) * (1 - c)) ^ m ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hc
  exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg c])

/-- Equality case of `opposite_slopes_pow_le_one`: for `m ≥ 1` and `|c| ≤ 1`, the power
`((1 + c)(1 - c)) ^ m` equals one exactly when the slope `c` vanishes. -/
theorem opposite_slopes_pow_eq_one_iff (c : ℝ) (m : ℕ) (hm : 1 ≤ m) (hc : |c| ≤ 1) :
    ((1 + c) * (1 - c)) ^ m = 1 ↔ c = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hc
  constructor
  · intro h
    have hb := (pow_eq_one_iff_of_nonneg (mul_nonneg (by linarith) (by linarith))
      (by omega)).mp h
    have hc2 : c ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.mp hc2
  · rintro rfl
    simp

/-- Averaging first can mislead: the equal-weight average of the squared growth factors for
the slopes `b` and `-b` is `1 + b ^ 2`, which exceeds one when `b ≠ 0`. -/
theorem average_opposite_squares (b : ℝ) : ((1 + b) ^ 2 + (1 - b) ^ 2) / 2 = 1 + b ^ 2 := by
  ring

/-! ## The variable `s = tanh (a t)` -/

/-- Derivative of `C t = cosh (a t)`: it is `C' t = a sinh (a t)`. -/
theorem hasDerivAt_cosh_mul (a t : ℝ) :
    HasDerivAt (fun t => Real.cosh (a * t)) (a * Real.sinh (a * t)) t := by
  have h : HasDerivAt (fun x => a * x) a t := by simpa using (hasDerivAt_id t).const_mul a
  convert h.cosh using 1
  ring

/-- Derivative of `t ↦ sinh (a t)`: it is `a cosh (a t)`. -/
theorem hasDerivAt_sinh_mul (a t : ℝ) :
    HasDerivAt (fun t => Real.sinh (a * t)) (a * Real.cosh (a * t)) t := by
  have h : HasDerivAt (fun x => a * x) a t := by simpa using (hasDerivAt_id t).const_mul a
  convert h.sinh using 1
  ring

/-- The new variable `s = tanh (a t)` satisfies `ds/dt = a / C ^ 2` with `C = cosh (a t)`;
this uses `cosh ^ 2 - sinh ^ 2 = 1`. -/
theorem hasDerivAt_tanh_mul (a t : ℝ) :
    HasDerivAt (fun t => Real.tanh (a * t)) (a / Real.cosh (a * t) ^ 2) t := by
  have e : (fun t => Real.tanh (a * t)) = fun t => Real.sinh (a * t) / Real.cosh (a * t) :=
    funext fun t => Real.tanh_eq_sinh_div_cosh _
  rw [e]
  convert (hasDerivAt_sinh_mul a t).div (hasDerivAt_cosh_mul a t) (Real.cosh_pos _).ne' using 1
  congr 1
  linear_combination (-a) * Real.cosh_sq_sub_sinh_sq (a * t)

/-- Slope of the ratio `w = y / C` in the variable `s`. If `y` has derivative `y'` at `t` and
`a ≠ 0`, then `dw/dt = w_s · ds/dt` with `w_s = (C y' - C' y) / a`, `C = cosh (a t)`,
`C' = a sinh (a t)` and `ds/dt = a / C ^ 2`. The hypothesis `a ≠ 0` is used to cancel `a`. -/
theorem hasDerivAt_div_cosh (a t : ℝ) (y : ℝ → ℝ) (y' : ℝ) (ha : a ≠ 0)
    (hy : HasDerivAt y y' t) :
    HasDerivAt (fun t => y t / Real.cosh (a * t))
      ((Real.cosh (a * t) * y' - a * Real.sinh (a * t) * y t) / a *
        (a / Real.cosh (a * t) ^ 2)) t := by
  convert hy.div (hasDerivAt_cosh_mul a t) (Real.cosh_pos _).ne' using 1
  field_simp

/-- Derivative of the numerator `C y' - C' y` of `(y / C)'`: it equals `C (y'' - a ^ 2 y)`,
because `C'' = a ^ 2 C`. Here `y` is differentiable at `t` and `deriv y` has derivative `y''`
at `t`. Under a Bochner inequality `y'' ≤ a ^ 2 y` this derivative is `≤ 0`; the resulting
monotonicity of the numerator is not proved here. -/
theorem hasDerivAt_wronskian (a t : ℝ) (y : ℝ → ℝ) (y'' : ℝ) (hy : DifferentiableAt ℝ y t)
    (hy' : HasDerivAt (deriv y) y'' t) :
    HasDerivAt (fun t => Real.cosh (a * t) * deriv y t - a * Real.sinh (a * t) * y t)
      (Real.cosh (a * t) * (y'' - a ^ 2 * y t)) t := by
  have h1 := (hasDerivAt_cosh_mul a t).mul hy'
  have h2 := ((hasDerivAt_sinh_mul a t).const_mul a).mul hy.hasDerivAt
  convert h1.sub h2 using 1
  ring

/-! ## Tangent bound for a concave profile -/

/-- A function `v` concave on `(-1, 1)` with `v 0 = 1` and derivative `c` at `0` lies below its
tangent line: `v s ≤ 1 + c s` for `s ∈ (-1, 1)`. -/
theorem concave_le_tangent (v : ℝ → ℝ) (c : ℝ) (hv : ConcaveOn ℝ (Set.Ioo (-1) 1) v)
    (h0 : v 0 = 1) (hd : HasDerivAt v c 0) :
    ∀ s ∈ Set.Ioo (-1 : ℝ) 1, v s ≤ 1 + c * s := by
  intro s hs
  have h0m : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hdn : HasDerivAt (-v) (-c) 0 := hd.neg
  rcases lt_trichotomy s 0 with h | rfl | h
  · have key := hv.neg.slope_le_of_hasDerivAt hs h0m h hdn
    rw [slope_def_field] at key
    simp only [Pi.neg_apply, h0] at key
    have hpos : 0 < 0 - s := by linarith
    rw [div_le_iff₀ hpos] at key
    nlinarith
  · simp [h0]
  · have key := hv.neg.le_slope_of_hasDerivAt h0m hs h hdn
    rw [slope_def_field] at key
    simp only [Pi.neg_apply, h0] at key
    have hpos : 0 < s - 0 := by linarith
    rw [le_div_iff₀ hpos] at key
    nlinarith

/-- If moreover `v > 0` on `(-1, 1)`, the tangent slope satisfies `|c| ≤ 1`: otherwise the
tangent line `1 + c s` vanishes at `s = -1/c ∈ (-1, 1)`, where `0 < v s ≤ 1 + c s = 0`. -/
theorem abs_slope_le_one_of_pos (v : ℝ → ℝ) (c : ℝ) (hv : ConcaveOn ℝ (Set.Ioo (-1) 1) v)
    (h0 : v 0 = 1) (hd : HasDerivAt v c 0) (hpos : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, 0 < v s) :
    |c| ≤ 1 := by
  rw [abs_le]
  constructor
  · by_contra hc
    have hc' : c < -1 := not_le.mp hc
    have hs : -1 / c ∈ Set.Ioo (-1 : ℝ) 1 := by
      constructor
      · rw [lt_div_iff_of_neg (by linarith)]; linarith
      · rw [div_lt_iff_of_neg (by linarith)]; linarith
    have h1 := concave_le_tangent v c hv h0 hd _ hs
    have h2 := hpos _ hs
    have hc0 : c ≠ 0 := by intro h; rw [h] at hc'; norm_num at hc'
    have h3 : c * (-1 / c) = -1 := by field_simp
    linarith
  · by_contra hc
    have hc' : 1 < c := not_le.mp hc
    have hs : -1 / c ∈ Set.Ioo (-1 : ℝ) 1 := by
      constructor
      · rw [lt_div_iff₀ (by linarith)]; linarith
      · rw [div_lt_iff₀ (by linarith)]; linarith
    have h1 := concave_le_tangent v c hv h0 hd _ hs
    have h2 := hpos _ hs
    have hc0 : c ≠ 0 := by intro h; rw [h] at hc'; norm_num at hc'
    have h3 : c * (-1 / c) = -1 := by field_simp
    linarith

/-! ## Volume floor -/

/-- `sinh x ≤ e ^ x / 2` for every real `x`, since `sinh x = (e ^ x - e ^ (-x)) / 2`. -/
theorem sinh_le_exp_div_two (x : ℝ) : Real.sinh x ≤ Real.exp x / 2 := by
  rw [Real.sinh_eq]
  linarith [Real.exp_pos (-x)]

/-- Lower bound for the model volume `W(R) = ∫₀ᴿ cosh (a t) ^ m dt`: for `a > 0`, `m ≥ 1` and
`R ≥ 0`, `W(R) ≥ (e ^ (m a R) - 1) / (2 ^ m m a)`. It follows from `cosh (a t) ≥ e ^ (a t) / 2`
and integrating `e ^ (m a t) / 2 ^ m`; `R ≥ 0` orients the interval, and `m a ≠ 0` is used in
the antiderivative. -/
theorem volume_floor (a R : ℝ) (m : ℕ) (ha : 0 < a) (hm : 1 ≤ m) (hR : 0 ≤ R) :
    (Real.exp (m * a * R) - 1) / (2 ^ m * m * a) ≤ ∫ t in (0)..R, Real.cosh (a * t) ^ m := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have key : ∀ t : ℝ, Real.exp (m * a * t) / 2 ^ m ≤ Real.cosh (a * t) ^ m := by
    intro t
    have h1 : Real.exp (a * t) / 2 ≤ Real.cosh (a * t) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-(a * t))]
    have h2 : Real.exp (m * a * t) / 2 ^ m = (Real.exp (a * t) / 2) ^ m := by
      rw [div_pow, ← Real.exp_nat_mul]; ring_nf
    rw [h2]
    exact pow_le_pow_left₀ (by positivity) h1 m
  have hF : ∀ t : ℝ, HasDerivAt (fun t => Real.exp (m * a * t) / (2 ^ m * m * a))
      (Real.exp (m * a * t) / 2 ^ m) t := by
    intro t
    have hlin : HasDerivAt (fun x : ℝ => (m : ℝ) * a * x) ((m : ℝ) * a) t := by
      simpa using (hasDerivAt_id t).const_mul ((m : ℝ) * a)
    convert hlin.exp.div_const (2 ^ m * (m : ℝ) * a) using 1
    field_simp
  have hI : (∫ t in (0)..R, Real.exp (m * a * t) / 2 ^ m) =
      (Real.exp (m * a * R) - 1) / (2 ^ m * m * a) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [mul_zero, Real.exp_zero]
    ring
  rw [← hI]
  exact intervalIntegral.integral_mono_on hR (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun t _ => key t)

/-! ## The two-ended example -/

/-- The warping profile of the two-ended example on `t ≥ 0`:
`f t = cosh t - ∫₀ᵗ sinh (t - u) q u du`, the solution of `f'' = f - q`, `f 0 = 1`,
`f' 0 = 0` (see `hasDerivAt_profile` and `hasDerivAt_profileSlope`). -/
noncomputable def profile (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.cosh t - ∫ u in (0)..t, Real.sinh (t - u) * q u

/-- The derivative of `profile q`: `f' t = sinh t - ∫₀ᵗ cosh (t - u) q u du`. -/
noncomputable def profileSlope (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sinh t - ∫ u in (0)..t, Real.cosh (t - u) * q u

/-- Expanded form of `profile`, from `sinh (t - u) = sinh t cosh u - cosh t sinh u`. -/
theorem profile_eq (q : ℝ → ℝ) (hq : Continuous q) (t : ℝ) :
    profile q t = Real.cosh t - (Real.sinh t * (∫ u in (0)..t, Real.cosh u * q u) -
      Real.cosh t * ∫ u in (0)..t, Real.sinh u * q u) := by
  unfold profile
  congr 1
  have e : (fun u => Real.sinh (t - u) * q u) =
      fun u => Real.sinh t * (Real.cosh u * q u) - Real.cosh t * (Real.sinh u * q u) := by
    funext u; rw [Real.sinh_sub]; ring
  rw [e, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

/-- Expanded form of `profileSlope`, from `cosh (t - u) = cosh t cosh u - sinh t sinh u`. -/
theorem profileSlope_eq (q : ℝ → ℝ) (hq : Continuous q) (t : ℝ) :
    profileSlope q t = Real.sinh t - (Real.cosh t * (∫ u in (0)..t, Real.cosh u * q u) -
      Real.sinh t * ∫ u in (0)..t, Real.sinh u * q u) := by
  unfold profileSlope
  congr 1
  have e : (fun u => Real.cosh (t - u) * q u) =
      fun u => Real.cosh t * (Real.cosh u * q u) - Real.sinh t * (Real.sinh u * q u) := by
    funext u; rw [Real.cosh_sub]; ring
  rw [e, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

/-- For continuous `q`, `profileSlope q` is the derivative of `profile q` at every `t`
(continuity gives the fundamental theorem of calculus for the two integrals). -/
theorem hasDerivAt_profile (q : ℝ → ℝ) (hq : Continuous q) (t : ℝ) :
    HasDerivAt (profile q) (profileSlope q t) t := by
  have e : profile q = fun t => Real.cosh t - (Real.sinh t * (∫ u in (0)..t, Real.cosh u * q u) -
      Real.cosh t * ∫ u in (0)..t, Real.sinh u * q u) := funext (profile_eq q hq)
  have hIc : HasDerivAt (fun s => ∫ u in (0)..s, Real.cosh u * q u) (Real.cosh t * q t) t :=
    (Continuous.integral_hasStrictDerivAt (f := fun u => Real.cosh u * q u) (by fun_prop)
      0 t).hasDerivAt
  have hIs : HasDerivAt (fun s => ∫ u in (0)..s, Real.sinh u * q u) (Real.sinh t * q t) t :=
    (Continuous.integral_hasStrictDerivAt (f := fun u => Real.sinh u * q u) (by fun_prop)
      0 t).hasDerivAt
  rw [e, profileSlope_eq q hq]
  convert (Real.hasDerivAt_cosh t).sub
    (((Real.hasDerivAt_sinh t).mul hIc).sub ((Real.hasDerivAt_cosh t).mul hIs)) using 1
  ring

/-- For continuous `q`, the derivative of `profileSlope q` is `profile q - q`; together with
`hasDerivAt_profile` this says that `f = profile q` solves `f'' = f - q`. -/
theorem hasDerivAt_profileSlope (q : ℝ → ℝ) (hq : Continuous q) (t : ℝ) :
    HasDerivAt (profileSlope q) (profile q t - q t) t := by
  have e : profileSlope q = fun t => Real.sinh t -
      (Real.cosh t * (∫ u in (0)..t, Real.cosh u * q u) -
        Real.sinh t * ∫ u in (0)..t, Real.sinh u * q u) := funext (profileSlope_eq q hq)
  have hIc : HasDerivAt (fun s => ∫ u in (0)..s, Real.cosh u * q u) (Real.cosh t * q t) t :=
    (Continuous.integral_hasStrictDerivAt (f := fun u => Real.cosh u * q u) (by fun_prop)
      0 t).hasDerivAt
  have hIs : HasDerivAt (fun s => ∫ u in (0)..s, Real.sinh u * q u) (Real.sinh t * q t) t :=
    (Continuous.integral_hasStrictDerivAt (f := fun u => Real.sinh u * q u) (by fun_prop)
      0 t).hasDerivAt
  rw [e, profile_eq q hq]
  convert (Real.hasDerivAt_sinh t).sub
    (((Real.hasDerivAt_cosh t).mul hIc).sub ((Real.hasDerivAt_sinh t).mul hIs)) using 1
  linear_combination (q t) * Real.cosh_sq_sub_sinh_sq t

/-- Closed form of `f + f'`: `e ^ t (1 - ∫₀ᵗ e ^ (-u) q u du)`, from
`cosh + sinh = exp` and `e ^ (-u) = cosh u - sinh u`. -/
theorem profile_add_profileSlope (q : ℝ → ℝ) (hq : Continuous q) (t : ℝ) :
    profile q t + profileSlope q t = Real.exp t * (1 - ∫ u in (0)..t, Real.exp (-u) * q u) := by
  have h : (∫ u in (0)..t, Real.exp (-u) * q u) =
      (∫ u in (0)..t, Real.cosh u * q u) - ∫ u in (0)..t, Real.sinh u * q u := by
    rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    congr 1
    funext u
    rw [← Real.cosh_sub_sinh]
    ring
  rw [profile_eq q hq, profileSlope_eq q hq, h, ← Real.cosh_add_sinh]
  ring

/-- Closed form of `f - f'`: `e ^ (-t) (1 + ∫₀ᵗ e ^ u q u du)`, from
`cosh - sinh = exp ∘ neg` and `e ^ u = cosh u + sinh u`. -/
theorem profile_sub_profileSlope (q : ℝ → ℝ) (hq : Continuous q) (t : ℝ) :
    profile q t - profileSlope q t = Real.exp (-t) * (1 + ∫ u in (0)..t, Real.exp u * q u) := by
  have h : (∫ u in (0)..t, Real.exp u * q u) =
      (∫ u in (0)..t, Real.cosh u * q u) + ∫ u in (0)..t, Real.sinh u * q u := by
    rw [← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    congr 1
    funext u
    rw [← Real.cosh_add_sinh]
    ring
  rw [profile_eq q hq, profileSlope_eq q hq, h, ← Real.cosh_sub_sinh]
  ring

/-- `∫₀ᵗ e ^ u q u du ≤ ∫₀¹ e ^ u q u du` for `t ≥ 0` when `q ≥ 0` vanishes on `[1, ∞)`. -/
theorem integral_exp_mul_le_one_bound (q : ℝ → ℝ) (hq : Continuous q) (hnn : ∀ u, 0 ≤ q u)
    (hsupp : ∀ u, 1 ≤ u → q u = 0) (t : ℝ) (ht : 0 ≤ t) :
    (∫ u in (0)..t, Real.exp u * q u) ≤ ∫ u in (0)..1, Real.exp u * q u := by
  rcases le_total t 1 with h | h
  · exact intervalIntegral.integral_mono_interval le_rfl ht h
      (Filter.Eventually.of_forall fun u => mul_nonneg (Real.exp_pos u).le (hnn u))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      (b := 1) (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have h0 : (∫ u in (1)..t, Real.exp u * q u) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro u hu
        rw [Set.uIcc_of_le h] at hu
        simp [hsupp u hu.1]
    rw [h0, add_zero]

/-- For the two-ended example: if `q` is continuous, `q ≥ 0`, `q = 0` on `[1, ∞)` and
`∫₀¹ e ^ u q u du < 1`, then `|f'| < f` for `t ≥ 0`. The smallness makes `f + f' > 0`
(using `e ^ (-u) ≤ e ^ u` for `u ≥ 0`); `q ≥ 0` makes `f - f' > 0`. -/
theorem abs_profileSlope_lt_profile (q : ℝ → ℝ) (hq : Continuous q) (hnn : ∀ u, 0 ≤ q u)
    (hsupp : ∀ u, 1 ≤ u → q u = 0) (hsmall : (∫ u in (0)..1, Real.exp u * q u) < 1) (t : ℝ)
    (ht : 0 ≤ t) : |profileSlope q t| < profile q t := by
  have hle : (∫ u in (0)..t, Real.exp (-u) * q u) ≤ ∫ u in (0)..t, Real.exp u * q u :=
    intervalIntegral.integral_mono_on ht (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu =>
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hu.1])) (hnn u)
  have hb := integral_exp_mul_le_one_bound q hq hnn hsupp t ht
  have h1 : 0 < profile q t + profileSlope q t := by
    rw [profile_add_profileSlope q hq t]
    exact mul_pos (Real.exp_pos t) (by linarith)
  have h2 : 0 < profile q t - profileSlope q t := by
    rw [profile_sub_profileSlope q hq t]
    have := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) ht
      (fun u _ => mul_nonneg (Real.exp_pos u).le (hnn u))
    exact mul_pos (Real.exp_pos _) (by linarith)
  rw [abs_lt]
  constructor <;> linarith

/-- A positive combination of `e ^ t` and `e ^ (-t)` is a translated hyperbolic cosine:
`(A e ^ t + B e ^ (-t)) / 2 = D cosh (t - b)` with `D = √(A B)` and `b = log (B / A) / 2`,
for `A, B > 0`. -/
theorem half_exp_combination_eq_cosh_shift (A B t : ℝ) (hA : 0 < A) (hB : 0 < B) :
    (A * Real.exp t + B * Real.exp (-t)) / 2 =
      Real.sqrt (A * B) * Real.cosh (t - Real.log (B / A) / 2) := by
  rw [Real.cosh_eq, Real.exp_sub, neg_sub, Real.exp_sub, Real.exp_neg]
  set E := Real.exp (Real.log (B / A) / 2) with hE_def
  have hEpos : 0 < E := Real.exp_pos _
  have hE2 : E ^ 2 = B / A := by
    rw [hE_def, ← Real.exp_nat_mul]
    push_cast
    rw [show (2 : ℝ) * (Real.log (B / A) / 2) = Real.log (B / A) by ring,
      Real.exp_log (div_pos hB hA)]
  have hB' : B = A * E ^ 2 := by rw [hE2]; field_simp
  have hs : Real.sqrt (A * B) = A * E := by
    rw [show A * B = (A * E) ^ 2 by rw [hB']; ring]
    exact Real.sqrt_sq (by positivity)
  rw [hs, hB']
  field_simp

/-! ## The rotated density -/

/-- The rotated density `Q (s, x) = cos (ε s) + √2 cos x sin (ε s)` has mean square one over
`x ∈ [0, 2π]`, for every `ε` and `s`: the cross term integrates to zero and
`(1 / 2π) ∫ 2 cos ^ 2 = 1`. -/
theorem average_rotated_density_sq (ε s : ℝ) :
    1 / (2 * Real.pi) *
        (∫ x in (0)..(2 * Real.pi),
          (Real.cos (ε * s) + Real.sqrt 2 * Real.cos x * Real.sin (ε * s)) ^ 2) = 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e : (fun x => (Real.cos (ε * s) + Real.sqrt 2 * Real.cos x * Real.sin (ε * s)) ^ 2) =
      fun x => (Real.cos (ε * s) ^ 2 +
        (2 * Real.sqrt 2 * Real.cos (ε * s) * Real.sin (ε * s)) * Real.cos x) +
        (2 * Real.sin (ε * s) ^ 2) * Real.cos x ^ 2 := by
    funext x
    linear_combination (Real.sin (ε * s) ^ 2 * Real.cos x ^ 2) * h2
  rw [e, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_cos,
    integral_cos_sq]
  simp only [Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero, smul_eq_mul]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  linear_combination (2 * Real.pi) * Real.cos_sq_add_sin_sq (ε * s)

/-- For `ε = 1/40` and `|s| ≤ 1`, the rotated density exceeds `1/2`:
`cos (ε s) ≥ 1 - ε ^ 2 / 2` and `|√2 cos x sin (ε s)| ≤ (3/2) ε`. -/
theorem half_lt_rotated_density (s x : ℝ) (hs : |s| ≤ 1) :
    1 / 2 < Real.cos (1 / 40 * s) + Real.sqrt 2 * Real.cos x * Real.sin (1 / 40 * s) := by
  have hs' : |1 / 40 * s| ≤ 1 / 40 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 40)]
    nlinarith [abs_nonneg s]
  have hc : 1 - (1 / 40 * s) ^ 2 / 2 ≤ Real.cos (1 / 40 * s) := Real.one_sub_sq_div_two_le_cos
  have hsin : |Real.sin (1 / 40 * s)| ≤ 1 / 40 := Real.abs_sin_le_abs.trans hs'
  have hcos : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
  have hsq : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3 : |Real.sqrt 2 * Real.cos x * Real.sin (1 / 40 * s)| ≤ 3 / 2 * 1 * (1 / 40) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    gcongr
  have hsq2 : (1 / 40 * s) ^ 2 ≤ (1 / 40) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs' 2
  linarith [neg_abs_le (Real.sqrt 2 * Real.cos x * Real.sin (1 / 40 * s))]

/-- The `s`-derivative of the rotated density is
`∂_s Q = -ε sin (ε s) + √2 cos x · ε cos (ε s)`, and for `ε ≥ 0`, `|s| ≤ 1` it satisfies
`|∂_s Q| ≤ ε (ε + √2)` (using `|sin (ε s)| ≤ ε |s| ≤ ε` and `|cos| ≤ 1`). -/
theorem rotated_density_slope (ε s x : ℝ) (hε : 0 ≤ ε) (hs : |s| ≤ 1) :
    HasDerivAt (fun s => Real.cos (ε * s) + Real.sqrt 2 * Real.cos x * Real.sin (ε * s))
        (-(ε * Real.sin (ε * s)) + Real.sqrt 2 * Real.cos x * (ε * Real.cos (ε * s))) s ∧
      |-(ε * Real.sin (ε * s)) + Real.sqrt 2 * Real.cos x * (ε * Real.cos (ε * s))| ≤
        ε * (ε + Real.sqrt 2) := by
  constructor
  · have h1 : HasDerivAt (fun s => ε * s) ε s := by
      simpa using (hasDerivAt_id s).const_mul ε
    convert h1.cos.add (h1.sin.const_mul (Real.sqrt 2 * Real.cos x)) using 1
    ring
  · have hsin : |Real.sin (ε * s)| ≤ ε := by
      refine Real.abs_sin_le_abs.trans ?_
      rw [abs_mul, abs_of_nonneg hε]
      exact mul_le_of_le_one_right hε hs
    have hA : |-(ε * Real.sin (ε * s))| ≤ ε * ε := by
      rw [abs_neg, abs_mul, abs_of_nonneg hε]
      exact mul_le_mul_of_nonneg_left hsin hε
    have hc1 := Real.abs_cos_le_one x
    have hc2 := Real.abs_cos_le_one (ε * s)
    have hB : |Real.sqrt 2 * Real.cos x * (ε * Real.cos (ε * s))| ≤ Real.sqrt 2 * ε := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hε, abs_of_nonneg (Real.sqrt_nonneg 2)]
      calc Real.sqrt 2 * |Real.cos x| * (ε * |Real.cos (ε * s)|)
          ≤ Real.sqrt 2 * 1 * (ε * 1) := by gcongr
        _ = Real.sqrt 2 * ε := by ring
    linarith [abs_add_le (-(ε * Real.sin (ε * s)))
      (Real.sqrt 2 * Real.cos x * (ε * Real.cos (ε * s)))]

/-! ## Algebra of the Ricci blocks -/

/-- Normal block: with `δ = 1 - s ^ 2`, `b = s + δ u` and
`b_t = δ - 2 s δ u + δ ^ 2 u_s` (written `us` for `u_s`), one has
`b_t + b ^ 2 = 1 - D δ ^ 2` with `D = -(u_s + u ^ 2)`. A polynomial identity. -/
theorem normal_block_identity (s u us : ℝ) :
    (1 - s ^ 2) - 2 * s * (1 - s ^ 2) * u + (1 - s ^ 2) ^ 2 * us + (s + (1 - s ^ 2) * u) ^ 2 =
      1 - (-(us + u ^ 2)) * (1 - s ^ 2) ^ 2 := by
  ring

/-- `1 - b ^ 2 = δ (1 - 2 s u - δ u ^ 2)` for `b = s + δ u`, `δ = 1 - s ^ 2`. -/
theorem one_sub_slope_sq (s u : ℝ) :
    1 - (s + (1 - s ^ 2) * u) ^ 2 = (1 - s ^ 2) * (1 - 2 * s * u - (1 - s ^ 2) * u ^ 2) := by
  ring

/-- If `|s| ≤ 1` and `|u| ≤ 1/10` then `1 - b ^ 2 ≥ δ / 2`, where `b = s + δ u` and
`δ = 1 - s ^ 2 ∈ [0, 1]`: the factor `1 - 2 s u - δ u ^ 2` is at least
`1 - 1/5 - 1/100 ≥ 1/2`. -/
theorem half_width_le_one_sub_slope_sq (s u : ℝ) (hs : |s| ≤ 1) (hu : |u| ≤ 1 / 10) :
    (1 - s ^ 2) / 2 ≤ 1 - (s + (1 - s ^ 2) * u) ^ 2 := by
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [abs_nonneg s, sq_abs s]
  have hu2 : u ^ 2 ≤ 1 / 100 := by nlinarith [abs_nonneg u, sq_abs u]
  have hsu : |s * u| ≤ 1 / 10 := by
    rw [abs_mul]; nlinarith [abs_nonneg s, abs_nonneg u]
  have hδ : 0 ≤ 1 - s ^ 2 := by linarith
  have hδ1 : 1 - s ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
  have key : 0 ≤ 1 / 2 - 2 * s * u - (1 - s ^ 2) * u ^ 2 := by
    nlinarith [le_abs_self (s * u), mul_le_mul_of_nonneg_right hδ1 (sq_nonneg u)]
  rw [one_sub_slope_sq]
  nlinarith [mul_nonneg hδ key]

/-! ## Power rule for `w = Q ^ α` -/

/-- For `Q > 0` and `w = Q ^ α` (real power), with `Q_ss = -ε ^ 2 Q` and
`w_ss = α (α - 1) Q ^ (α - 2) Q_s ^ 2 + α Q ^ (α - 1) Q_ss` (the chain rule, written out),
`-w_ss / w = α ε ^ 2 + α (1 - α) (Q_s / Q) ^ 2`. Only this identity is proved. -/
theorem neg_second_log_power (Q Qs α ε : ℝ) (hQ : 0 < Q) :
    -(α * (α - 1) * Q ^ (α - 2) * Qs ^ 2 + α * Q ^ (α - 1) * (-ε ^ 2 * Q)) / Q ^ α =
      α * ε ^ 2 + α * (1 - α) * (Qs / Q) ^ 2 := by
  have hQα : Q ^ α ≠ 0 := (Real.rpow_pos_of_pos hQ α).ne'
  rw [Real.rpow_sub hQ α 2, Real.rpow_two, Real.rpow_sub_one hQ.ne']
  field_simp
  ring

/-- Consequence of `neg_second_log_power`: for `0 < α ≤ 1` the quantity `D = -w_ss / w` is at
least `α ε ^ 2`, since `α (1 - α) (Q_s / Q) ^ 2 ≥ 0`. -/
theorem le_neg_second_log_power (Q Qs α ε : ℝ) (hQ : 0 < Q) (hα : 0 < α) (hα1 : α ≤ 1) :
    α * ε ^ 2 ≤
      -(α * (α - 1) * Q ^ (α - 2) * Qs ^ 2 + α * Q ^ (α - 1) * (-ε ^ 2 * Q)) / Q ^ α := by
  rw [neg_second_log_power Q Qs α ε hQ]
  have : 0 ≤ α * (1 - α) * (Qs / Q) ^ 2 :=
    mul_nonneg (mul_nonneg hα.le (by linarith)) (sq_nonneg _)
  linarith

end RicciFlow.Analysis.EndVolumeCoshModel
