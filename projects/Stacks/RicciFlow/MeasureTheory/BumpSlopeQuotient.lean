/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # A shrinking bump: slopes converge, the borderline Hölder quotient does not

Source: `/geometric-measure-theory/graphical-limit.html` ("When weak convergence gives graphs",
Chapter 12 §21), the fold-out `#bump` with the `#contrast` section and the `#graph-bump` figure;
the constants of the `#projections` fold-out (inside the `#tilt` section) and of the `#step`
fold-out (inside the `#compact` section), which proves the `#slope` boxed item.

**The example.** Let `f(y) = (1 - y²)₊³`, where `a₊ = max a 0`, and for a half-width `r > 0` let
`u_r(x) = r^{3/2} f(x / r)`. For curves with mean curvature in `L²` (so `p = 2`, `m = 1`), the
Hölder exponent in Allard's estimate is `α = 1 - 1/2 = 1/2`. The page uses the bumps to show that
convergence in `C^{1,β}` can hold only for `β < α`; this file does not define `C^{1,β}`
convergence and proves only the two-point quotient facts below. With `x_r = r / √5` and
`Q_β(r) = |u_r'(x_r) - u_r'(0)| / x_r^β`, this file proves:

* `f` is `C²` on all of `ℝ` (`contDiff_two_profile`), with
  `f'(y) = -6 y (1 - y²)₊²` and `f''(y) = (1 - y²)₊ (30 y² - 6)` at every `y`
  (`hasDerivAt_profile`, `hasDerivAt_profileSlope`). Nothing beyond `C²` is claimed:
  the third derivative jumps at `y = ±1`.
* The largest value of `6 y (1 - y²)²` on `[0, 1]` is `96 / (25 √5)`, attained at `1 / √5`
  (`isGreatest_slope`); hence `|f'| ≤ 96 / (25 √5)` everywhere.
* `u_r'(x) = √r f'(x / r)` and `u_r''(x) = r^{-1/2} f''(x / r)` (`hasDerivAt_bump`,
  `hasDerivAt_deriv_bump`), so `|u_r'| ≤ √r · 96 / (25 √5)` and the slopes tend to zero
  uniformly as `r → 0⁺` (`slopes_tendsto_zero_uniformly`).
* `Q_β(r) = (96/25) 5^{(β - 1)/2} r^{1/2 - β}` for every real `β` and `r > 0` (`quotient_eq`).
  Thus `Q_{1/2}(r) = (96/25) 5^{-1/4}` for all `r`, so `Q_{1/2}` does not tend to zero
  (`not_tendsto_quotient_half`), while `Q_β(r) → 0` for every `β < 1/2`
  (`tendsto_quotient_of_lt`), and `Q_{1/4}(r/16) = Q_{1/4}(r)/2`.
* Curvature energy. The substitution `y = x / r` gives
  `∫_{-r}^{r} r⁻¹ g(x/r)² dx = ∫_{-1}^{1} g(y)² dy` (`integral_rescale`), and
  `κ² √(1 + p²) ≤ q²` for `κ = q / (1 + p²)^{3/2}` (`curvature_sq_mul_length_le`). Together,
  `∫ κ² ds ≤ ∫_{-1}^{1} (f'')² = 1024/35` for every `r > 0` (`curvature_energy_le`). The page
  bounds the curvature energy uniformly by the integral of the squared second derivative; we
  compute this upper bound as `1024/35` (`integral_profileCurv_sq`), a value not stated on the
  page. The energy itself is not constant: after `x = r y` it is
  `∫_{-1}^{1} (f'')² (1 + r (f')²)^{-5/2} dy`, which decreases strictly in `r`.
* Constants used later on the page: `d + d/(1 - d) < 1/4` for `d = 3/100`
  (`projection_constant`, `#projections`) and `∫₀¹ t^α dt = 1/(1 + α)` for `α > -1`
  (`integral_rpow_unit`, used in `#projections` and in the `#step` fold-out).

Allard's regularity theorem and the graphical convergence theorem (`#theorem`) are not stated
here; Ziyang Qin's `DifferentialGeometry` library treats Allard-type regularity in
`Analysis/GeometricMeasure/Allard/`. This file imports Mathlib only.
-/

namespace RicciFlow.MeasureTheory.BumpSlopeQuotient

open Filter Topology

/-- The bump profile `f(y) = (1 - y²)₊³ = (max (1 - y²) 0)³`. It is positive exactly on
`(-1, 1)` and vanishes, with its first two derivatives, outside. -/
noncomputable def profile (y : ℝ) : ℝ := (max (1 - y ^ 2) 0) ^ 3

/-- The slope of the profile, `f'(y) = -6 y (1 - y²)₊²` (see `hasDerivAt_profile`). -/
noncomputable def profileSlope (y : ℝ) : ℝ := -6 * y * (max (1 - y ^ 2) 0) ^ 2

/-- The second derivative of the profile, `f''(y) = (1 - y²)₊ (30 y² - 6)`
(see `hasDerivAt_profileSlope`). On `(-1, 1)` it equals `(1 - y²)(30 y² - 6)`. -/
noncomputable def profileCurv (y : ℝ) : ℝ := max (1 - y ^ 2) 0 * (30 * y ^ 2 - 6)

/-- The shrinking bump of half-width `r` and height `r^{3/2}`: `u_r(x) = r^{3/2} f(x / r)`.
Only `r > 0` is meaningful. -/
noncomputable def bump (r x : ℝ) : ℝ := r ^ (3 / 2 : ℝ) * profile (x / r)

/-- The Hölder quotient of the slopes at `0` and `x_r = r / √5`:
`Q_β(r) = |u_r'(x_r) - u_r'(0)| / x_r^β`, with `u_r'` the derivative `deriv (bump r)`.
The page writes `|x_r|^β`; for `r > 0` the point `x_r` is positive, so this is the same. -/
noncomputable def quotient (β r : ℝ) : ℝ :=
  |deriv (bump r) (r / √5) - deriv (bump r) 0| / (r / √5) ^ β

/-- The positive part raised to a power `n + 2 ≥ 2` is differentiable everywhere, with
derivative `(n + 2) s₊^{n+1}`. At `s = 0` both one-sided derivatives vanish. -/
theorem hasDerivAt_max_pow (n : ℕ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => (max t 0) ^ (n + 2)) (((n + 2 : ℕ) : ℝ) * (max s 0) ^ (n + 1)) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have h0 : (fun t : ℝ => (max t 0) ^ (n + 2)) =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hs] with t ht
      simp [max_eq_right (le_of_lt (Set.mem_Iio.mp ht))]
    convert (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq h0 using 1
    simp [max_eq_right hs.le]
  · have h1 : HasDerivWithinAt (fun t : ℝ => (max t 0) ^ (n + 2)) 0 (Set.Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (0 : ℝ)).congr
        (fun t ht => by simp [max_eq_right (Set.mem_Iic.mp ht)]) (by simp)
    have h2 : HasDerivWithinAt (fun t : ℝ => (max t 0) ^ (n + 2)) 0 (Set.Ici 0) 0 := by
      convert ((hasDerivAt_pow (n + 2) (0 : ℝ)).hasDerivWithinAt (s := Set.Ici 0)).congr
        (f₁ := fun t : ℝ => (max t 0) ^ (n + 2))
        (fun t ht => by simp [max_eq_left (Set.mem_Ici.mp ht)]) (by simp) using 1
      simp
    have h3 := h1.union h2
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h3
    convert h3 using 1
    simp
  · have h0 : (fun t : ℝ => (max t 0) ^ (n + 2)) =ᶠ[𝓝 s] fun t => t ^ (n + 2) := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      simp [max_eq_left (le_of_lt (Set.mem_Ioi.mp ht))]
    convert (hasDerivAt_pow (n + 2) s).congr_of_eventuallyEq h0 using 1
    simp [max_eq_left hs.le]

lemma hasDerivAt_one_sub_sq (y : ℝ) : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * y)) y := by
  convert (hasDerivAt_pow 2 y).const_sub 1 using 1
  norm_num

/-- `f'(y) = -6 y (1 - y²)₊²` at every real `y`, including `y = ±1`. -/
theorem hasDerivAt_profile (y : ℝ) : HasDerivAt profile (profileSlope y) y := by
  have h0 := (hasDerivAt_max_pow 1 (1 - y ^ 2)).comp y (hasDerivAt_one_sub_sq y)
  have h : HasDerivAt profile _ y := h0
  refine h.congr_deriv ?_
  rw [profileSlope]
  push_cast
  ring

/-- `f''(y) = (1 - y²)₊ (30 y² - 6)` at every real `y`: the slope `f'` is differentiable,
including at `y = ±1` where both sides give `0`. -/
theorem hasDerivAt_profileSlope (y : ℝ) : HasDerivAt profileSlope (profileCurv y) y := by
  have h2 := (hasDerivAt_max_pow 0 (1 - y ^ 2)).comp y (hasDerivAt_one_sub_sq y)
  have hl : HasDerivAt (fun y : ℝ => -6 * y) (-6 * 1) y := (hasDerivAt_id' y).const_mul (-6)
  have h : HasDerivAt profileSlope _ y := hl.mul h2
  refine h.congr_deriv ?_
  rw [profileCurv]
  push_cast
  rcases le_total 0 (1 - y ^ 2) with hm | hm
  · simp only [max_eq_left hm]
    ring
  · simp only [max_eq_right hm]
    ring

lemma continuous_profileSlope : Continuous profileSlope := by
  unfold profileSlope
  fun_prop

lemma continuous_profileCurv : Continuous profileCurv := by
  unfold profileCurv
  fun_prop

/-- The profile `f(y) = (1 - y²)₊³` is `C²` on `ℝ` (it is not `C³`: `f'''` jumps at `±1`;
that is not proved here). -/
theorem contDiff_two_profile : ContDiff ℝ 2 profile := by
  have hd : deriv profile = profileSlope := funext fun y => (hasDerivAt_profile y).deriv
  have hd2 : deriv profileSlope = profileCurv :=
    funext fun y => (hasDerivAt_profileSlope y).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun y => (hasDerivAt_profile y).differentiableAt, by simp, ?_⟩
  rw [hd, contDiff_one_iff_deriv, hd2]
  exact ⟨fun y => (hasDerivAt_profileSlope y).differentiableAt, continuous_profileCurv⟩

/-- On `(-1, 1)` the profile and its two derivatives are the polynomials
`(1 - y²)³`, `-6 y (1 - y²)²` and `(1 - y²)(30 y² - 6)`. -/
theorem profile_eq_of_abs_lt (y : ℝ) (hy : |y| < 1) :
    profile y = (1 - y ^ 2) ^ 3 ∧ profileSlope y = -6 * y * (1 - y ^ 2) ^ 2 ∧
      profileCurv y = (1 - y ^ 2) * (30 * y ^ 2 - 6) := by
  have h : 0 ≤ 1 - y ^ 2 := by
    have : y ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg y]
    linarith
  refine ⟨?_, ?_, ?_⟩ <;> simp only [profile, profileSlope, profileCurv, max_eq_left h]

/-- For `|y| ≥ 1` the profile and its first two derivatives vanish. -/
theorem profile_eq_zero_of_one_le_abs (y : ℝ) (hy : 1 ≤ |y|) :
    profile y = 0 ∧ profileSlope y = 0 ∧ profileCurv y = 0 := by
  have h : 1 - y ^ 2 ≤ 0 := by
    have : 1 ≤ y ^ 2 := by rw [← sq_abs]; nlinarith
    linarith
  refine ⟨?_, ?_, ?_⟩ <;> simp [profile, profileSlope, profileCurv, max_eq_right h]

/-- The scalar inequality behind the largest slope: `6 y (1 - y²)² ≤ 96 / (25 √5)` on
`[0, 1]`. With `t = y²`, `9216/3125 - 36 t (1 - t)⁴ = 36 (t - 1/5)² (-q(t))` where
`-q(t) = 16/125 + (1 - t)((t - 13/10)² + 23/100) > 0` on `[0, 1]`. -/
lemma slope_le_aux (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    6 * y * (1 - y ^ 2) ^ 2 ≤ 96 / (25 * √5) := by
  have ht0 : 0 ≤ y ^ 2 := sq_nonneg y
  have ht1 : y ^ 2 ≤ 1 := by nlinarith
  have hq : 0 ≤ 16 / 125 + (1 - y ^ 2) * ((y ^ 2 - 13 / 10) ^ 2 + 23 / 100) :=
    add_nonneg (by norm_num) (mul_nonneg (by linarith) (by positivity))
  have hsq : (6 * y * (1 - y ^ 2) ^ 2) ^ 2 ≤ 9216 / 3125 := by
    nlinarith [mul_nonneg (sq_nonneg (y ^ 2 - 1 / 5)) hq]
  have hb : (96 / (25 * √5)) ^ 2 = 9216 / 3125 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have ha : 0 ≤ 6 * y * (1 - y ^ 2) ^ 2 := by positivity
  have hb0 : 0 ≤ 96 / (25 * √5) := by positivity
  nlinarith

/-- The value at `y = 1 / √5`: `6 (1/√5)(1 - 1/5)² = 96 / (25 √5)`. -/
theorem slope_at_max : 6 * (1 / √5) * (1 - (1 / √5) ^ 2) ^ 2 = 96 / (25 * √5) := by
  have h5 : (1 / √5) ^ 2 = 1 / 5 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [h5]
  ring

/-- The largest value of `|f'(y)| = 6 y (1 - y²)²` over `y ∈ [0, 1]` is `96 / (25 √5)`,
attained at `y = 1/√5` (the derivative `6 (1 - y²)(1 - 5 y²)` vanishes there). -/
theorem isGreatest_slope :
    IsGreatest ((fun y : ℝ => 6 * y * (1 - y ^ 2) ^ 2) '' Set.Icc 0 1) (96 / (25 * √5)) := by
  have h5 : (0 : ℝ) < √5 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨⟨1 / √5, ⟨by positivity, ?_⟩, slope_at_max⟩, ?_⟩
  · rw [div_le_one h5]
    simp
  · rintro _ ⟨y, ⟨h0, h1⟩, rfl⟩
    exact slope_le_aux y h0 h1

/-- The slope of the profile is bounded everywhere: `|f'(y)| ≤ 96 / (25 √5)`. -/
theorem abs_profileSlope_le (y : ℝ) : |profileSlope y| ≤ 96 / (25 * √5) := by
  rcases lt_or_ge |y| 1 with hy | hy
  · rw [(profile_eq_of_abs_lt y hy).2.1]
    have := slope_le_aux |y| (abs_nonneg y) hy.le
    rw [sq_abs] at this
    calc |-6 * y * (1 - y ^ 2) ^ 2| = 6 * |y| * (1 - y ^ 2) ^ 2 := by
          simp only [abs_mul, abs_pow, sq_abs, abs_neg]
          norm_num
      _ ≤ 96 / (25 * √5) := this
  · rw [(profile_eq_zero_of_one_le_abs y hy).2.1, abs_zero]
    positivity

lemma rpow_three_halves {A : ℝ} (hA : 0 < A) : A ^ (3 / 2 : ℝ) = A * √A := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hA, Real.rpow_one,
    ← Real.sqrt_eq_rpow]

/-- `u_r'(x) = √r f'(x / r)` for `r > 0` and every real `x`: the factor `r^{3/2}` times the
chain-rule factor `1/r` leaves `√r`. -/
theorem hasDerivAt_bump (r x : ℝ) (hr : 0 < r) :
    HasDerivAt (bump r) (√r * profileSlope (x / r)) x := by
  have h : HasDerivAt (bump r) _ x :=
    ((hasDerivAt_profile (x / r)).comp x ((hasDerivAt_id' x).div_const r)).const_mul
      (r ^ (3 / 2 : ℝ))
  refine h.congr_deriv ?_
  rw [rpow_three_halves hr]
  field_simp

/-- Inside the support, `u_r'(x) = √r · (-6 (x/r)(1 - (x/r)²)²)`. -/
theorem hasDerivAt_bump_of_abs_lt (r x : ℝ) (hr : 0 < r) (hx : |x| < r) :
    HasDerivAt (bump r) (√r * (-6 * (x / r) * (1 - (x / r) ^ 2) ^ 2)) x := by
  have h : |x / r| < 1 := by
    rw [abs_div, abs_of_pos hr, div_lt_one hr]
    exact hx
  rw [← (profile_eq_of_abs_lt (x / r) h).2.1]
  exact hasDerivAt_bump r x hr

lemma deriv_bump (r : ℝ) (hr : 0 < r) :
    deriv (bump r) = fun x => √r * profileSlope (x / r) :=
  funext fun x => (hasDerivAt_bump r x hr).deriv

/-- `u_r''(x) = r^{-1/2} f''(x / r)` for `r > 0` and every real `x`. -/
theorem hasDerivAt_deriv_bump (r x : ℝ) (hr : 0 < r) :
    HasDerivAt (deriv (bump r)) ((√r)⁻¹ * profileCurv (x / r)) x := by
  have hpos : 0 < √r := Real.sqrt_pos.2 hr
  rw [deriv_bump r hr]
  refine (((hasDerivAt_profileSlope (x / r)).comp x
    ((hasDerivAt_id' x).div_const r)).const_mul √r).congr_deriv ?_
  rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hpos.ne', ← mul_assoc, Real.mul_self_sqrt hr.le, one_div,
    mul_left_comm, mul_inv_cancel₀ hr.ne', mul_one]

/-- The slopes are uniformly small: `|u_r'(x)| ≤ √r · 96 / (25 √5)` for `r > 0`, all `x`. -/
theorem abs_deriv_bump_le (r x : ℝ) (hr : 0 < r) :
    |deriv (bump r) x| ≤ √r * (96 / (25 * √5)) := by
  rw [(hasDerivAt_bump r x hr).deriv, abs_mul, abs_of_nonneg (Real.sqrt_nonneg r)]
  exact mul_le_mul_of_nonneg_left (abs_profileSlope_le _) (Real.sqrt_nonneg r)

/-- The slopes `u_r'` tend to zero uniformly in `x` as `r → 0⁺`, at rate `√r`. -/
theorem slopes_tendsto_zero_uniformly :
    ∀ ε > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x : ℝ, |deriv (bump r) x| < ε := by
  intro ε hε
  have ht : Tendsto (fun r : ℝ => √r * (96 / (25 * √5))) (𝓝[>] 0) (𝓝 0) :=
    ((Real.continuous_sqrt.mul continuous_const).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  filter_upwards [ht (Iio_mem_nhds hε), self_mem_nhdsWithin] with r h1 h2 x
  exact (abs_deriv_bump_le r x h2).trans_lt h1

/-- The closed form `Q_β(r) = (96/25) 5^{(β - 1)/2} r^{1/2 - β}` for every real `β` and
`r > 0`. Here `u_r'(0) = 0` and `|u_r'(r/√5)| = √r · 96 / (25 √5)`. -/
theorem quotient_eq (β r : ℝ) (hr : 0 < r) :
    quotient β r = 96 / 25 * (5 : ℝ) ^ ((β - 1) / 2) * r ^ (1 / 2 - β) := by
  have h5 : (0 : ℝ) < √5 := Real.sqrt_pos.2 (by norm_num)
  have hx : r / √5 / r = 1 / √5 := by field_simp
  have hslope : profileSlope (1 / √5) = -(96 / (25 * √5)) := by
    have hlt : |1 / √5| < 1 := by
      rw [abs_of_pos (by positivity), div_lt_one h5]
      simpa using Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ 1 by norm_num)
        (show (1 : ℝ) < 5 by norm_num)
    rw [(profile_eq_of_abs_lt _ hlt).2.1, ← slope_at_max]
    ring
  have hd1 := (hasDerivAt_bump r (r / √5) hr).deriv
  have hd0 := (hasDerivAt_bump r 0 hr).deriv
  rw [hx, hslope] at hd1
  rw [zero_div, show profileSlope 0 = 0 by simp [profileSlope], mul_zero] at hd0
  have hB : r ^ β ≠ 0 := (Real.rpow_pos_of_pos hr β).ne'
  have hC : (5 : ℝ) ^ (1 / (2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hD : (5 : ℝ) ^ (1 / (2 : ℝ) * β) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  rw [quotient, hd1, hd0, sub_zero, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg r),
    abs_of_pos (by positivity), Real.div_rpow hr.le h5.le, Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num),
    show (β - 1) / 2 = 1 / (2 : ℝ) * β - 1 / 2 by ring, Real.rpow_sub (by norm_num : (0 : ℝ) < 5),
    Real.rpow_sub hr]
  field_simp

/-- At the borderline exponent `β = 1/2` the quotient is the positive constant
`(96/25) 5^{-1/4}` for every `r > 0`. -/
theorem quotient_half (r : ℝ) (hr : 0 < r) :
    quotient (1 / 2) r = 96 / 25 * (5 : ℝ) ^ (-1 / 4 : ℝ) := by
  rw [quotient_eq _ _ hr, show ((1 : ℝ) / 2 - 1) / 2 = -1 / 4 by norm_num, sub_self,
    Real.rpow_zero, mul_one]

/-- No convergence in `C^{1,1/2}`: `Q_{1/2}(r)` does not tend to `0` as `r → 0⁺`. -/
theorem not_tendsto_quotient_half : ¬ Tendsto (quotient (1 / 2)) (𝓝[>] 0) (𝓝 0) := by
  intro h
  have hc : Tendsto (quotient (1 / 2)) (𝓝[>] 0) (𝓝 (96 / 25 * (5 : ℝ) ^ (-1 / 4 : ℝ))) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (quotient_half r hr).symm)
  have h1 := tendsto_nhds_unique hc h
  have h2 : (0 : ℝ) < 96 / 25 * (5 : ℝ) ^ (-1 / 4 : ℝ) := by positivity
  linarith

/-- For every exponent `β < 1/2` the quotient `Q_β(r) = c r^{1/2 - β}` tends to `0`. -/
theorem tendsto_quotient_of_lt (β : ℝ) (hβ : β < 1 / 2) :
    Tendsto (quotient β) (𝓝[>] 0) (𝓝 0) := by
  have hp : 0 < 1 / 2 - β := by linarith
  have h0 : Tendsto (fun r : ℝ => r ^ (1 / 2 - β)) (𝓝 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 2 - β) (Or.inr hp.le)).tendsto
    rwa [Real.zero_rpow hp.ne'] at h
  have h1 := (h0.const_mul (96 / 25 * (5 : ℝ) ^ ((β - 1) / 2))).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [mul_zero] at h1
  exact h1.congr' (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (quotient_eq β r hr).symm)

/-- With `β = 1/4`, dividing `r` by sixteen halves the quotient: `16^{1/4} = 2`. -/
theorem quotient_quarter_div_sixteen (r : ℝ) (hr : 0 < r) :
    quotient (1 / 4) (r / 16) = quotient (1 / 4) r / 2 := by
  have h16 : (16 : ℝ) ^ ((1 : ℝ) / 2 - 1 / 4) = 2 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num,
      show (1 : ℝ) / 2 - 1 / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
  rw [quotient_eq _ _ (by positivity), quotient_eq _ _ hr, Real.div_rpow hr.le (by norm_num),
    h16]
  ring

/-- The curvature energy of the profile: `∫_{-1}^{1} f''(y)² dy = 1024/35`. On `[-1, 1]` the
integrand is `36 (1 - y²)² (5 y² - 1)²`. (The page says only that this is finite; the value is
our computation.) -/
theorem integral_profileCurv_sq : (∫ y in (-1 : ℝ)..1, profileCurv y ^ 2) = 1024 / 35 := by
  have hcongr : Set.EqOn (fun y => profileCurv y ^ 2)
      (fun y : ℝ => ((1 - y ^ 2) * (30 * y ^ 2 - 6)) ^ 2) (Set.uIcc (-1) 1) := by
    intro y hy
    rw [Set.uIcc_of_le (by norm_num)] at hy
    have : 0 ≤ 1 - y ^ 2 := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - y by linarith [hy.2])
        (show (0 : ℝ) ≤ 1 + y by linarith [hy.1])]
    simp only [profileCurv, max_eq_left this]
  rw [intervalIntegral.integral_congr hcongr]
  have hF : ∀ y ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt
      (fun y : ℝ => 36 * (25 / 9 * y ^ 9 - 60 / 7 * y ^ 7 + 46 / 5 * y ^ 5 - 4 * y ^ 3 + y))
      (((1 - y ^ 2) * (30 * y ^ 2 - 6)) ^ 2) y := by
    intro y _
    have h := (((((hasDerivAt_pow 9 y).const_mul (25 / 9)).sub
      ((hasDerivAt_pow 7 y).const_mul (60 / 7))).add
      ((hasDerivAt_pow 5 y).const_mul (46 / 5))).sub
      ((hasDerivAt_pow 3 y).const_mul 4)).add (hasDerivAt_id' y) |>.const_mul 36
    exact h.congr_deriv (by norm_num; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (by apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

/-- The substitution `y = x / r`, `dx = r dy`: for `r > 0` and any `g`,
`∫_{-r}^{r} r⁻¹ g(x/r)² dx = ∫_{-1}^{1} g(y)² dy`. No integrability is needed. -/
theorem integral_rescale (g : ℝ → ℝ) (r : ℝ) (hr : 0 < r) :
    (∫ x in (-r)..r, r⁻¹ * g (x / r) ^ 2) = ∫ y in (-1 : ℝ)..1, g y ^ 2 := by
  have hr0 : r ≠ 0 := hr.ne'
  have h := intervalIntegral.integral_comp_div (a := -r) (b := r) (fun y => g y ^ 2) hr0
  rw [intervalIntegral.integral_const_mul, h, neg_div, div_self hr0, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hr0, one_mul]

/-- Squared curvature times the length factor is at most the squared second derivative:
for `κ = q / (1 + p²)^{3/2}`, `κ² √(1 + p²) = q² / (1 + p²)^{5/2} ≤ q²`. -/
theorem curvature_sq_mul_length_le (p q : ℝ) :
    (q / (1 + p ^ 2) ^ (3 / 2 : ℝ)) ^ 2 * √(1 + p ^ 2) ≤ q ^ 2 := by
  have hA1 : 1 ≤ 1 + p ^ 2 := by nlinarith [sq_nonneg p]
  have hA0 : 0 < 1 + p ^ 2 := by linarith
  have hs1 : 1 ≤ √(1 + p ^ 2) := by simpa using Real.sqrt_le_sqrt hA1
  rw [rpow_three_halves hA0, div_pow, mul_pow, Real.sq_sqrt hA0.le, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg q)
  nlinarith [Real.mul_self_sqrt hA0.le, mul_nonneg (Real.sqrt_nonneg (1 + p ^ 2))
    (sub_nonneg.2 hs1), mul_nonneg (mul_nonneg hA0.le (sub_nonneg.2 hA1)) (by linarith : (0 : ℝ) ≤
      1 + p ^ 2 + 1)]

/-- The curvature energy of the bump is bounded independently of the half-width:
for `r > 0`, with `u_r' = √r f'(x/r)` and `u_r'' = r^{-1/2} f''(x/r)`,
`∫_{-r}^{r} κ² √(1 + (u_r')²) dx ≤ ∫_{-r}^{r} (u_r'')² dx = ∫_{-1}^{1} (f'')² = 1024/35`,
where `κ = u_r'' / (1 + (u_r')²)^{3/2}` and `ds = √(1 + (u_r')²) dx`. The statement is about this
integral, with `u_r'` and `u_r''` written out; their identification with the derivatives of
`bump r` is `hasDerivAt_bump` and `hasDerivAt_deriv_bump`. -/
theorem curvature_energy_le (r : ℝ) (hr : 0 < r) :
    (∫ x in (-r)..r,
      ((√r)⁻¹ * profileCurv (x / r) /
          (1 + (√r * profileSlope (x / r)) ^ 2) ^ (3 / 2 : ℝ)) ^ 2 *
        √(1 + (√r * profileSlope (x / r)) ^ 2)) ≤ 1024 / 35 := by
  have hS : Continuous fun x => √r * profileSlope (x / r) :=
    continuous_const.mul (continuous_profileSlope.comp (continuous_id.div_const r))
  have hC : Continuous fun x => (√r)⁻¹ * profileCurv (x / r) :=
    continuous_const.mul (continuous_profileCurv.comp (continuous_id.div_const r))
  have hden : Continuous fun x => (1 + (√r * profileSlope (x / r)) ^ 2) ^ (3 / 2 : ℝ) :=
    (Real.continuous_rpow_const (by norm_num)).comp (continuous_const.add (hS.pow 2))
  have hint : Continuous fun x =>
      ((√r)⁻¹ * profileCurv (x / r) /
          (1 + (√r * profileSlope (x / r)) ^ 2) ^ (3 / 2 : ℝ)) ^ 2 *
        √(1 + (√r * profileSlope (x / r)) ^ 2) :=
    ((hC.div hden fun x => by positivity).pow 2).mul
      (Real.continuous_sqrt.comp (continuous_const.add (hS.pow 2)))
  have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith)
    (hint.intervalIntegrable _ _) ((hC.pow 2).intervalIntegrable (-r) r)
    fun x _ => curvature_sq_mul_length_le
      (√r * profileSlope (x / r)) ((√r)⁻¹ * profileCurv (x / r))
  have heq : (∫ x in (-r)..r, ((√r)⁻¹ * profileCurv (x / r)) ^ 2) = 1024 / 35 := by
    simp_rw [mul_pow, inv_pow, Real.sq_sqrt hr.le]
    rw [integral_rescale profileCurv r hr, integral_profileCurv_sq]
  exact hle.trans heq.le

/-- The projection constant of `#projections`: with `d = 3/100`, `d + d/(1 - d) < 1/4`. -/
theorem projection_constant : (3 / 100 : ℝ) + 3 / 100 / (1 - 3 / 100) < 1 / 4 := by
  norm_num

/-- `∫₀¹ t^α dt = 1/(1 + α)` for `α > -1` (the factor in the Hölder steps of the
`#projections` and `#step` fold-outs). -/
theorem integral_rpow_unit (α : ℝ) (hα : -1 < α) : (∫ t in (0 : ℝ)..1, t ^ α) = 1 / (1 + α) := by
  rw [integral_rpow (Or.inl hα), Real.one_rpow,
    Real.zero_rpow (by linarith : (0 : ℝ) < α + 1).ne', sub_zero, add_comm]

end RicciFlow.MeasureTheory.BumpSlopeQuotient
