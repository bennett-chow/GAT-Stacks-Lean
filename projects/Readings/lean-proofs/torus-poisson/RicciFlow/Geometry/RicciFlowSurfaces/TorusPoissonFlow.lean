/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # An exact Ricci flow on the flat torus given by the Poisson kernel

Source: Differential Geometry Stacks Project,
`/threetheorems/riemannian-geometry/ricci-flow/surfaces/torus.html` (the reciprocal ansatz
and the area of the central strip).

On the flat torus `ℝ² / (2πℤ)²` with coordinates `(x, y)` consider a conformal metric
`g = u (dx² + dy²)` with `u > 0`. Its scalar curvature is `R = -Δ log u / u` (twice the Gauss
curvature), and Ricci flow `∂g/∂t = -2 Ric = -R g` becomes the scalar equation
`u_t = Δ log u`. For `u` depending on `x` only, `Δ log u = (log u)_xx`.

For `0 ≤ p < 1` put `D p x = 1 - 2 p cos x + p²` and let `u p x = (1 - p²) / D p x` be the
Poisson kernel. Then:

* (bounds) `(1 - p)² ≤ D ≤ (1 + p)²`, so `(1 - p)/(1 + p) ≤ u ≤ (1 + p)/(1 - p)` and `u > 0`;
* (reciprocal) `1 / u = a - b cos x` with `a = (1 + p²)/(1 - p²)`, `b = 2p/(1 - p²)` and
  `a² - b² = 1`. With `p = P t = e^{-t}/2` one has `P' = -P`, `a' = -b²` and `b' = -a b`;
* (flow) `U t x = u (P t) x` satisfies `U_t = (log U)_xx`, both sides being
  `L = -(2p(1 + p²) cos x - 4p²)/D²`;
* (curvature) `R = (2p(1 + p²) cos x - 4p²)/((1 - p²) D)`, so `R(0) = b > 0 > -b = R(π)` for
  `0 < p < 1`: the curvature changes sign at every time, its zeros are where
  `cos x = 2p/(1 + p²)`, and `|R| ≤ (2p(1 + p²) + 4p²)/((1 - p²)(1 - p)²) → 0` as `p → 0`;
* (area) `G p x = 2 arctan (((1 + p)/(1 - p)) tan (x/2))` is a primitive of `u p` on
  `|x| < π`; hence `∫_{-π/4}^{π/4} u = 4 arctan (((1 + p)/(1 - p)) tan (π/8))` and
  `∫_{-π}^{π} u = 2π`, so the flow keeps the area of the torus equal to `4π²`.

The decisive identity behind the flow equation is that `v = 1/u = a - b cos x` satisfies
`v v_xx - v_x² = a b cos x - b² (cos² x + sin² x) = a b cos x - b² = v_t`; the `cos 2x` terms
cancel because `cos² x + sin² x = 1`. Here this appears as the use of `sin² + cos² = 1` in
`hasDerivAt_logDeriv`.
-/

namespace RicciFlow.Geometry.TorusPoissonFlow

open Real Filter Topology

/-- The denominator `D p x = 1 - 2 p cos x + p²` of the Poisson kernel. For `0 ≤ p < 1` it
lies between `(1 - p)²` and `(1 + p)²` (`denom_bounds`), in particular it is positive. -/
noncomputable def denom (p x : ℝ) : ℝ := 1 - 2 * p * cos x + p ^ 2

/-- The Poisson kernel `u p x = (1 - p²) / D p x`, used as the conformal factor of the metric
`u (dx² + dy²)` on the flat torus. It is `2π`-periodic in `x` and has mean value one. -/
noncomputable def kernel (p x : ℝ) : ℝ := (1 - p ^ 2) / denom p x

/-- The constant coefficient `a p = (1 + p²) / (1 - p²)` of the reciprocal `1 / u = a - b cos x`.
-/
noncomputable def coeffA (p : ℝ) : ℝ := (1 + p ^ 2) / (1 - p ^ 2)

/-- The cosine coefficient `b p = 2 p / (1 - p²)` of the reciprocal `1 / u = a - b cos x`. -/
noncomputable def coeffB (p : ℝ) : ℝ := 2 * p / (1 - p ^ 2)

/-- The time parametrization `P t = exp (-t) / 2` of the family, normalized so that `P 0 = 1/2`
and `P' = -P`; for `t ≥ 0` it lies in `(0, 1/2]`. -/
noncomputable def param (t : ℝ) : ℝ := exp (-t) / 2

/-- The common value `L p x = -(2 p (1 + p²) cos x - 4 p²) / D p x²` of `(log u)_xx` and of
the time derivative `u_t` along the flow. -/
noncomputable def flowRate (p x : ℝ) : ℝ :=
  -(2 * p * (1 + p ^ 2) * cos x - 4 * p ^ 2) / denom p x ^ 2

/-- The scalar curvature `R = -(log u)_xx / u` of the metric `u (dx² + dy²)`, where `u = u p`
depends on `x` only. This is twice the Gauss curvature `-Δ (log u) / (2u)`. -/
noncomputable def curvature (p x : ℝ) : ℝ :=
  -deriv (deriv fun y => log (kernel p y)) x / kernel p x

/-- The primitive `G p x = 2 arctan (((1 + p) / (1 - p)) tan (x / 2))` of the Poisson kernel on
`|x| < π` (`hasDerivAt_primitive`). -/
noncomputable def primitive (p x : ℝ) : ℝ := 2 * arctan ((1 + p) / (1 - p) * tan (x / 2))

/-! ### Bounds and the reciprocal -/

/-- Bounds on the denominator: `(1 - p)² ≤ D p x ≤ (1 + p)²` for `p ≥ 0`. Indeed
`D - (1 - p)² = 2p (1 - cos x)` and `(1 + p)² - D = 2p (1 + cos x)`, both `≥ 0` as `p ≥ 0`. -/
theorem denom_bounds {p : ℝ} (hp0 : 0 ≤ p) (x : ℝ) :
    (1 - p) ^ 2 ≤ denom p x ∧ denom p x ≤ (1 + p) ^ 2 := by
  have h1 := neg_one_le_cos x
  have h2 := cos_le_one x
  unfold denom
  constructor
  · nlinarith [mul_nonneg hp0 (sub_nonneg.2 h2)]
  · nlinarith [mul_nonneg hp0 (by linarith : (0 : ℝ) ≤ 1 + cos x)]

/-- The denominator is positive for `0 ≤ p < 1`: `D ≥ (1 - p)² > 0`. -/
theorem denom_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (x : ℝ) : 0 < denom p x :=
  lt_of_lt_of_le (pow_pos (sub_pos.2 hp1) 2) (denom_bounds hp0 x).1

/-- `1 - p² > 0` for `0 ≤ p < 1`. -/
theorem one_sub_sq_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) : 0 < 1 - p ^ 2 := by
  nlinarith

/-- Half-angle form of the denominator:
`D p x = (1 - p)² cos² (x/2) + (1 + p)² sin² (x/2)`, from `cos x = 2 cos² (x/2) - 1` and
`sin² + cos² = 1`. It holds for every real `p`. -/
theorem denom_eq_half (p x : ℝ) :
    denom p x = (1 - p) ^ 2 * cos (x / 2) ^ 2 + (1 + p) ^ 2 * sin (x / 2) ^ 2 := by
  have hc := cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at hc
  unfold denom
  rw [hc]
  linear_combination (-(1 + p) ^ 2) * sin_sq_add_cos_sq (x / 2)

/-- For `p < 1` (of any sign) the denominator is positive on `|x| < π`, where
`cos (x/2) > 0`; this uses the half-angle form `denom_eq_half`. -/
theorem denom_pos_of_abs_lt {p : ℝ} (hp1 : p < 1) {x : ℝ} (hx : |x| < π) : 0 < denom p x := by
  have hc : 0 < cos (x / 2) := by
    apply cos_pos_of_mem_Ioo
    constructor <;> linarith [(abs_lt.1 hx).1, (abs_lt.1 hx).2]
  rw [denom_eq_half]
  exact add_pos_of_pos_of_nonneg (mul_pos (pow_pos (sub_pos.2 hp1) 2) (pow_pos hc 2))
    (by positivity)

/-- Bounds on the Poisson kernel for `0 ≤ p < 1`: `u > 0` and
`(1 - p)/(1 + p) ≤ u p x ≤ (1 + p)/(1 - p)`. They follow from `denom_bounds` and
`1 - p² = (1 - p)(1 + p) > 0`. -/
theorem kernel_bounds {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (x : ℝ) :
    0 < kernel p x ∧ (1 - p) / (1 + p) ≤ kernel p x ∧ kernel p x ≤ (1 + p) / (1 - p) := by
  have hD := denom_pos hp0 hp1 x
  have hb := denom_bounds hp0 x
  have h1 := one_sub_sq_pos hp0 hp1
  have hm : 0 < 1 - p := sub_pos.2 hp1
  have hq : 0 < 1 + p := by linarith
  unfold kernel
  refine ⟨div_pos h1 hD, ?_, ?_⟩
  · rw [div_le_div_iff₀ hq hD]
    nlinarith [mul_le_mul_of_nonneg_left hb.2 hm.le]
  · rw [div_le_div_iff₀ hD hm]
    nlinarith [mul_le_mul_of_nonneg_left hb.1 hq.le]

/-- The reciprocal of the Poisson kernel is affine in `cos x`: `1 / u = a - b cos x`, since
`1 / u = D / (1 - p²)`. This is a field identity, valid for all real `p` and `x`
(with Lean's convention `1 / 0 = 0`). -/
theorem inv_kernel (p x : ℝ) : (kernel p x)⁻¹ = coeffA p - coeffB p * cos x := by
  unfold kernel coeffA coeffB denom
  rw [inv_div]
  ring

/-- The coefficients of the reciprocal satisfy `a² - b² = 1`, because
`(1 + p²)² - 4p² = (1 - p²)²`; here `1 - p² ≠ 0` uses `0 ≤ p < 1`. -/
theorem coeffA_sq_sub_coeffB_sq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    coeffA p ^ 2 - coeffB p ^ 2 = 1 := by
  have h1 := (one_sub_sq_pos hp0 hp1).ne'
  unfold coeffA coeffB
  field_simp
  ring

/-! ### The time parametrization -/

/-- `P t = e^{-t}/2 > 0`. -/
theorem param_pos (t : ℝ) : 0 < param t := by
  unfold param; positivity

/-- For `t ≥ 0`, `P t ≤ 1/2 < 1`, since `e^{-t} ≤ 1`. -/
theorem param_lt_one {t : ℝ} (ht : 0 ≤ t) : param t < 1 := by
  have : exp (-t) ≤ 1 := exp_le_one_iff.2 (by linarith)
  unfold param; linarith

/-- `P' = -P`. -/
theorem hasDerivAt_param (t : ℝ) : HasDerivAt param (-param t) t := by
  have h := ((hasDerivAt_neg t).exp).div_const 2
  change HasDerivAt (fun s => exp (-s) / 2) _ t
  convert h using 1
  unfold param; ring

/-- Along `p = P t`, the constant coefficient satisfies `a' = -b²`: indeed
`da/dp = 4p/(1 - p²)²` and `P' = -P`. Here `t ≥ 0` gives `P t < 1`, so `1 - P² ≠ 0`. -/
theorem hasDerivAt_coeffA_param {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => coeffA (param s)) (-coeffB (param t) ^ 2) t := by
  have hP := hasDerivAt_param t
  have hne := (one_sub_sq_pos (param_pos t).le (param_lt_one ht)).ne'
  have h : HasDerivAt (fun s => coeffA (param s)) _ t :=
    ((hP.pow 2).const_add 1).div ((hP.pow 2).const_sub 1) hne
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply]
  norm_num
  unfold coeffB
  field_simp
  ring

/-- Along `p = P t`, the cosine coefficient satisfies `b' = -a b`: indeed
`db/dp = 2(1 + p²)/(1 - p²)²` and `P' = -P`. Here `t ≥ 0` gives `1 - P² ≠ 0`. -/
theorem hasDerivAt_coeffB_param {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => coeffB (param s)) (-(coeffA (param t) * coeffB (param t))) t := by
  have hP := hasDerivAt_param t
  have hne := (one_sub_sq_pos (param_pos t).le (param_lt_one ht)).ne'
  have h : HasDerivAt (fun s => coeffB (param s)) _ t :=
    (hP.const_mul 2).div ((hP.pow 2).const_sub 1) hne
  refine h.congr_deriv ?_
  norm_num
  unfold coeffA coeffB
  field_simp
  ring

/-! ### The flow equation `u_t = (log u)_xx` -/

/-- `∂_x D p x = 2 p sin x`. -/
theorem hasDerivAt_denom (p x : ℝ) : HasDerivAt (fun y => denom p y) (2 * p * sin x) x := by
  have h : HasDerivAt (fun y => denom p y) _ x :=
    (((hasDerivAt_cos x).const_mul (2 * p)).const_sub 1).add_const (p ^ 2)
  refine h.congr_deriv ?_
  ring

/-- First space derivative of the logarithm: `(log u)_x = -2 p sin x / D`, since
`log u = log (1 - p²) - log D`. Positivity of `u` and `D` uses `0 ≤ p < 1`. -/
theorem hasDerivAt_log_kernel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (x : ℝ) :
    HasDerivAt (fun y => log (kernel p y)) (-(2 * p * sin x) / denom p x) x := by
  have hD := (denom_pos hp0 hp1 x).ne'
  have h1 := (one_sub_sq_pos hp0 hp1).ne'
  have h : HasDerivAt (fun y => log (kernel p y)) _ x :=
    ((hasDerivAt_const x (1 - p ^ 2)).div (hasDerivAt_denom p x) hD).log
      (kernel_bounds hp0 hp1 x).1.ne'
  refine h.congr_deriv ?_
  simp only [Pi.div_apply]
  field_simp
  ring

/-- Second space derivative of the logarithm: `(log u)_xx = L p x`. The quotient rule gives the
numerator `-2p cos x · D + 4p² sin² x`; with `sin² x + cos² x = 1` it becomes
`-(2p(1 + p²) cos x - 4p²)`, the step where the `cos 2x` terms cancel. `D > 0` uses
`0 ≤ p < 1`. -/
theorem hasDerivAt_logDeriv {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (x : ℝ) :
    HasDerivAt (fun y => -(2 * p * sin y) / denom p y) (flowRate p x) x := by
  have hD := (denom_pos hp0 hp1 x).ne'
  have h : HasDerivAt (fun y => -(2 * p * sin y) / denom p y) _ x :=
    (((hasDerivAt_sin x).const_mul (2 * p)).neg).div (hasDerivAt_denom p x) hD
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply]
  unfold flowRate
  congr 1
  unfold denom
  linear_combination (4 * p ^ 2) * sin_sq_add_cos_sq x

/-- Time derivative of the flow: `∂_t u (P t) x = L (P t) x`, by the quotient rule with
`P' = -P`. The numerator is `2P² D - (1 - P²)(2P cos x - 2P²) = 4P² - 2P(1 + P²) cos x`.
Here `t ≥ 0` gives `0 < P t < 1`, so `D > 0`. -/
theorem hasDerivAt_kernel_param {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (fun s => kernel (param s) x) (flowRate (param t) x) t := by
  have hP := hasDerivAt_param t
  have hD := (denom_pos (param_pos t).le (param_lt_one ht) x).ne'
  unfold denom at hD
  have h : HasDerivAt (fun s => kernel (param s) x) _ t :=
    ((hP.pow 2).const_sub 1).div
      ((((hP.const_mul 2).mul_const (cos x)).const_sub 1).add (hP.pow 2)) hD
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply]
  unfold flowRate denom
  congr 1
  norm_num
  ring

/-- **Ricci flow equation.** `U t x = u (P t) x` solves `U_t = (log U)_xx` for `t ≥ 0`, i.e.
the metric `U (dx² + dy²)` on the flat torus moves by Ricci flow. Both sides equal
`L (P t) x` by `hasDerivAt_kernel_param` and `hasDerivAt_logDeriv`; `t ≥ 0` gives
`0 < P t < 1`. -/
theorem ricci_flow_equation {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    deriv (fun s => kernel (param s) x) t = deriv (deriv fun y => log (kernel (param t) y)) x := by
  have hp0 := (param_pos t).le
  have hp1 := param_lt_one ht
  have hd : deriv (fun y => log (kernel (param t) y)) =
      fun y => -(2 * param t * sin y) / denom (param t) y :=
    funext fun y => (hasDerivAt_log_kernel hp0 hp1 y).deriv
  rw [hd, (hasDerivAt_kernel_param ht x).deriv, (hasDerivAt_logDeriv hp0 hp1 x).deriv]

/-! ### Curvature -/

/-- Closed form of the scalar curvature for `0 ≤ p < 1`:
`R = -(log u)_xx / u = (2p(1 + p²) cos x - 4p²)/((1 - p²) D)`. -/
theorem curvature_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (x : ℝ) :
    curvature p x = (2 * p * (1 + p ^ 2) * cos x - 4 * p ^ 2) / ((1 - p ^ 2) * denom p x) := by
  have hD := (denom_pos hp0 hp1 x).ne'
  have h1 := (one_sub_sq_pos hp0 hp1).ne'
  have hd : deriv (fun y => log (kernel p y)) = fun y => -(2 * p * sin y) / denom p y :=
    funext fun y => (hasDerivAt_log_kernel hp0 hp1 y).deriv
  rw [curvature, hd, (hasDerivAt_logDeriv hp0 hp1 x).deriv]
  unfold flowRate kernel
  field_simp

/-- Values at the extreme points: `R(p, 0) = b p` and `R(p, π) = -b p`, because the numerator is
`2p(1 - p)²` at `x = 0` (where `D = (1 - p)²`) and `-2p(1 + p)²` at `x = π`
(where `D = (1 + p)²`). -/
theorem curvature_zero_pi {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    curvature p 0 = coeffB p ∧ curvature p π = -coeffB p := by
  have h1 := one_sub_sq_pos hp0 hp1
  have hD0 := denom_pos hp0 hp1 0
  have hDπ := denom_pos hp0 hp1 π
  constructor
  · rw [curvature_eq hp0 hp1, coeffB, div_eq_div_iff (mul_pos h1 hD0).ne' h1.ne']
    unfold denom
    rw [cos_zero]
    ring
  · rw [curvature_eq hp0 hp1, coeffB, ← neg_div, div_eq_div_iff (mul_pos h1 hDπ).ne' h1.ne']
    unfold denom
    rw [cos_pi]
    ring

/-- **The curvature changes sign at every time.** For `t ≥ 0`, `R > 0` at `x = 0` and `R < 0`
at `x = π`, since `R(0) = b > 0 > -b = R(π)` with `b = 2P/(1 - P²)` and `0 < P t < 1`. -/
theorem curvature_changes_sign {t : ℝ} (ht : 0 ≤ t) :
    0 < curvature (param t) 0 ∧ curvature (param t) π < 0 := by
  have hp := param_pos t
  have hp1 := param_lt_one ht
  obtain ⟨h0, hπ⟩ := curvature_zero_pi hp.le hp1
  have hb : 0 < coeffB (param t) := div_pos (by positivity) (one_sub_sq_pos hp.le hp1)
  rw [h0, hπ]
  exact ⟨hb, by linarith⟩

/-- Zeros of the curvature: for `0 < p < 1`, `R(p, x) = 0` exactly when
`cos x = 2p/(1 + p²)`. The denominator `(1 - p²) D` is positive, and the numerator
`2p ((1 + p²) cos x - 2p)` vanishes iff the second factor does, since `p ≠ 0`. -/
theorem curvature_eq_zero_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : ℝ) :
    curvature p x = 0 ↔ cos x = 2 * p / (1 + p ^ 2) := by
  have hden := mul_pos (one_sub_sq_pos hp0.le hp1) (denom_pos hp0.le hp1 x)
  have hq : (0 : ℝ) < 1 + p ^ 2 := by positivity
  rw [curvature_eq hp0.le hp1 x, div_eq_zero_iff, eq_div_iff hq.ne']
  constructor
  · rintro (h | h)
    · have h' : 2 * p * ((1 + p ^ 2) * cos x - 2 * p) = 0 := by linear_combination h
      rcases mul_eq_zero.1 h' with h'' | h''
      · linarith
      · linarith
    · exact absurd h hden.ne'
  · intro h
    left
    linear_combination 2 * p * h

/-- Uniform bound on the curvature for `0 ≤ p < 1`:
`|R| ≤ (2p(1 + p²) + 4p²)/((1 - p²)(1 - p)²)`, using `|cos x| ≤ 1` and `p ≥ 0` for the
numerator and `D ≥ (1 - p)²` for the denominator. The bound tends to `0` as `p → 0`, which
is why `R → 0` uniformly as `t → ∞`; that limit statement is not proved here. -/
theorem abs_curvature_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (x : ℝ) :
    |curvature p x| ≤ (2 * p * (1 + p ^ 2) + 4 * p ^ 2) / ((1 - p ^ 2) * (1 - p) ^ 2) := by
  have h1 := one_sub_sq_pos hp0 hp1
  have hD := denom_pos hp0 hp1 x
  have hc1 := neg_one_le_cos x
  have hc2 := cos_le_one x
  have hm : 0 ≤ 2 * p * (1 + p ^ 2) := by positivity
  rw [curvature_eq hp0 hp1, abs_div, abs_of_pos (mul_pos h1 hD)]
  apply div_le_div₀ (by positivity)
  · rw [abs_le]
    constructor
    · nlinarith [mul_nonneg hm (by linarith : (0 : ℝ) ≤ 1 + cos x)]
    · nlinarith [mul_nonneg hm (sub_nonneg.2 hc2)]
  · exact mul_pos h1 (pow_pos (sub_pos.2 hp1) 2)
  · exact mul_le_mul_of_nonneg_left (denom_bounds hp0 x).1 h1.le

/-! ### Area -/

/-- The primitive: for `p < 1` and `|x| < π`, `G' = u`. With `k = (1 + p)/(1 - p)`,
`c = cos (x/2) > 0` and `s = sin (x/2)`, the chain rule gives `G' = k / (c² + k² s²)`, and
`(1 - p)² (c² + k² s²) = D` by `denom_eq_half`, while `k (1 - p)² = 1 - p²`. -/
theorem hasDerivAt_primitive {p : ℝ} (hp1 : p < 1) {x : ℝ} (hx : |x| < π) :
    HasDerivAt (primitive p) (kernel p x) x := by
  have hc : 0 < cos (x / 2) := by
    apply cos_pos_of_mem_Ioo
    constructor <;> linarith [(abs_lt.1 hx).1, (abs_lt.1 hx).2]
  have hm : 1 - p ≠ 0 := (sub_pos.2 hp1).ne'
  have hD := denom_pos_of_abs_lt hp1 hx
  have ht : HasDerivAt (tan ∘ fun y : ℝ => y / 2) (1 / cos (x / 2) ^ 2 * (1 / 2)) x :=
    (hasDerivAt_tan hc.ne').comp x ((hasDerivAt_id' x).div_const 2)
  have hG : HasDerivAt (primitive p) _ x :=
    ((ht.const_mul ((1 + p) / (1 - p))).arctan).const_mul 2
  refine hG.congr_deriv ?_
  simp only [Function.comp_apply]
  rw [denom_eq_half] at hD
  unfold kernel
  rw [denom_eq_half, tan_eq_sin_div_cos]
  have hc' := hc.ne'
  field_simp
  ring

/-- **Area of the central strip.** For `p < 1`,
`∫_{-π/4}^{π/4} u p x dx = 4 arctan (((1 + p)/(1 - p)) tan (π/8))`, by the fundamental theorem
of calculus with the primitive `G` and the oddness of `tan` and `arctan`. -/
theorem integral_central_strip {p : ℝ} (hp1 : p < 1) :
    ∫ x in -(π / 4)..π / 4, kernel p x = 4 * arctan ((1 + p) / (1 - p) * tan (π / 8)) := by
  have hpi := pi_pos
  have hmem : ∀ x ∈ Set.uIcc (-(π / 4)) (π / 4), |x| < π := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have hderiv : ∀ x ∈ Set.uIcc (-(π / 4)) (π / 4), HasDerivAt (primitive p) (kernel p x) x :=
    fun x hx => hasDerivAt_primitive hp1 (hmem x hx)
  have hcont : ContinuousOn (kernel p) (Set.uIcc (-(π / 4)) (π / 4)) := by
    unfold kernel denom
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => ?_
    exact (denom_pos_of_abs_lt hp1 (hmem x hx)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  unfold primitive
  rw [show -(π / 4) / 2 = -(π / 8) by ring, show π / 4 / 2 = π / 8 by ring, tan_neg, mul_neg,
    arctan_neg]
  ring

/-- **Total area.** For `0 ≤ p < 1`, `∫_{-π}^{π} u p x dx = 2π` (the Poisson kernel has mean
one). The primitive `G` tends to `π` as `x → π⁻` and to `-π` as `x → -π⁺`, since
`tan (x/2) → ±∞` and `k = (1 + p)/(1 - p) > 0` (this uses `p ≥ 0 > -1`). Hence the flow
keeps the area `∫∫ u dx dy = 4π²` of the torus. -/
theorem integral_kernel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∫ x in -π..π, kernel p x = 2 * π := by
  have hpi := pi_pos
  have hk : 0 < (1 + p) / (1 - p) := div_pos (by linarith) (sub_pos.2 hp1)
  have hderiv : ∀ x ∈ Set.Ioo (-π) π, HasDerivAt (primitive p) (kernel p x) x := by
    intro x hx
    exact hasDerivAt_primitive hp1 (abs_lt.2 ⟨hx.1, hx.2⟩)
  have hcont : Continuous (kernel p) := by
    unfold kernel denom
    exact continuous_const.div (by fun_prop) fun x => (denom_pos hp0 hp1 x).ne'
  have hb : Tendsto (primitive p) (𝓝[<] π) (𝓝 π) := by
    have h1 : Tendsto (fun x : ℝ => x / 2) (𝓝[<] π) (𝓝[<] (π / 2)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨((tendsto_id).div_const 2).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact Set.mem_Iio.2 (by linarith [Set.mem_Iio.1 hx])
    have h2 := ((tendsto_arctan_atTop.comp
      ((tendsto_tan_pi_div_two.comp h1).const_mul_atTop hk)).mono_right
        nhdsWithin_le_nhds).const_mul 2
    rw [show 2 * (π / 2) = π by ring] at h2
    exact h2
  have ha : Tendsto (primitive p) (𝓝[>] (-π)) (𝓝 (-π)) := by
    have h1 : Tendsto (fun x : ℝ => x / 2) (𝓝[>] (-π)) (𝓝[>] (-(π / 2))) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have := ((tendsto_id (x := 𝓝 (-π))).div_const 2).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (-π)))
        rwa [neg_div] at this
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact Set.mem_Ioi.2 (by linarith [Set.mem_Ioi.1 hx])
    have h2 := ((tendsto_arctan_atBot.comp
      ((tendsto_tan_neg_pi_div_two.comp h1).const_mul_atBot hk)).mono_right
        nhdsWithin_le_nhds).const_mul 2
    rw [show 2 * -(π / 2) = -π by ring] at h2
    exact h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by linarith) hderiv
    (hcont.intervalIntegrable _ _) ha hb]
  ring

end RicciFlow.Geometry.TorusPoissonFlow
