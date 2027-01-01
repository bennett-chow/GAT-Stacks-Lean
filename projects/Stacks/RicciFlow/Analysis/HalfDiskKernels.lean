/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Explicit kernel facts for the half-disk regularity argument

Source: DG Stacks, foundations, least-area disks, *half-disk*
(`least-area-disks/half-disk.html`, sections `disk-center-gradient`, `bounded-forcing`,
`kernel-cancellation`, `holder-forcing`, `poisson-extension`).

The page proves boundary regularity of a function `w` on a half-disk with `Δw = F` by
explicit kernels. This file checks the closed-form facts about those kernels.

* **Centre derivative of the Poisson kernel.** For a rim point `ζ ≠ 0` the
  Herglotz–Riesz kernel `H(w) = (ζ + w)/(ζ - w)` (Mathlib's `herglotzRieszKernel 0 w ζ`,
  whose real part is the Poisson kernel) has `H(0) = 1` and `H'(0) = 2/ζ`. On the circle
  `ζ = ρ e^{iθ}` this is `(2/ρ) e^{-iθ}`, whose circle average is zero. Hence, if
  `|g(θ) - c| ≤ m`, then `‖(2π)⁻¹ ∫ (2/ζ) g dθ‖ ≤ 2m/ρ`: the gradient at the centre of the
  Poisson extension of `g` is at most `(2/ρ) osc g`. More precisely, with `c` the midpoint of
  the true minimum and maximum, `m = osc(g)/2` and the bound is `osc(g)/ρ`; with arbitrary
  enclosing bounds `lo ≤ g ≤ hi` and `c` their midpoint it is `(hi - lo)/ρ`.
* **Green function on the rim.** If `|x| = ρ` then `|ρ² - z̄x| = ρ|x - z|`, so the Dirichlet
  Green function `G(x,z) = (2π)⁻¹ log(|ρ² - z̄x| / (ρ|x - z|))` of the disk of radius `ρ`
  vanishes for `x` on the circle and `z ≠ x`.
* **The constant `2ρ/3`.** `∫₀^ρ (1 - r²/ρ²) dr = 2ρ/3`, and in polar coordinates the
  radial density of `|∇_x G(0,z)| = (2π)⁻¹ (1/r - r/ρ²)` is `1 - r²/ρ² ≥ 0`. The gradient is in
  `x`, holding `z` fixed, as in differentiating `-∫ G(x,z) F(z) dz` at the centre: for
  `0 < r = |z| < ρ`, `2π ∇_x G(0,z) = z/r² - z/ρ²`, whereas `2π ∇_z G(0,z) = -z/r²` (since
  `2π G(0,z) = log ρ - log r`) would not give the factor `1 - r²/ρ²`. This is the
  constant in `|∇w(0)| ≤ (2/ρ) osc w + (2ρ/3) ‖Δw‖_∞`.
* **Kernel cancellation.** On the unit circle, `∫ cos² = ∫ sin² = π` and `∫ cos sin = 0`.
  The second-derivative kernel `K_ij(z) = (δ_ij |z|² - 2 z_i z_j) / (2π |z|⁴)` on `ℝ²` has
  trace zero and zero circle average on every circle. The field `z / (2π|z|²)` has flux `1`
  through every circle centred at `0`, and `ε log ε → 0` as `ε → 0⁺`.
* **Half-plane Poisson kernel.** `P_y(x) = y / (π (x² + y²))` for `y > 0` has total integral
  `1`, it is harmonic in `(x, y)` (explicit first and second partial derivatives), and
  `∫ |s|^α / (s² + y²) ds = y^(α-1) ∫ |u|^α / (u² + 1) du` for `y > 0`.

Not proved here: that `K_ij` is the matrix of second derivatives of `(2π)⁻¹ log |z|`, the
differentiation of the Poisson integral under the integral sign (Mathlib proves it as
`hasDerivAt_circleAverage_herglotzRieszKernel_smul`), and finiteness of
`∫ |u|^α / (u² + 1) du` for `0 < α < 1`. In Lean `a / 0 = 0` and `log 0 = 0`; statements
note where a hypothesis is used.
-/

open MeasureTheory

namespace RicciFlow.Analysis.HalfDiskKernels

/-! ## Centre derivative of the Poisson kernel -/

/-- For a rim point `ζ ≠ 0`, the Herglotz–Riesz kernel `H(w) = (ζ + w)/(ζ - w)` (Mathlib's
`herglotzRieszKernel 0 w ζ`) has complex derivative `2/ζ` at the centre `w = 0`, and
`H(0) = 1`. The hypothesis `ζ ≠ 0` keeps the denominator `ζ - w` nonzero at `w = 0`.
Since `Re H` is the Poisson kernel, the real gradient of the Poisson kernel at the centre is
the conjugate of `2/ζ`, viewed as a vector in `ℝ²`. -/
theorem hasDerivAt_herglotzRieszKernel_zero {ζ : ℂ} (hζ : ζ ≠ 0) :
    HasDerivAt (fun w : ℂ => herglotzRieszKernel 0 w ζ) (2 / ζ) 0 ∧
      herglotzRieszKernel 0 0 ζ = 1 := by
  have hfun : (fun w : ℂ => herglotzRieszKernel 0 w ζ) = fun w => (ζ + w) / (ζ - w) := by
    funext w
    simp [herglotzRieszKernel_def]
  have h : HasDerivAt (fun w : ℂ => (ζ + w) / (ζ - w))
      ((1 * (ζ - 0) - (ζ + 0) * (-1)) / (ζ - 0) ^ 2) 0 :=
    ((hasDerivAt_id' (0 : ℂ)).const_add ζ).div ((hasDerivAt_id' (0 : ℂ)).const_sub ζ)
      (by simpa using hζ)
  refine ⟨?_, ?_⟩
  · rw [hfun]
    convert h using 1
    field_simp
    ring
  · simp [herglotzRieszKernel_def, hζ]

/-- On the circle of radius `ρ`, the centre derivative `2/ζ` at `ζ = ρ e^{iθ}` equals
`(2/ρ) e^{-iθ}`. No hypothesis is needed: for `ρ = 0` both sides are `0` in Lean. -/
theorem two_div_rim (ρ θ : ℝ) :
    2 / ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      ((2 / ρ : ℝ) : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
  rw [div_eq_mul_inv, mul_inv, Complex.exp_neg]
  push_cast
  ring

/-- The circle average of `e^{iθ}` is zero: `∫₀^{2π} e^{iθ} dθ = 0`. -/
theorem integral_exp_mul_I :
    (∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp ((θ : ℂ) * Complex.I)) = 0 := by
  simp_rw [mul_comm _ Complex.I]
  rw [integral_exp_mul_complex Complex.I_ne_zero]
  have h1 : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring]
    exact Complex.exp_two_pi_mul_I
  rw [h1]
  simp

/-- The circle average of `e^{-iθ}` is zero (the conjugate of `integral_exp_mul_I`). -/
theorem integral_exp_neg_mul_I :
    (∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp (-((θ : ℂ) * Complex.I))) = 0 := by
  have hrw : ∀ θ : ℝ, -((θ : ℂ) * Complex.I) = -Complex.I * θ := fun θ => by ring
  simp_rw [hrw]
  rw [integral_exp_mul_complex (neg_ne_zero.mpr Complex.I_ne_zero)]
  have h1 : Complex.exp (-Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [show -Complex.I * ((2 * Real.pi : ℝ) : ℂ) = -(2 * Real.pi * Complex.I) by
        push_cast; ring,
      Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  rw [h1]
  simp

/-- `|e^{-iθ}| = 1`. -/
theorem norm_exp_neg_mul_I (θ : ℝ) : ‖Complex.exp (-((θ : ℂ) * Complex.I))‖ = 1 := by
  rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

/-- **Centre gradient bound.** Let `g` be continuous boundary data on the circle of radius
`ρ > 0` and suppose `|g(θ) - c| ≤ m` for all `θ`. Then
`‖(2π)⁻¹ ∫₀^{2π} (2/ζ(θ)) g(θ) dθ‖ ≤ 2m/ρ`, where `ζ(θ) = ρ e^{iθ}`. The left side is the
centre derivative of the Poisson extension of `g` (Mathlib differentiates under the integral
sign; that step is not repeated here). The constant `c` may be subtracted because the circle
average of `2/ζ = (2/ρ) e^{-iθ}` is zero; continuity of `g` makes both pieces integrable.
Then `|2/ζ| = 2/ρ` uses `ρ > 0`, and the hypothesis `|g - c| ≤ m` bounds the integrand. -/
theorem norm_centre_gradient_le {ρ c m : ℝ} {g : ℝ → ℝ} (hρ : 0 < ρ) (hg : Continuous g)
    (hb : ∀ θ, |g θ - c| ≤ m) :
    ‖((2 * Real.pi)⁻¹ : ℂ) *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          2 / ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * (g θ : ℂ)‖ ≤ 2 * m / ρ := by
  have key : ∀ θ : ℝ, 2 / ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * (g θ : ℂ) =
      ((2 / ρ : ℝ) : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) * ((g θ - c : ℝ) : ℂ) +
        ((2 / ρ * c : ℝ) : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
    intro θ
    rw [two_div_rim]
    push_cast
    ring
  have hc1 : Continuous fun θ : ℝ =>
      ((2 / ρ : ℝ) : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) * ((g θ - c : ℝ) : ℂ) := by
    fun_prop
  have hc2 : Continuous fun θ : ℝ =>
      ((2 / ρ * c : ℝ) : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
    fun_prop
  simp_rw [key]
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_exp_neg_mul_I, mul_zero, add_zero]
  have hbd : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
      ‖((2 / ρ : ℝ) : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) * ((g θ - c : ℝ) : ℂ)‖ ≤
        2 / ρ * m := by
    intro θ _
    rw [norm_mul, norm_mul, norm_exp_neg_mul_I, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 / ρ),
      mul_one]
    exact mul_le_mul_of_nonneg_left (hb θ) (by positivity)
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [sub_zero, abs_of_pos hpi] at hI
  have hn : ‖((2 * Real.pi)⁻¹ : ℂ)‖ = (2 * Real.pi)⁻¹ := by
    rw [show ((2 * Real.pi)⁻¹ : ℂ) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [norm_mul, hn]
  calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..2 * Real.pi,
          ((2 / ρ : ℝ) : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) * ((g θ - c : ℝ) : ℂ)‖
      ≤ (2 * Real.pi)⁻¹ * (2 / ρ * m * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ = 2 * m / ρ := by field_simp

/-! ## The Green function vanishes on the rim -/

/-- **Rim identity.** If `|x| = ρ` then `|ρ² - z̄x| = ρ |x - z|` for every `z`. Squaring,
both sides equal `ρ⁴ - 2ρ² Re(z̄x) + ρ²|z|²`; the hypothesis `|x| = ρ` turns `|z|²|x|²`
into `ρ²|z|²` (and gives `ρ ≥ 0`). -/
theorem norm_rim {ρ : ℝ} {x z : ℂ} (hx : ‖x‖ = ρ) :
    ‖(ρ : ℂ) ^ 2 - (starRingEnd ℂ) z * x‖ = ρ * ‖x - z‖ := by
  have hρ : 0 ≤ ρ := hx ▸ norm_nonneg x
  have hx2 : x.re * x.re + x.im * x.im = ρ ^ 2 := by
    rw [← hx, Complex.sq_norm, Complex.normSq_apply]
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [pow_two, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination (z.re * z.re + z.im * z.im - ρ * ρ) * hx2

/-- **The Dirichlet Green function of the disk vanishes on the rim.** For `ρ > 0`, `|x| = ρ`
and `z ≠ x`, the ratio `|ρ² - z̄x| / (ρ|x - z|)` is `1`, so
`G(x,z) = (2π)⁻¹ log(|ρ² - z̄x| / (ρ|x - z|)) = 0`. The hypotheses `ρ > 0` and `z ≠ x`
make the denominator `ρ|x - z|` nonzero. -/
theorem diskGreen_rim {ρ : ℝ} {x z : ℂ} (hρ : 0 < ρ) (hx : ‖x‖ = ρ) (hzx : z ≠ x) :
    ‖(ρ : ℂ) ^ 2 - (starRingEnd ℂ) z * x‖ / (ρ * ‖x - z‖) = 1 ∧
      (2 * Real.pi)⁻¹ *
          Real.log (‖(ρ : ℂ) ^ 2 - (starRingEnd ℂ) z * x‖ / (ρ * ‖x - z‖)) = 0 := by
  have hne : ρ * ‖x - z‖ ≠ 0 :=
    mul_ne_zero hρ.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzx.symm))
  rw [norm_rim hx, div_self hne]
  exact ⟨rfl, by rw [Real.log_one, mul_zero]⟩

/-! ## The constant `2ρ/3` in the interior gradient bound -/

/-- `∫₀^ρ (1 - r²/ρ²) dr = 2ρ/3`. No hypothesis is needed: for `ρ = 0` both sides are `0`. -/
theorem integral_one_sub_sq_div_sq (ρ : ℝ) :
    (∫ r in (0 : ℝ)..ρ, (1 - r ^ 2 / ρ ^ 2)) = 2 * ρ / 3 := by
  rcases eq_or_ne ρ 0 with rfl | hρ
  · simp
  have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 ρ := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun r : ℝ => r ^ 2 / ρ ^ 2) volume 0 ρ :=
    (by fun_prop : Continuous fun r : ℝ => r ^ 2 / ρ ^ 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_div, integral_pow]
  simp
  field_simp
  ring

/-- **Polar density of the Green-function gradient.** For `0 < r ≤ ρ`,
`(2π)⁻¹ (1/r - r/ρ²) · r · 2π = 1 - r²/ρ² ≥ 0`. Here `(2π)⁻¹ (1/r - r/ρ²)` is
`|∇_x G(0,z)|` at `|z| = r < ρ` (the gradient in the first variable `x`, with `z` fixed; the
gradient in `z` is `(2π)⁻¹/r`), and `r · 2π` is the length of the circle of radius `r`.
The hypothesis `r > 0` lets `r` cancel; `r ≤ ρ` gives the sign. Integrating in `r` with
`integral_one_sub_sq_div_sq` yields `2ρ/3`. -/
theorem polar_integrand {r ρ : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) :
    (2 * Real.pi)⁻¹ * (1 / r - r / ρ ^ 2) * r * (2 * Real.pi) = 1 - r ^ 2 / ρ ^ 2 ∧
      0 ≤ 1 - r ^ 2 / ρ ^ 2 := by
  have hρ : 0 < ρ := hr.trans_le hrρ
  refine ⟨?_, ?_⟩
  · field_simp
  · rw [sub_nonneg, div_le_one (by positivity)]
    exact pow_le_pow_left₀ hr.le hrρ 2

/-! ## Kernel cancellation -/

/-- On the circle, `∫₀^{2π} cos² = ∫₀^{2π} sin² = π` and `∫₀^{2π} cos · sin = 0`: the circle
average of `z_i z_j / |z|²` is `δ_ij / 2`. -/
theorem circle_trig :
    (∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos θ ^ 2) = Real.pi ∧
      (∫ θ in (0 : ℝ)..2 * Real.pi, Real.sin θ ^ 2) = Real.pi ∧
        (∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos θ * Real.sin θ) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_cos_sq]
    simp only [Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
    ring
  · rw [integral_sin_sq]
    simp only [Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
    ring
  · simp_rw [mul_comm (Real.cos _)]
    rw [integral_sin_mul_cos₁]
    simp only [Real.sin_two_pi, Real.sin_zero]
    ring

/-- The second-derivative kernel of the logarithmic potential on `ℝ²`:
`K_ij(z) = (δ_ij |z|² - 2 z_i z_j) / (2π |z|⁴)`. Away from `0` this is the matrix of second
derivatives of `Γ(z) = (2π)⁻¹ log |z|` (not proved here). At `z = 0` Lean's convention gives
`K_ij(0) = 0`. -/
noncomputable def secondDerivKernel (i j : Fin 2) (z : Fin 2 → ℝ) : ℝ :=
  ((if i = j then 1 else 0) * (z 0 ^ 2 + z 1 ^ 2) - 2 * z i * z j) /
    (2 * Real.pi * (z 0 ^ 2 + z 1 ^ 2) ^ 2)

/-- `K` is trace free: `K_00 + K_11 = 0` (the numerators add to `2|z|² - 2|z|² = 0`). -/
theorem secondDerivKernel_trace (z : Fin 2 → ℝ) :
    secondDerivKernel 0 0 z + secondDerivKernel 1 1 z = 0 := by
  simp only [secondDerivKernel, ite_true]
  ring

/-- An auxiliary circle integral: `∫₀^{2π} (a + b cos² + c sin² + d cos sin) = 2πa + π(b+c)`. -/
theorem integral_trig_comb (a b c d : ℝ) :
    (∫ θ in (0 : ℝ)..2 * Real.pi,
        (a + b * Real.cos θ ^ 2 + c * Real.sin θ ^ 2 + d * (Real.cos θ * Real.sin θ))) =
      2 * Real.pi * a + Real.pi * (b + c) := by
  obtain ⟨h1, h2, h3⟩ := circle_trig
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h1, h2, h3]
  · simp
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- Evaluate a circle average of `K_ij` once the integrand is written in trigonometric form. -/
theorem integral_of_trig_form {r : ℝ} (f : ℝ → ℝ) (a b c d : ℝ)
    (hf : ∀ θ, f θ = (2 * Real.pi * r ^ 2)⁻¹ *
      (a + b * Real.cos θ ^ 2 + c * Real.sin θ ^ 2 + d * (Real.cos θ * Real.sin θ))) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, f θ) =
      (2 * Real.pi * r ^ 2)⁻¹ * (2 * Real.pi * a + Real.pi * (b + c)) := by
  simp_rw [hf]
  rw [intervalIntegral.integral_const_mul, integral_trig_comb]

/-- **Kernel cancellation.** For every radius `r` and indices `i, j`, the circle average of
`K_ij` vanishes: `∫₀^{2π} K_ij(r cos θ, r sin θ) dθ = 0`. For `r ≠ 0`,
`K_ij = (2πr²)⁻¹ (δ_ij - 2 u_i u_j)` with `u = (cos θ, sin θ)`, and `circle_trig` gives
`∫ (δ_ij - 2u_iu_j) = 2πδ_ij - 2πδ_ij = 0`. For `r = 0` the integrand is `0` by Lean's
convention. This cancellation, together with Hölder continuity of `F`, is what makes the
principal value of `K * F` finite even though `|K| ∼ 1/(2π|z|²)` is not integrable near `0`:
the circle cancellation lets one subtract `F(x)`, and for `F ∈ C^α` the residual radial bound is
`C r^{α-1}`, integrable for `α > 0`. -/
theorem secondDerivKernel_circleAverage (r : ℝ) (i j : Fin 2) :
    (∫ θ in (0 : ℝ)..2 * Real.pi,
        secondDerivKernel i j ![r * Real.cos θ, r * Real.sin θ]) = 0 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [secondDerivKernel]
  have hs : ∀ θ : ℝ, (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    intro θ
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
  have hpi := Real.pi_pos.ne'
  have k : ∀ (i j : Fin 2) (a b c d : ℝ),
      (∀ θ : ℝ, secondDerivKernel i j ![r * Real.cos θ, r * Real.sin θ] =
        (2 * Real.pi * r ^ 2)⁻¹ *
          (a + b * Real.cos θ ^ 2 + c * Real.sin θ ^ 2 + d * (Real.cos θ * Real.sin θ))) →
      2 * Real.pi * a + Real.pi * (b + c) = 0 →
      (∫ θ in (0 : ℝ)..2 * Real.pi,
        secondDerivKernel i j ![r * Real.cos θ, r * Real.sin θ]) = 0 := by
    intro i j a b c d hf habc
    rw [integral_of_trig_form _ a b c d hf, habc, mul_zero]
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  fin_cases i <;> fin_cases j
  · refine k 0 0 1 (-2) 0 0 (fun θ => ?_) (by ring)
    change ((if (0 : Fin 2) = 0 then 1 else 0) * ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) -
        2 * (r * Real.cos θ) * (r * Real.cos θ)) /
        (2 * Real.pi * ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) ^ 2) = _
    simp only [eq_self, ite_true, hs]
    field_simp
    ring
  · refine k 0 1 0 0 0 (-2) (fun θ => ?_) (by ring)
    change ((if (0 : Fin 2) = 1 then 1 else 0) * ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) -
        2 * (r * Real.cos θ) * (r * Real.sin θ)) /
        (2 * Real.pi * ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) ^ 2) = _
    simp only [h01, ite_false, hs]
    field_simp
    ring
  · refine k 1 0 0 0 0 (-2) (fun θ => ?_) (by ring)
    change ((if (1 : Fin 2) = 0 then 1 else 0) * ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) -
        2 * (r * Real.sin θ) * (r * Real.cos θ)) /
        (2 * Real.pi * ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) ^ 2) = _
    simp only [h10, ite_false, hs]
    field_simp
    ring
  · refine k 1 1 1 0 (-2) 0 (fun θ => ?_) (by ring)
    change ((if (1 : Fin 2) = 1 then 1 else 0) * ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) -
        2 * (r * Real.sin θ) * (r * Real.sin θ)) /
        (2 * Real.pi * ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) ^ 2) = _
    simp only [eq_self, ite_true, hs]
    field_simp
    ring

/-- **Unit flux of the logarithmic potential.** For `ε > 0`, the flux of the field
`z / (2π|z|²)` (the gradient of `(2π)⁻¹ log |z|`) through the circle of radius `ε` is `1`:
with `z = ε(cos θ, sin θ)` and outward normal `(cos θ, sin θ)`, the normal component is
`1/(2πε)` and the length element is `ε dθ`. This gives `ΔΓ = δ₀`. The hypothesis `ε > 0`
makes `|z|² = ε² ≠ 0`. -/
theorem log_flux {ε : ℝ} (hε : 0 < ε) :
    (∫ θ in (0 : ℝ)..2 * Real.pi,
        (ε * Real.cos θ * Real.cos θ + ε * Real.sin θ * Real.sin θ) /
          (2 * Real.pi * ((ε * Real.cos θ) ^ 2 + (ε * Real.sin θ) ^ 2)) * ε) = 1 := by
  have hpt : ∀ θ : ℝ, (ε * Real.cos θ * Real.cos θ + ε * Real.sin θ * Real.sin θ) /
      (2 * Real.pi * ((ε * Real.cos θ) ^ 2 + (ε * Real.sin θ) ^ 2)) * ε =
        (2 * Real.pi)⁻¹ := by
    intro θ
    have h1 : ε * Real.cos θ * Real.cos θ + ε * Real.sin θ * Real.sin θ = ε := by
      linear_combination ε * Real.sin_sq_add_cos_sq θ
    have h2 : (ε * Real.cos θ) ^ 2 + (ε * Real.sin θ) ^ 2 = ε ^ 2 := by
      linear_combination ε ^ 2 * Real.sin_sq_add_cos_sq θ
    rw [h1, h2]
    field_simp
  simp_rw [hpt]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

/-- `ε log ε → 0` as `ε → 0⁺`: the boundary term of the small circle in Green's identity for
`(2π)⁻¹ log |z|` vanishes. -/
theorem tendsto_mul_log :
    Filter.Tendsto (fun ε : ℝ => ε * Real.log ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h :=
    (Real.continuous_mul_log.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simpa using h

/-! ## The half-plane Poisson kernel -/

/-- **Total mass.** For `y > 0`, `∫_ℝ y / (π (x² + y²)) dx = 1`. Substituting `x = y u`
reduces it to `∫ (1 + u²)⁻¹ du = π` (Mathlib's `integral_univ_inv_one_add_sq`); `y > 0`
gives `|y| = y` and a nonzero denominator. -/
theorem halfPlane_integral {y : ℝ} (hy : 0 < y) :
    (∫ x : ℝ, y / (Real.pi * (x ^ 2 + y ^ 2))) = 1 := by
  have hpi := Real.pi_pos.ne'
  have hfun : (fun x : ℝ => y / (Real.pi * (x ^ 2 + y ^ 2))) =
      fun x => (Real.pi * y)⁻¹ * (1 + (x / y) ^ 2)⁻¹ := by
    funext x
    have hxy : x ^ 2 + y ^ 2 ≠ 0 := by positivity
    have hxy' : y ^ 2 + x ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have h := Measure.integral_comp_div (fun u : ℝ => (1 + u ^ 2)⁻¹) y
  rw [hfun, integral_const_mul, h, integral_univ_inv_one_add_sq, smul_eq_mul, abs_of_pos hy]
  field_simp

/-- **Harmonicity of the half-plane Poisson kernel.** For `y > 0` and every `x`, with
`P(x,y) = y / (π (x² + y²))`:
`∂ₓP = -2xy / (π(x²+y²)²)`, `∂ₓ²P = (6x²y - 2y³) / (π(x²+y²)³)`,
`∂ᵧP = (x² - y²) / (π(x²+y²)²)`, `∂ᵧ²P = (2y³ - 6x²y) / (π(x²+y²)³)`,
and `∂ₓ²P + ∂ᵧ²P = 0`. The hypothesis `y > 0` makes `x² + y² ≠ 0`. -/
theorem halfPlane_laplace {x y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x' : ℝ => y / (Real.pi * (x' ^ 2 + y ^ 2)))
        (-(2 * x * y) / (Real.pi * (x ^ 2 + y ^ 2) ^ 2)) x ∧
      HasDerivAt (fun x' : ℝ => -(2 * x' * y) / (Real.pi * (x' ^ 2 + y ^ 2) ^ 2))
        ((6 * x ^ 2 * y - 2 * y ^ 3) / (Real.pi * (x ^ 2 + y ^ 2) ^ 3)) x ∧
      HasDerivAt (fun y' : ℝ => y' / (Real.pi * (x ^ 2 + y' ^ 2)))
        ((x ^ 2 - y ^ 2) / (Real.pi * (x ^ 2 + y ^ 2) ^ 2)) y ∧
      HasDerivAt (fun y' : ℝ => (x ^ 2 - y' ^ 2) / (Real.pi * (x ^ 2 + y' ^ 2) ^ 2))
        ((2 * y ^ 3 - 6 * x ^ 2 * y) / (Real.pi * (x ^ 2 + y ^ 2) ^ 3)) y ∧
      (6 * x ^ 2 * y - 2 * y ^ 3) / (Real.pi * (x ^ 2 + y ^ 2) ^ 3) +
          (2 * y ^ 3 - 6 * x ^ 2 * y) / (Real.pi * (x ^ 2 + y ^ 2) ^ 3) = 0 := by
  have hpi := Real.pi_pos.ne'
  have hs : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have h2x : HasDerivAt (fun x' : ℝ => x' ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have h2y : HasDerivAt (fun y' : ℝ => y' ^ 2) (2 * y) y := by
    simpa using hasDerivAt_pow 2 y
  have hDx := (h2x.add_const (y ^ 2)).const_mul Real.pi
  have hDy := (h2y.const_add (x ^ 2)).const_mul Real.pi
  have hDx2 := ((h2x.add_const (y ^ 2)).pow 2).const_mul Real.pi
  have hDy2 := ((h2y.const_add (x ^ 2)).pow 2).const_mul Real.pi
  refine ⟨?_, ?_, ?_, ?_, by ring⟩
  · convert (hasDerivAt_const x y).div hDx (mul_ne_zero hpi hs) using 1
    field_simp
    ring
  · have hN : HasDerivAt (fun x' : ℝ => -(2 * x' * y)) (-(2 * 1 * y)) x :=
      (((hasDerivAt_id' x).const_mul 2).mul_const y).neg
    convert hN.div hDx2 (mul_ne_zero hpi (pow_ne_zero 2 hs)) using 1
    norm_num
    field_simp
    ring
  · convert (hasDerivAt_id' y).div hDy (mul_ne_zero hpi hs) using 1
    field_simp
    ring
  · convert (h2y.const_sub (x ^ 2)).div hDy2 (mul_ne_zero hpi (pow_ne_zero 2 hs)) using 1
    norm_num
    field_simp
    ring

/-- **Scaling of the weighted kernel integral.** For `y > 0` and every exponent `α`,
`∫ |s|^α / (s² + y²) ds = y^(α-1) ∫ |u|^α / (u² + 1) du` (substitute `s = y u`; `y > 0`
gives `|y u|^α = y^α |u|^α` and `|y| = y`). The integrand `|u|^α / (u² + 1)` is integrable
exactly for `-1 < α < 1` (compare with `|u|^α` near `0` and `|u|^{α-2}` at infinity); for
`0 < α < 1` this gives the `y^(α-1)` growth used for Hölder data, and that finiteness is not
proved here. Lean's default value `0` applies only in the nonintegrable cases `α ≤ -1` or
`α ≥ 1`; for instance at `α = 0` the left side is `π / y`. -/
theorem halfPlane_scaling {y : ℝ} (α : ℝ) (hy : 0 < y) :
    (∫ s : ℝ, |s| ^ α / (s ^ 2 + y ^ 2)) = y ^ (α - 1) * ∫ u : ℝ, |u| ^ α / (u ^ 2 + 1) := by
  have h := Measure.integral_comp_mul_left (fun s : ℝ => |s| ^ α / (s ^ 2 + y ^ 2)) y
  have hpt : ∀ u : ℝ, |y * u| ^ α / ((y * u) ^ 2 + y ^ 2) =
      y ^ α / y ^ 2 * (|u| ^ α / (u ^ 2 + 1)) := by
    intro u
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), abs_of_pos hy]
    have hu : u ^ 2 + 1 ≠ 0 := by positivity
    field_simp
  simp_rw [hpt] at h
  rw [integral_const_mul, abs_inv, abs_of_pos hy, smul_eq_mul] at h
  have e : y ^ (α - 1) = y ^ α / y := by rw [Real.rpow_sub hy, Real.rpow_one]
  have h' : (∫ s : ℝ, |s| ^ α / (s ^ 2 + y ^ 2)) =
      y * (y ^ α / y ^ 2 * ∫ u : ℝ, |u| ^ α / (u ^ 2 + 1)) := by
    rw [h]
    field_simp
  rw [h', e]
  field_simp

end RicciFlow.Analysis.HalfDiskKernels
