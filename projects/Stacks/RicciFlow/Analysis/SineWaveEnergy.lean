/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # A single sine wave attains the exponential lower bound for the energy

Source: Geometric Analysis, Harmonic Maps, `harmonic-maps/relative.html#theorem`
("Logarithmic convexity of the energy", section "When is the exponential bound exact?").

Parametrize the unit circle by `x ∈ [0, 2π]`. For a map `u(x, t)` (or a lift of a
circle-valued map) the page uses the *energy* and the *rate of loss*
`E(t) = ½ ∫₀^{2π} (∂ₓu)² dx`, `D(t) = -E'(t)`.
For the heat flow, `D(t) = ∫₀^{2π} (∂ₜu)² dx`. Here `D` is defined by that integral
(`dissipation`), and `D = -E'` is proved for the examples below.

Fix an integer `k` and let `u(x, t) = e^{-k²t} sin(kx)` (`sineWave`).

* `sineWave_heat`: `∂ₜu = ∂ₓ²u`; both sides equal `-k² u`.
* `energy_sineWave`: `E(t) = π k² e^{-2k²t} / 2`, since `∂ₓu = k e^{-k²t} cos(kx)` and
  `∫₀^{2π} cos²(kx) dx = π` for `k ≠ 0`.
* `dissipation_sineWave`: `D(t) = 2k² E(t)`, since `∂ₜu = -k² u` and
  `∫₀^{2π} sin²(kx) dx = π` for `k ≠ 0`.
* `hasDerivAt_energy_sineWave`: `E' = -D`.
* `energy_sineWave_eq_bound`: `E(b) = E(a) exp(-(D(a)/E(a))(b - a))` for all `a, b`.
  So the page's lower bound `E(b) ≥ E(a) exp(-(D(a)/E(a))(b - a))` is an equality.
  (For `k = 0` both sides vanish.)

Adding a winding `m ∈ ℤ` gives `u(x, t) = m x + e^{-k²t} sin(kx)` (`windingWave`), the lift of
a circle-valued map of degree `m`. It still solves the heat equation (`windingWave_heat`).
The cross term `2mk e^{-k²t} ∫₀^{2π} cos(kx) dx` vanishes over a full period, so
`E = π m² + π k² e^{-2k²t}/2` (`energy_windingWave`), while `∂ₜu` and hence `D` are unchanged
(`dissipation_windingWave`), and still `E' = -D` (`hasDerivAt_energy_windingWave`).
For `m ≠ 0` and `k ≠ 0` the fractional rate `D/E` is strictly decreasing
(`strictAnti_dissipation_div_energy_windingWave`), so it is no longer constant.
-/

namespace RicciFlow.Analysis.SineWaveEnergy

open Real

/-- The decaying sine wave `u(x, t) = e^{-k²t} sin(kx)` on the circle `x ∈ [0, 2π]`, for an
integer frequency `k`. It solves the heat equation `∂ₜu = ∂ₓ²u` (`sineWave_heat`). -/
noncomputable def sineWave (k : ℤ) (x t : ℝ) : ℝ :=
  Real.exp (-(k : ℝ) ^ 2 * t) * Real.sin (k * x)

/-- The sine wave with a winding: `u(x, t) = m x + e^{-k²t} sin(kx)`, for integers `m, k`.
Since `u(x + 2π, t) = u(x, t) + 2πm`, this is the lift of a circle-valued map of degree `m`. -/
noncomputable def windingWave (m k : ℤ) (x t : ℝ) : ℝ :=
  m * x + sineWave k x t

/-- The energy `E(t) = ½ ∫₀^{2π} (∂ₓu(x, t))² dx` of a map `u(x, t)` (given by `u x t`) on the
circle parametrized by `x ∈ [0, 2π]`. The factor `½` is the page's normalization. -/
noncomputable def energy (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x in 0..2 * π, deriv (fun y => u y t) x ^ 2) / 2

/-- The dissipation `D(t) = ∫₀^{2π} (∂ₜu(x, t))² dx` of a map `u(x, t)`, the integral of the
squared velocity. For the heat flow this is the rate of loss `-E'(t)` of the energy. -/
noncomputable def dissipation (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in 0..2 * π, deriv (fun s => u x s) t ^ 2

/-! ### Derivatives -/

private lemma hasDerivAt_x_sineWave (k : ℤ) (x t : ℝ) :
    HasDerivAt (fun y => sineWave k y t)
      (Real.exp (-(k : ℝ) ^ 2 * t) * (Real.cos (k * x) * k)) x := by
  have h := (((hasDerivAt_id' (x := x)).const_mul (k : ℝ)).sin).const_mul
    (Real.exp (-(k : ℝ) ^ 2 * t))
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_t_sineWave (k : ℤ) (x t : ℝ) :
    HasDerivAt (fun s => sineWave k x s) (-(k : ℝ) ^ 2 * sineWave k x t) t := by
  have h := (((hasDerivAt_id' (x := t)).const_mul (-(k : ℝ) ^ 2)).exp).mul_const
    (Real.sin (k * x))
  exact h.congr_deriv (by simp only [sineWave]; ring)

private lemma deriv_x_sineWave (k : ℤ) (t : ℝ) :
    deriv (fun y => sineWave k y t) =
      fun x => Real.exp (-(k : ℝ) ^ 2 * t) * (Real.cos (k * x) * k) :=
  funext fun x => (hasDerivAt_x_sineWave k x t).deriv

private lemma deriv_t_sineWave (k : ℤ) (x : ℝ) :
    deriv (fun s => sineWave k x s) = fun t => -(k : ℝ) ^ 2 * sineWave k x t :=
  funext fun t => (hasDerivAt_t_sineWave k x t).deriv

private lemma hasDerivAt_xx_sineWave (k : ℤ) (x t : ℝ) :
    HasDerivAt (fun x => Real.exp (-(k : ℝ) ^ 2 * t) * (Real.cos (k * x) * k))
      (-(k : ℝ) ^ 2 * sineWave k x t) x := by
  have h := ((((hasDerivAt_id' (x := x)).const_mul (k : ℝ)).cos).mul_const (k : ℝ)).const_mul
    (Real.exp (-(k : ℝ) ^ 2 * t))
  exact h.congr_deriv (by simp only [sineWave]; ring)

/-- The sine wave solves the heat equation: `∂ₜu = ∂ₓ²u`, both sides being `-k² u`. -/
theorem sineWave_heat (k : ℤ) (x t : ℝ) :
    deriv (fun s => sineWave k x s) t = deriv (fun y => deriv (fun z => sineWave k z t) y) x := by
  rw [deriv_t_sineWave, deriv_x_sineWave, (hasDerivAt_xx_sineWave k x t).deriv]

private lemma deriv_x_windingWave (m k : ℤ) (t : ℝ) :
    deriv (fun y => windingWave m k y t) =
      fun x => (m : ℝ) + Real.exp (-(k : ℝ) ^ 2 * t) * (Real.cos (k * x) * k) := by
  funext x
  have h := ((hasDerivAt_id' (x := x)).const_mul (m : ℝ)).add (hasDerivAt_x_sineWave k x t)
  exact (h.congr_deriv (by ring)).deriv

private lemma deriv_t_windingWave (m k : ℤ) (x : ℝ) :
    deriv (fun s => windingWave m k x s) = deriv (fun s => sineWave k x s) := by
  funext t
  have h : HasDerivAt (fun s => windingWave m k x s) (-(k : ℝ) ^ 2 * sineWave k x t) t :=
    ((hasDerivAt_const t ((m : ℝ) * x)).add (hasDerivAt_t_sineWave k x t)).congr_deriv
      (zero_add _)
  rw [h.deriv, (hasDerivAt_t_sineWave k x t).deriv]

/-- The wound sine wave also solves the heat equation `∂ₜu = ∂ₓ²u`: the linear term `m x` has
zero second derivative in `x` and does not depend on `t`. -/
theorem windingWave_heat (m k : ℤ) (x t : ℝ) :
    deriv (fun s => windingWave m k x s) t =
      deriv (fun y => deriv (fun z => windingWave m k z t) y) x := by
  have h : HasDerivAt (fun y => (m : ℝ) + Real.exp (-(k : ℝ) ^ 2 * t) * (Real.cos (k * y) * k))
      (-(k : ℝ) ^ 2 * sineWave k x t) x :=
    ((hasDerivAt_const x (m : ℝ)).add (hasDerivAt_xx_sineWave k x t)).congr_deriv (zero_add _)
  rw [deriv_t_windingWave, (hasDerivAt_t_sineWave k x t).deriv, deriv_x_windingWave, h.deriv]

/-! ### Integrals over one period -/

private lemma sin_int_mul_two_pi (k : ℤ) : Real.sin (k * (2 * π)) = 0 := by
  rw [show (k : ℝ) * (2 * π) = ((2 * k : ℤ) : ℝ) * π by push_cast; ring]
  exact Real.sin_int_mul_pi _

/-- `k ∫₀^{2π} cos(kx) dx = 0`: the integral of `cos(kx)` over a period vanishes for `k ≠ 0`,
and the factor `k` vanishes for `k = 0`. -/
private lemma mul_integral_cos (k : ℤ) :
    (k : ℝ) * ∫ x in 0..2 * π, Real.cos (k * x) = 0 := by
  by_cases hk : k = 0
  · simp [hk]
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  rw [intervalIntegral.integral_comp_mul_left (fun y => Real.cos y) hk', integral_cos,
    sin_int_mul_two_pi]
  simp

private lemma integral_sq_mul_cos_sq (k : ℤ) :
    ∫ x in 0..2 * π, (k : ℝ) ^ 2 * Real.cos (k * x) ^ 2 = π * k ^ 2 := by
  rw [intervalIntegral.integral_const_mul]
  by_cases hk : k = 0
  · simp [hk]
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  rw [intervalIntegral.integral_comp_mul_left (fun y => Real.cos y ^ 2) hk', integral_cos_sq,
    sin_int_mul_two_pi]
  simp only [mul_zero, Real.sin_zero, smul_eq_mul]
  field_simp
  ring

private lemma integral_sq_mul_sin_sq (k : ℤ) :
    ∫ x in 0..2 * π, (k : ℝ) ^ 2 * Real.sin (k * x) ^ 2 = π * k ^ 2 := by
  rw [intervalIntegral.integral_const_mul]
  by_cases hk : k = 0
  · simp [hk]
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  rw [intervalIntegral.integral_comp_mul_left (fun y => Real.sin y ^ 2) hk', integral_sin_sq,
    sin_int_mul_two_pi]
  simp only [mul_zero, Real.sin_zero, smul_eq_mul]
  field_simp
  ring

private lemma exp_sq (k : ℤ) (t : ℝ) :
    Real.exp (-(k : ℝ) ^ 2 * t) ^ 2 = Real.exp (-2 * k ^ 2 * t) := by
  rw [sq, ← Real.exp_add]
  congr 1
  ring

/-! ### Energy and dissipation of the sine wave -/

/-- The energy of the sine wave is `E(t) = π k² e^{-2k²t} / 2`. Here `∂ₓu = k e^{-k²t} cos(kx)`
and `∫₀^{2π} cos²(kx) dx = π` for `k ≠ 0`; for `k = 0` both sides vanish. -/
theorem energy_sineWave (k : ℤ) (t : ℝ) :
    energy (sineWave k) t = π * k ^ 2 * Real.exp (-2 * k ^ 2 * t) / 2 := by
  have h : ∫ x in 0..2 * π, deriv (fun y => sineWave k y t) x ^ 2 =
      ∫ x in 0..2 * π, Real.exp (-(k : ℝ) ^ 2 * t) ^ 2 * ((k : ℝ) ^ 2 * Real.cos (k * x) ^ 2) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [deriv_x_sineWave]
    ring
  rw [energy, h, intervalIntegral.integral_const_mul, integral_sq_mul_cos_sq, exp_sq]
  ring

/-- The dissipation of the sine wave is `D(t) = 2k² E(t) = π k⁴ e^{-2k²t}`. Here
`∂ₜu = -k² u` and `∫₀^{2π} sin²(kx) dx = π` for `k ≠ 0`. -/
theorem dissipation_sineWave (k : ℤ) (t : ℝ) :
    dissipation (sineWave k) t = 2 * k ^ 2 * energy (sineWave k) t := by
  have h : ∫ x in 0..2 * π, deriv (fun s => sineWave k x s) t ^ 2 =
      ∫ x in 0..2 * π, ((k : ℝ) ^ 2 * Real.exp (-(k : ℝ) ^ 2 * t) ^ 2) *
        ((k : ℝ) ^ 2 * Real.sin (k * x) ^ 2) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [deriv_t_sineWave]
    simp only [sineWave]
    ring
  rw [dissipation, h, intervalIntegral.integral_const_mul, integral_sq_mul_sin_sq, exp_sq,
    energy_sineWave]
  ring

/-- The rate of loss of the sine wave's energy is the dissipation: `E'(t) = -D(t)`. -/
theorem hasDerivAt_energy_sineWave (k : ℤ) (t : ℝ) :
    HasDerivAt (energy (sineWave k)) (-dissipation (sineWave k) t) t := by
  have hE : energy (sineWave k) = fun s => π * k ^ 2 * Real.exp (-2 * k ^ 2 * s) / 2 :=
    funext (energy_sineWave k)
  rw [dissipation_sineWave, energy_sineWave, hE]
  have h := ((((hasDerivAt_id' (x := t)).const_mul (-2 * (k : ℝ) ^ 2)).exp).const_mul
    (π * (k : ℝ) ^ 2)).div_const 2
  exact h.congr_deriv (by ring)

/-- The sine wave attains the page's exponential lower bound with equality: for all times
`a, b`, `E(b) = E(a) exp(-(D(a)/E(a))(b - a))`. For `k ≠ 0` we have `E(a) > 0` and
`D(a)/E(a) = 2k²`; for `k = 0` the energy vanishes identically. -/
theorem energy_sineWave_eq_bound (k : ℤ) (a b : ℝ) :
    energy (sineWave k) b = energy (sineWave k) a *
      Real.exp (-(dissipation (sineWave k) a / energy (sineWave k) a) * (b - a)) := by
  by_cases hk : k = 0
  · simp [energy_sineWave, hk]
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hEa : energy (sineWave k) a ≠ 0 := by
    rw [energy_sineWave]
    positivity
  have hq : dissipation (sineWave k) a / energy (sineWave k) a = 2 * k ^ 2 := by
    rw [dissipation_sineWave]
    field_simp
  have hx : Real.exp (-2 * k ^ 2 * b) =
      Real.exp (-2 * k ^ 2 * a) * Real.exp (-(2 * (k : ℝ) ^ 2) * (b - a)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hq, energy_sineWave, energy_sineWave, hx]
  ring

/-! ### Adding a winding -/

/-- Adding a winding `m` adds `π m²` to the energy: `E_m(t) = π m² + π k² e^{-2k²t}/2`. The
cross term `m k e^{-k²t} ∫₀^{2π} cos(kx) dx` vanishes over a full period. -/
theorem energy_windingWave (m k : ℤ) (t : ℝ) :
    energy (windingWave m k) t = π * m ^ 2 + energy (sineWave k) t := by
  have h : ∫ x in 0..2 * π, deriv (fun y => windingWave m k y t) x ^ 2 =
      ∫ x in 0..2 * π, ((m : ℝ) ^ 2 +
        (2 * m * Real.exp (-(k : ℝ) ^ 2 * t)) * ((k : ℝ) * Real.cos (k * x)) +
        Real.exp (-(k : ℝ) ^ 2 * t) ^ 2 * ((k : ℝ) ^ 2 * Real.cos (k * x) ^ 2)) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [deriv_x_windingWave]
    ring
  have hi1 : IntervalIntegrable (fun x : ℝ => (m : ℝ) ^ 2 +
      (2 * m * Real.exp (-(k : ℝ) ^ 2 * t)) * ((k : ℝ) * Real.cos (k * x)))
      MeasureTheory.volume 0 (2 * π) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x : ℝ =>
      Real.exp (-(k : ℝ) ^ 2 * t) ^ 2 * ((k : ℝ) ^ 2 * Real.cos (k * x) ^ 2))
      MeasureTheory.volume 0 (2 * π) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun x : ℝ =>
      (2 * m * Real.exp (-(k : ℝ) ^ 2 * t)) * ((k : ℝ) * Real.cos (k * x)))
      MeasureTheory.volume 0 (2 * π) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hc : ∫ x in 0..2 * π,
      (2 * m * Real.exp (-(k : ℝ) ^ 2 * t)) * ((k : ℝ) * Real.cos (k * x)) = 0 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      mul_integral_cos, mul_zero]
  rw [energy, h, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_add intervalIntegrable_const hi3, hc,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_sq_mul_cos_sq, exp_sq, energy_sineWave, smul_eq_mul]
  ring

/-- Adding a winding leaves the velocity `∂ₜu`, hence the dissipation, unchanged. -/
theorem dissipation_windingWave (m k : ℤ) (t : ℝ) :
    dissipation (windingWave m k) t = dissipation (sineWave k) t := by
  simp only [dissipation, deriv_t_windingWave]

/-- For the wound sine wave the rate of loss of energy is still the dissipation:
`E_m'(t) = -D(t)`, since `E_m - E` is the constant `π m²`. -/
theorem hasDerivAt_energy_windingWave (m k : ℤ) (t : ℝ) :
    HasDerivAt (energy (windingWave m k)) (-dissipation (windingWave m k) t) t := by
  have hE : energy (windingWave m k) = fun s => π * m ^ 2 + energy (sineWave k) s :=
    funext (energy_windingWave m k)
  rw [hE, dissipation_windingWave]
  exact (hasDerivAt_energy_sineWave k t).const_add _

/-- With a nonzero winding `m` and a nonzero frequency `k`, the fractional rate of loss
`D/E = 2k² E₀ / (π m² + E₀)`, where `E₀(t) = π k² e^{-2k²t}/2` is the sine wave's energy, is
strictly decreasing in `t`: `E₀` strictly decreases and `s ↦ s / (π m² + s)` strictly increases.
Both hypotheses are needed: for `m = 0` the ratio is `2k²`, for `k = 0` it is `0`. -/
theorem strictAnti_dissipation_div_energy_windingWave {m k : ℤ} (_hm : m ≠ 0) (_hk : k ≠ 0) :
    StrictAnti (fun t => dissipation (windingWave m k) t / energy (windingWave m k) t) := by
  have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr _hm
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr _hk
  intro a b hab
  simp only [dissipation_windingWave, dissipation_sineWave, energy_windingWave]
  have hlt : energy (sineWave k) b < energy (sineWave k) a := by
    rw [energy_sineWave, energy_sineWave]
    have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
    have he : Real.exp (-2 * k ^ 2 * b) < Real.exp (-2 * k ^ 2 * a) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    have hA : (0 : ℝ) < π * k ^ 2 := by positivity
    have := mul_lt_mul_of_pos_left he hA
    linarith
  have hpb : 0 < energy (sineWave k) b := by
    rw [energy_sineWave]
    positivity
  have hc : (0 : ℝ) < 2 * k ^ 2 * (π * m ^ 2) := by positivity
  have hpa : 0 < energy (sineWave k) a := hpb.trans hlt
  rw [div_lt_div_iff₀ (add_pos (by positivity) hpb) (add_pos (by positivity) hpa)]
  nlinarith [mul_lt_mul_of_pos_left hlt hc]

end RicciFlow.Analysis.SineWaveEnergy
