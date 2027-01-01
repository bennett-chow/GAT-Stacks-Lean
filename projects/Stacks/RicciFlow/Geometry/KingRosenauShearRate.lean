/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The area observer shears the equator of the King–Rosenau sphere

Source: *Stretching at a stationary point*, Ricci Flow on Surfaces,
`riemannian-geometry/ricci-flow/surfaces/shear.html` (sections `#coefficient`, `#rates`,
`#axes`, `#fixed`).

In the area coordinates of the King–Rosenau sphere the metric is `ds² / P + 4 P dθ²`, where
`s ∈ (-1, 1)` is the area latitude (the fraction of the northern hemisphere's area between the
equator and the parallel) and, with the parameter `T > 0`,

  `P(T, s) = (cosh T - cosh (T s)) / (T sinh T)`.

Put `c = sinh (T s) / sinh T` and `R = T cosh (T s) / sinh T` (the scalar curvature `R = 2K`).
This file proves the explicit one-variable calculations behind the page:

* profile in `s`: `∂ₛ P = -c`, `∂ₛ c = R`, hence `∂ₛ² P = -R`; `P(T, 1) = 0`, `c(T, 1) = 1`
  for `T ≠ 0`; `P > 0` for `T > 0` and `|s| < 1`; the value `P(T, 0)`;
* the coefficient equation: for `T ≠ 0`, `∂_T P = -((1 - R) P - c (c - s)) / T`, and along
  the flow `T = 4 e^{-t}` the time derivative at fixed `s` is `(1 - R) P - c (c - s)`;
* the east eigenvalue `m = ½ (R - 1 + c (c - s) / P)` satisfies `∂ₜ log P = -2 m` at fixed `s`
  with `|s| < 1`;
* at the equator `s = 0`: `c = 0`, `m = (T / sinh T - 1) / 2 < 0` for `T > 0`, so the shear
  term `4 m²` is positive; and the stretch factor `λ(t) = √(P(T(t), 0) / P(4, 0))` equals
  `exp (½ ∫₀ᵗ (1 - R(T(u), 0)) du)`, is positive and satisfies `λ · λ⁻¹ = 1`.

Not proved here: that `ds² / P + 4 P dθ²` is the King–Rosenau metric, the curvature formula
`K = -P_ss / 2`, the divergence equation for the area observer, the identification of `m` with
an eigenvalue of the deformation tensor `M`, the formula `R |U|² = (R / P) (U^s)²`, and the
geometric reading of `λ` and `1 / λ` as length factors of carried vectors. Those are
geometric statements of the page; the Lean here checks the scalar identities they reduce to.
-/

namespace RicciFlow.Geometry.KingRosenauShearRate

/-- The angular metric coefficient `P(T, s) = (cosh T - cosh (T s)) / (T sinh T)` of the
King–Rosenau sphere in area coordinates, with parameter `T` and area latitude `s`.
The squared lengths of the east and north coordinate vectors are `4 P` and `1 / P`. -/
noncomputable def P (T s : ℝ) : ℝ := (Real.cosh T - Real.cosh (T * s)) / (T * Real.sinh T)

/-- The slope `c(T, s) = sinh (T s) / sinh T`; it equals `-∂ₛ P` (`hasDerivAt_P`). -/
noncomputable def c (T s : ℝ) : ℝ := Real.sinh (T * s) / Real.sinh T

/-- The scalar curvature `R(T, s) = T cosh (T s) / sinh T` (twice the Gaussian curvature);
it equals `∂ₛ c = -∂ₛ² P` (`hasDerivAt_c`, `deriv_deriv_P`). -/
noncomputable def R (T s : ℝ) : ℝ := T * Real.cosh (T * s) / Real.sinh T

/-- The King–Rosenau parameter along the normalized flow, `T(t) = 4 e^{-t}`. -/
noncomputable def kingT (t : ℝ) : ℝ := 4 * Real.exp (-t)

/-- The east eigenvalue `m = ½ (R - 1 + c (c - s) / P)` of the area observer's deformation.
At `P = 0` Lean's division gives `c (c - s) / 0 = 0`, so the formula is only meaningful for
`|s| < 1`; `hasDerivAt_log_P_time` assumes this. -/
noncomputable def eastRate (T s : ℝ) : ℝ := (1 / 2) * (R T s - 1 + c T s * (c T s - s) / P T s)

/-- The stretch factor `λ = √(P(T(t), s) / P(4, s))` of the east vector carried by the area
observer at area latitude `s`, relative to time `0` (where `T = 4`). -/
noncomputable def stretch (s t : ℝ) : ℝ := Real.sqrt (P (kingT t) s / P 4 s)

/-- `∂ₛ P = -c`, for every `T` (at `T = 0` both sides are `0` by Lean's division). -/
theorem hasDerivAt_P (T s : ℝ) : HasDerivAt (fun s => P T s) (-c T s) s := by
  rcases eq_or_ne T 0 with rfl | hT
  · simpa [P, c] using hasDerivAt_const s (0 : ℝ)
  · have h := ((((hasDerivAt_id' s).const_mul T).cosh).const_sub (Real.cosh T)).div_const
      (T * Real.sinh T)
    refine h.congr_deriv ?_
    have hs : Real.sinh T ≠ 0 := Real.sinh_ne_zero.mpr hT
    simp only [c]
    field_simp

/-- `∂ₛ c = R`, for every `T`. -/
theorem hasDerivAt_c (T s : ℝ) : HasDerivAt (fun s => c T s) (R T s) s := by
  have h := (((hasDerivAt_id' s).const_mul T).sinh).div_const (Real.sinh T)
  refine h.congr_deriv ?_
  simp only [R]
  ring

/-- `∂ₛ² P = -R`: the scalar curvature is minus the second `s`-derivative of `P`. -/
theorem deriv_deriv_P (T s : ℝ) : deriv (fun s => deriv (fun s => P T s) s) s = -R T s := by
  have h : (fun s => deriv (fun s => P T s) s) = fun s => -c T s :=
    funext fun s => (hasDerivAt_P T s).deriv
  rw [h]
  exact (hasDerivAt_c T s).neg.deriv

/-- The pole `s = 1` is where `P` vanishes. -/
theorem P_one (T : ℝ) : P T 1 = 0 := by
  simp [P]

/-- `c(T, 1) = 1`, so `∂ₛ P(T, 1) = -1`; this needs `T ≠ 0` (so `sinh T ≠ 0`). -/
theorem c_one {T : ℝ} (hT : T ≠ 0) : c T 1 = 1 := by
  rw [c, mul_one]
  exact div_self (Real.sinh_ne_zero.mpr hT)

/-- For `T > 0` and `|s| < 1`, `P(T, s) > 0`: `|T s| < T` gives `cosh (T s) < cosh T`, and
`T sinh T > 0`. -/
theorem P_pos {T s : ℝ} (hT : 0 < T) (hs : |s| < 1) : 0 < P T s := by
  unfold P
  refine div_pos (sub_pos.mpr (Real.cosh_lt_cosh.mpr ?_)) (mul_pos hT (Real.sinh_pos_iff.mpr hT))
  rw [abs_mul]
  exact mul_lt_of_lt_one_right (abs_pos.mpr hT.ne') hs

/-- The value of `P` at the equator. -/
theorem P_zero (T : ℝ) : P T 0 = (Real.cosh T - 1) / (T * Real.sinh T) := by
  simp [P]

/-- The scalar curvature at the equator, `R(T, 0) = T / sinh T`. -/
theorem R_zero (T : ℝ) : R T 0 = T / Real.sinh T := by
  simp [R]

/-- The parameter derivative of `P`: for `T ≠ 0`,
`∂_T P = -((1 - R) P - c (c - s)) / T`, i.e. `-T ∂_T P = (1 - R) P - c (c - s)`.
After clearing denominators the difference of the two sides is
`T (sinh² T - cosh² T + 1) + T (cosh² (T s) - sinh² (T s) - 1) = 0`. -/
theorem hasDerivAt_P_param {T : ℝ} (s : ℝ) (hT : T ≠ 0) :
    HasDerivAt (fun T => P T s) (-((1 - R T s) * P T s - c T s * (c T s - s)) / T) T := by
  have hs : Real.sinh T ≠ 0 := Real.sinh_ne_zero.mpr hT
  have hD : T * Real.sinh T ≠ 0 := mul_ne_zero hT hs
  have hN := (Real.hasDerivAt_cosh T).sub (((hasDerivAt_id' T).mul_const s).cosh)
  have h := hN.div ((hasDerivAt_id' T).mul (Real.hasDerivAt_sinh T)) hD
  refine h.congr_deriv ?_
  simp only [P, R, c, Pi.mul_apply, Pi.sub_apply]
  have ha := Real.cosh_sq T
  have hb := Real.cosh_sq (T * s)
  rw [← sub_eq_zero]
  have key :
      ((Real.sinh T - Real.sinh (T * s) * (1 * s)) * (T * Real.sinh T) -
          (Real.cosh T - Real.cosh (T * s)) * (1 * Real.sinh T + T * Real.cosh T)) /
          (T * Real.sinh T) ^ 2 -
        -((1 - T * Real.cosh (T * s) / Real.sinh T) *
              ((Real.cosh T - Real.cosh (T * s)) / (T * Real.sinh T)) -
            Real.sinh (T * s) / Real.sinh T * (Real.sinh (T * s) / Real.sinh T - s)) / T =
        (T * (Real.sinh T ^ 2 - Real.cosh T ^ 2 + 1) +
            T * (Real.cosh (T * s) ^ 2 - Real.sinh (T * s) ^ 2 - 1)) /
          (T ^ 2 * Real.sinh T ^ 2) := by
    field_simp
    ring
  rw [key, ha, hb]
  ring

/-- `T(t) = 4 e^{-t}` is positive. -/
theorem kingT_pos (t : ℝ) : 0 < kingT t := by
  unfold kingT
  positivity

/-- `T(0) = 4`. -/
theorem kingT_zero : kingT 0 = 4 := by
  simp [kingT]

/-- The coefficient equation (`#coefficient`): along `T = 4 e^{-t}`, at fixed area latitude `s`,
`∂ₜ P = (1 - R) P - c (c - s)`. This is the chain rule with `dT/dt = -T` applied to
`hasDerivAt_P_param`. -/
theorem hasDerivAt_P_time (s t : ℝ) :
    HasDerivAt (fun t => P (kingT t) s)
      ((1 - R (kingT t) s) * P (kingT t) s - c (kingT t) s * (c (kingT t) s - s)) t := by
  have hK0 : kingT t ≠ 0 := (kingT_pos t).ne'
  have hK : HasDerivAt kingT (-kingT t) t := by
    have h := ((hasDerivAt_neg t).exp).const_mul 4
    refine h.congr_deriv ?_
    simp only [kingT]
    ring
  have h := (hasDerivAt_P_param (T := kingT t) s hK0).comp t hK
  refine h.congr_deriv ?_
  field_simp

/-- The shear rate (`#rates`): for `|s| < 1` (so `P > 0`),
`∂ₜ log P = -2 m` at fixed `s`, where `m = eastRate = ½ (R - 1 + c (c - s) / P)`. -/
theorem hasDerivAt_log_P_time {s : ℝ} (t : ℝ) (hs : |s| < 1) :
    HasDerivAt (fun t => Real.log (P (kingT t) s)) (-2 * eastRate (kingT t) s) t := by
  have hP : P (kingT t) s ≠ 0 := (P_pos (kingT_pos t) hs).ne'
  refine ((hasDerivAt_P_time s t).log hP).congr_deriv ?_
  simp only [eastRate]
  field_simp
  ring

/-- At the equator the relative-motion slope vanishes: `c(T, 0) = 0`. -/
theorem c_zero (T : ℝ) : c T 0 = 0 := by
  simp [c]

/-- The east eigenvalue at the equator: `m(T, 0) = (T / sinh T - 1) / 2`, for every `T`. -/
theorem eastRate_zero (T : ℝ) : eastRate T 0 = (T / Real.sinh T - 1) / 2 := by
  rw [eastRate, c_zero, R_zero]
  simp only [zero_mul, zero_div, add_zero]
  ring

/-- For `T > 0` the equatorial eigenvalue is negative, since `T < sinh T`. -/
theorem eastRate_zero_neg {T : ℝ} (hT : 0 < T) : eastRate T 0 < 0 := by
  rw [eastRate_zero]
  have h : T / Real.sinh T < 1 :=
    (div_lt_one (Real.sinh_pos_iff.mpr hT)).mpr (Real.self_lt_sinh_iff.mpr hT)
  linarith

/-- The shear term `2 |M|² = 4 m²` is positive at the equator for `T > 0`, although the
relative-motion slope `c(T, 0)` vanishes there (`c_zero`). -/
theorem shear_pos {T : ℝ} (hT : 0 < T) : 0 < 4 * eastRate T 0 ^ 2 := by
  nlinarith [eastRate_zero_neg hT]

/-- The stretch factor is positive for `|s| < 1`. -/
theorem stretch_pos {s : ℝ} (t : ℝ) (hs : |s| < 1) : 0 < stretch s t :=
  Real.sqrt_pos.mpr (div_pos (P_pos (kingT_pos t) hs) (P_pos (by norm_num) hs))

/-- The carried factors `(λ, 1 / λ)` have product one. -/
theorem stretch_mul_inv {s : ℝ} (t : ℝ) (hs : |s| < 1) : stretch s t * (stretch s t)⁻¹ = 1 :=
  mul_inv_cancel₀ (stretch_pos t hs).ne'

/-- The equatorial stretch (`#fixed`): `λ(t) = exp (½ ∫₀ᵗ (1 - R(T(u), 0)) du)`.
At `s = 0` the derivative of `log P` is `-2 m = 1 - R` (`hasDerivAt_log_P_time`,
`eastRate_zero`, `R_zero`); integrate from `0`, where `T = 4`. -/
theorem stretch_zero_eq_exp (t : ℝ) :
    stretch 0 t = Real.exp ((1 / 2) * (∫ u in (0 : ℝ)..t, (1 - R (kingT u) 0))) := by
  have h0 : |(0 : ℝ)| < 1 := by norm_num
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u => Real.log (P (kingT u) 0)) (1 - R (kingT u) 0) u := by
    intro u _
    refine (hasDerivAt_log_P_time u h0).congr_deriv ?_
    rw [eastRate_zero, R_zero]
    ring
  have hcont : Continuous fun u => 1 - R (kingT u) 0 := by
    unfold R
    refine continuous_const.sub (Continuous.div (by unfold kingT; fun_prop)
      (by unfold kingT; fun_prop) fun u => (Real.sinh_pos_iff.mpr (kingT_pos u)).ne')
  have hI : (∫ u in (0 : ℝ)..t, (1 - R (kingT u) 0)) =
      Real.log (P (kingT t) 0) - Real.log (P (kingT 0) 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)
  have ha := P_pos (kingT_pos t) h0
  have hb : 0 < P 4 0 := P_pos (by norm_num) h0
  rw [stretch, hI, kingT_zero, Real.sqrt_eq_iff_mul_self_eq_of_pos (Real.exp_pos _),
    ← Real.exp_add, show ∀ x : ℝ, 1 / 2 * x + 1 / 2 * x = x from fun x => by ring,
    Real.exp_sub, Real.exp_log ha, Real.exp_log hb]

end RicciFlow.Geometry.KingRosenauShearRate
