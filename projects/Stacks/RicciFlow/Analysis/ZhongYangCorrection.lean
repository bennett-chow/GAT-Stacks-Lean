/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! # The odd correction in the strict Zhong–Yang inequality

Source: DG Stacks, geometric analysis, harmonic functions, *Profile*
(`/threetheorems/geometric-analysis/harmonic-functions/profile.html`, sections
`#expand`, `#correction`, `#signs`, `#positive`, `#quadratic`, `#integrate`).

Normalize a first Neumann (or closed) eigenfunction so that its extreme values are
`1` and `-k` with `0 < k < 1`. The page compares `|∇v|²` with `λ P_α(v)`, where
`P_α(t) = 1 - t² + 2 α z(t)` and `z` is the odd *correction*
`z(t) = (2/π) (arcsin t + t √(1 - t²)) - t` on `[-1, 1]`. Write `c = 4/π` and
`s(t) = √(1 - t²)`. This file proves the explicit one-variable calculus behind that
comparison:

* `z(0) = z(1) = z(-1) = 0` and `z` is odd;
* `z′ = c s - 1` and `z″ = -c t / s` on `(-1, 1)`;
* the linear term vanishes: `L = (1 - t²) z″ + t z′ + t = 0`;
* the contact quantity `B = ½ P′² + (t + α) P′ - (2 + P″) P` of `P = 1 - t² + 2αZ`
  equals `-2αL + 2α²J` with `J = Z′² + Z′ - 2 Z Z″` (pure algebra);
* for the correction, `(s/c) J = c (s + t arcsin t) - (1 + t²)`, and `J > 0` on `(-1, 1)`;
* `0 < z(t)` and `2 z(t) < 1 - t²` on `(0, 1)`, hence
  `(1 - α)(1 - t²) ≤ P_α(t)` for `α ≥ 0` and `t ∈ (-1, 1)`;
* the quarter-disk constant `∫₀¹ √(1 - t²) dt = π/4`;
* the normalization `v = (2u - (1 - k))/(1 + k)`, `a = (1 - k)/(1 + k)`.

The gradient comparison itself, the first-contact argument, the integration in `v`
and the strict convexity step are not proved here.
-/

open Real Set

namespace RicciFlow.Analysis.ZhongYangCorrection

/-- The odd correction `z(t) = (2/π) (arcsin t + t √(1 - t²)) - t`. On `[-1, 1]` its
derivative is `(4/π) √(1 - t²) - 1`; the factor `2/π` is fixed by `z(1) = 0`. Outside
`[-1, 1]` the value is a junk extension and is not used. -/
noncomputable def correction (t : ℝ) : ℝ :=
  2 / Real.pi * (Real.arcsin t + t * Real.sqrt (1 - t ^ 2)) - t

lemma one_sub_sq_pos {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - t ^ 2 := by
  obtain ⟨h1, h2⟩ := ht
  nlinarith

lemma sqrt_one_sub_sq_pos {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 < √(1 - t ^ 2) :=
  Real.sqrt_pos.2 (one_sub_sq_pos ht)

lemma hasDerivAt_sq' (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
  simpa using hasDerivAt_pow 2 x

/-- `d/dt √(1 - t²) = -t / √(1 - t²)` on `(-1, 1)`, where the square root is positive. -/
lemma hasDerivAt_sqrt_one_sub_sq {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x : ℝ => √(1 - x ^ 2)) (-t / √(1 - t ^ 2)) t := by
  have h := ((hasDerivAt_sq' t).const_sub 1).sqrt (one_sub_sq_pos ht).ne'
  convert h using 1
  have hs := sqrt_one_sub_sq_pos ht
  field_simp

/-- The correction is continuous (on all of `ℝ`, with the junk extension). -/
lemma continuous_correction : Continuous correction := by
  change Continuous fun t : ℝ => 2 / π * (Real.arcsin t + t * √(1 - t ^ 2)) - t
  exact (continuous_const.mul (Real.continuous_arcsin.add
    (continuous_id.mul (continuous_const.sub (continuous_pow 2)).sqrt))).sub continuous_id

/-- Boundary values: `z(0) = 0`, `z(1) = 0` (uses `arcsin 1 = π/2`) and `z(-1) = 0`. -/
theorem correction_values : correction 0 = 0 ∧ correction 1 = 0 ∧ correction (-1) = 0 := by
  have hπ : 2 / π * (π / 2) = 1 := by
    rw [div_mul_div_comm, mul_comm 2 π]
    exact div_self (by positivity)
  refine ⟨by simp [correction], ?_, ?_⟩
  · have h0 : √(1 - (1 : ℝ) ^ 2) = 0 := by norm_num
    rw [correction, Real.arcsin_one, h0]
    linear_combination hπ
  · have h0 : √(1 - (-1 : ℝ) ^ 2) = 0 := by norm_num
    rw [correction, Real.arcsin_neg_one, h0]
    linear_combination -hπ

/-- The correction is odd: `z(-t) = -z(t)`, since `arcsin` is odd and `√(1 - t²)` is even. -/
theorem correction_neg (t : ℝ) : correction (-t) = -correction t := by
  simp only [correction, Real.arcsin_neg, neg_sq]
  ring

/-- First derivative: `z′(t) = (4/π) √(1 - t²) - 1` for `-1 < t < 1`. The open interval
is used for the derivatives of `arcsin` and of `√(1 - t²)`; the computation is
`1/s + s - t²/s = 2s` with `s = √(1 - t²)` and `s² = 1 - t²`. -/
theorem hasDerivAt_correction (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt correction (4 / Real.pi * Real.sqrt (1 - t ^ 2) - 1) t := by
  have ha := Real.hasDerivAt_arcsin ht.1.ne' ht.2.ne
  have h := ((ha.add ((hasDerivAt_id' t).mul (hasDerivAt_sqrt_one_sub_sq ht))).const_mul
    (2 / π)).sub (hasDerivAt_id' t)
  change HasDerivAt (fun x : ℝ => 2 / π * (Real.arcsin x + x * √(1 - x ^ 2)) - x) _ t
  convert h using 1
  have key : 1 / √(1 - t ^ 2) - t ^ 2 / √(1 - t ^ 2) = √(1 - t ^ 2) := by
    rw [div_sub_div_same]
    exact Real.div_sqrt
  linear_combination (-(2 / π)) * key

/-- Second derivative: `z″(t) = -(4/π) t / √(1 - t²)` for `-1 < t < 1`, stated as the
derivative of `t ↦ (4/π) √(1 - t²) - 1`. -/
theorem hasDerivAt_slope (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x : ℝ => 4 / Real.pi * Real.sqrt (1 - x ^ 2) - 1)
      (-(4 / Real.pi) * t / Real.sqrt (1 - t ^ 2)) t := by
  convert ((hasDerivAt_sqrt_one_sub_sq ht).const_mul (4 / π)).sub_const 1 using 1
  ring

/-- The linear term vanishes: `L = (1 - t²) z″ + t z′ + t = 0` on `(-1, 1)`. The only
input is `(1 - t²)/√(1 - t²) = √(1 - t²)`. -/
theorem linear_term_eq_zero (t : ℝ) (_ht : t ∈ Ioo (-1 : ℝ) 1) :
    (1 - t ^ 2) * (-(4 / Real.pi) * t / Real.sqrt (1 - t ^ 2))
      + t * (4 / Real.pi * Real.sqrt (1 - t ^ 2) - 1) + t = 0 := by
  have hdiv : (1 - t ^ 2) / √(1 - t ^ 2) = √(1 - t ^ 2) := Real.div_sqrt
  linear_combination (-(4 / π) * t) * hdiv

/-- Expansion of the contact quantity. With `P = 1 - t² + 2αZ`, `P′ = -2t + 2αZ′`,
`P″ = -2 + 2αZ″` (here `Z, Z′, Z″` are arbitrary reals),
`½ P′² + (t + α) P′ - (2 + P″) P = -2α L + 2α² J`, where
`L = (1 - t²) Z″ + t Z′ + t` and `J = Z′² + Z′ - 2 Z Z″`. Pure algebra. -/
theorem contact_expand (t α Z Z1 Z2 : ℝ) :
    1 / 2 * (-2 * t + 2 * α * Z1) ^ 2 + (t + α) * (-2 * t + 2 * α * Z1)
        - (2 + (-2 + 2 * α * Z2)) * (1 - t ^ 2 + 2 * α * Z)
      = -2 * α * ((1 - t ^ 2) * Z2 + t * Z1 + t) + 2 * α ^ 2 * (Z1 ^ 2 + Z1 - 2 * Z * Z2) := by
  ring

/-- The quadratic coefficient for the correction. With `c = 4/π`, `s = √(1 - t²)` and
`J = z′² + z′ - 2 z z″`, one has `(s/c) J = c (s + t arcsin t) - (1 + t²)` on `(-1, 1)`.
The open interval gives `s ≠ 0` and `s² = 1 - t²`. -/
theorem contact_quadratic_eq (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    Real.sqrt (1 - t ^ 2) / (4 / Real.pi)
        * ((4 / Real.pi * Real.sqrt (1 - t ^ 2) - 1) ^ 2
          + (4 / Real.pi * Real.sqrt (1 - t ^ 2) - 1)
          - 2 * correction t
            * (-(4 / Real.pi) * t / Real.sqrt (1 - t ^ 2)))
      = 4 / Real.pi * (Real.sqrt (1 - t ^ 2) + t * Real.arcsin t) - (1 + t ^ 2) := by
  have hs := sqrt_one_sub_sq_pos ht
  have hsq : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (one_sub_sq_pos ht).le
  have hπ := Real.pi_pos
  have hA : √(1 - t ^ 2) / (4 / π)
        * ((4 / π * √(1 - t ^ 2) - 1) ^ 2 + (4 / π * √(1 - t ^ 2) - 1)
          - 2 * correction t * (-(4 / π) * t / √(1 - t ^ 2)))
      = 4 / π * √(1 - t ^ 2) ^ 3 - √(1 - t ^ 2) ^ 2 + 2 * correction t * t := by
    field_simp
    ring
  have hB : 2 * correction t * t
      = 4 / π * t * Real.arcsin t + 4 / π * t ^ 2 * √(1 - t ^ 2) - 2 * t ^ 2 := by
    unfold correction
    ring
  linear_combination hA + hB + (4 / π * √(1 - t ^ 2) - 1) * hsq

/-- The numerator `f(t) = (4/π)(√(1 - t²) + t arcsin t) - (1 + t²)` is strictly
decreasing on `[0, 1]`: its derivative on `(0, 1)` is `(4/π) arcsin t - 2t`, which is
negative by Jordan's inequality `(2/π) x < sin x` for `0 < x < π/2` at `x = arcsin t`. -/
lemma numerator_strictAntiOn :
    StrictAntiOn (fun t : ℝ => 4 / π * (√(1 - t ^ 2) + t * Real.arcsin t) - (1 + t ^ 2))
      (Icc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
  · exact ((continuous_const.mul ((continuous_const.sub (continuous_pow 2)).sqrt.add
      (continuous_id.mul Real.continuous_arcsin))).sub
      (continuous_const.add (continuous_pow 2))).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    have hx' : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    have ha := Real.hasDerivAt_arcsin hx'.1.ne' hx'.2.ne
    have h := (((hasDerivAt_sqrt_one_sub_sq hx').add ((hasDerivAt_id' x).mul ha)).const_mul
      (4 / π)).sub ((hasDerivAt_sq' x).const_add 1)
    have hd : HasDerivAt
        (fun t : ℝ => 4 / π * (√(1 - t ^ 2) + t * Real.arcsin t) - (1 + t ^ 2))
        (4 / π * Real.arcsin x - 2 * x) x := by
      convert h using 1
      ring
    rw [hd.deriv]
    have hy0 : 0 < Real.arcsin x := Real.arcsin_pos.2 hx.1
    have hy1 : Real.arcsin x < π / 2 := Real.arcsin_lt_pi_div_two.2 hx.2
    have hj := Real.mul_lt_sin hy0 hy1
    rw [Real.sin_arcsin hx'.1.le hx'.2.le] at hj
    have h2 : 4 / π * Real.arcsin x = 2 * (2 / π * Real.arcsin x) := by ring
    linarith

/-- The numerator `(4/π)(√(1 - t²) + t arcsin t) - (1 + t²)` is positive on `(-1, 1)`.
It vanishes at `t = ±1` and is even. -/
lemma numerator_pos (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    0 < 4 / π * (√(1 - t ^ 2) + t * Real.arcsin t) - (1 + t ^ 2) := by
  have hone : 4 / π * (√(1 - (1 : ℝ) ^ 2) + 1 * Real.arcsin 1) - (1 + 1 ^ 2) = 0 := by
    have h0 : √(1 - (1 : ℝ) ^ 2) = 0 := by norm_num
    rw [h0, Real.arcsin_one]
    have hπ : 4 / π * (π / 2) = 2 := by
      rw [div_mul_div_comm, div_eq_iff (by positivity)]
      ring
    linear_combination hπ
  have key : ∀ x ∈ Ico (0 : ℝ) 1,
      0 < 4 / π * (√(1 - x ^ 2) + x * Real.arcsin x) - (1 + x ^ 2) := by
    intro x hx
    have := numerator_strictAntiOn ⟨hx.1, hx.2.le⟩ ⟨zero_le_one, le_rfl⟩ hx.2
    simp only at this
    linarith
  rcases le_or_gt 0 t with h0 | h0
  · exact key t ⟨h0, ht.2⟩
  · have := key (-t) ⟨by linarith, by linarith [ht.1]⟩
    rwa [neg_sq, Real.arcsin_neg, neg_mul_neg] at this

/-- `J > 0` for the correction on `(-1, 1)`: by `contact_quadratic_eq`, `(s/c) J` equals
the positive numerator of `numerator_pos`, and `s/c > 0`. -/
theorem contact_quadratic_pos (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    0 < (4 / Real.pi * Real.sqrt (1 - t ^ 2) - 1) ^ 2
        + (4 / Real.pi * Real.sqrt (1 - t ^ 2) - 1)
        - 2 * correction t
          * (-(4 / Real.pi) * t / Real.sqrt (1 - t ^ 2)) := by
  have hf := numerator_pos t ht
  rw [← contact_quadratic_eq t ht] at hf
  have hs := sqrt_one_sub_sq_pos ht
  have hpos : 0 < √(1 - t ^ 2) / (4 / π) := by positivity
  exact (pos_iff_pos_of_mul_pos hf).1 hpos

/-- The correction is positive on `(0, 1)`: `z` is strictly concave on `[0, 1]` (its
derivative `(4/π) √(1 - t²) - 1` is strictly decreasing on `(0, 1)`), and
`z(0) = z(1) = 0`. -/
theorem correction_pos (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < correction t := by
  have hanti : StrictAntiOn (deriv correction) (interior (Icc (0 : ℝ) 1)) := by
    rw [interior_Icc]
    intro a ha b hb hab
    rw [(hasDerivAt_correction a ⟨by linarith [ha.1], ha.2⟩).deriv,
      (hasDerivAt_correction b ⟨by linarith [hb.1], hb.2⟩).deriv]
    have hlt : √(1 - b ^ 2) < √(1 - a ^ 2) :=
      Real.sqrt_lt_sqrt (by nlinarith [hb.2, hb.1]) (by nlinarith [ha.1])
    have hc : 0 < 4 / π := by positivity
    nlinarith [mul_lt_mul_of_pos_left hlt hc]
  have hconc := hanti.strictConcaveOn_of_deriv (convex_Icc 0 1)
    continuous_correction.continuousOn
  have h := hconc.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_ne_one
    (sub_pos.2 ht.2) ht.1 (by ring)
  obtain ⟨h0, h1, -⟩ := correction_values
  simpa [smul_eq_mul, h0, h1] using h

/-- `2 z(t) < 1 - t²` on `(0, 1)`. The function `g = 1 - t² - 2z` has derivative
`2 (1 - t - (4/π) √(1 - t²))`, which is negative on `(0, 1)` because
`√(1 - t²) ≥ 1 - t` there and `4/π > 1` (that is, `π < 4`); and `g(1) = 0`. -/
theorem two_mul_correction_lt (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    2 * correction t < 1 - t ^ 2 := by
  have hanti : StrictAntiOn (fun x : ℝ => 1 - x ^ 2 - 2 * correction x) (Icc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    · exact ((continuous_const.sub (continuous_pow 2)).sub
        (continuous_const.mul continuous_correction)).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      have hx' : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
      have h : HasDerivAt (fun x : ℝ => 1 - x ^ 2 - 2 * correction x)
          (-(2 * x) - 2 * (4 / π * √(1 - x ^ 2) - 1)) x :=
        ((hasDerivAt_sq' x).const_sub 1).sub ((hasDerivAt_correction x hx').const_mul 2)
      rw [h.deriv]
      have hs := sqrt_one_sub_sq_pos hx'
      have hs1 : 1 - x ≤ √(1 - x ^ 2) := by
        rw [show 1 - x = √((1 - x) ^ 2) from (Real.sqrt_sq (by linarith [hx.2])).symm]
        exact Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2])
      have hc1 : 1 < 4 / π := by
        rw [lt_div_iff₀ Real.pi_pos]
        linarith [Real.pi_lt_four]
      nlinarith [mul_pos (sub_pos.2 hc1) hs]
  have := hanti ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2
  obtain ⟨-, h1, -⟩ := correction_values
  simp only [h1] at this
  linarith

/-- Positivity of the profile: for `α ≥ 0` and `-1 < t < 1`,
`(1 - α)(1 - t²) ≤ P_α(t) = 1 - t² + 2α z(t)`. Equivalently `α (1 - t² + 2 z(t)) ≥ 0`;
for `t ≥ 0` use `z(t) ≥ 0`, for `t < 0` use oddness and `2 z(-t) < 1 - t²`. The
consequence `P_α > 0` on `(-1, 1)` for `0 ≤ α < 1` is immediate but not stated here. -/
theorem profile_lower_bound (α t : ℝ) (hα : 0 ≤ α) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    (1 - α) * (1 - t ^ 2) ≤ 1 - t ^ 2 + 2 * α * correction t := by
  have hp := one_sub_sq_pos ht
  have hq : 0 ≤ 1 - t ^ 2 + 2 * correction t := by
    rcases lt_or_ge t 0 with h | h
    · have h2 := two_mul_correction_lt (-t) ⟨by linarith, by linarith [ht.1]⟩
      rw [correction_neg, neg_sq] at h2
      linarith
    · rcases h.eq_or_lt with h0 | h0
      · subst h0
        rw [correction_values.1]
        linarith
      · linarith [correction_pos t ⟨h0, ht.2⟩]
  nlinarith [mul_nonneg hα hq]

/-- The quarter-disk constant: `∫₀¹ √(1 - t²) dt = π/4`. From Mathlib's
`integral_sqrt_one_sub_sq` (`∫₋₁¹ = π/2`) and evenness of the integrand. The consequence
`(4/π) ∫₀¹ √(1 - t²) dt = 1` (the integral form of `z(1) - z(0) = 0`) is not stated here. -/
theorem integral_sqrt_quarter : (∫ t in (0 : ℝ)..1, Real.sqrt (1 - t ^ 2)) = Real.pi / 4 := by
  have hc : Continuous fun t : ℝ => √(1 - t ^ 2) :=
    (continuous_const.sub (continuous_pow 2)).sqrt
  have hneg : (∫ t in (-1 : ℝ)..0, √(1 - t ^ 2)) = ∫ t in (0 : ℝ)..1, √(1 - t ^ 2) := by
    have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
      (fun t : ℝ => √(1 - t ^ 2))
    simp only [neg_sq, neg_zero] at this
    exact this.symm
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := MeasureTheory.volume) (-1) 0)
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
  rw [integral_sqrt_one_sub_sq, hneg] at hsum
  linarith

/-- Normalization of the eigenfunction. For `0 < k < 1` put
`v = (2u - (1 - k))/(1 + k)` and `a = (1 - k)/(1 + k)`. Then `u = 1 ↦ v = 1`,
`u = -k ↦ v = -1`, `0 < a < 1`, and `2(-λu)/(1 + k) = -λ (v + a)` for every real `u`
(so `-Δu = λu` turns into `Δv = -λ(v + a)`; the PDE itself is not formalized here). -/
theorem normalization (k lam u : ℝ) (hk0 : 0 < k) (hk1 : k < 1) :
    (2 * 1 - (1 - k)) / (1 + k) = 1 ∧ (2 * -k - (1 - k)) / (1 + k) = -1
      ∧ 0 < (1 - k) / (1 + k) ∧ (1 - k) / (1 + k) < 1
      ∧ 2 * (-lam * u) / (1 + k)
        = -lam * ((2 * u - (1 - k)) / (1 + k) + (1 - k) / (1 + k)) := by
  have h : (1 + k) ≠ 0 := by linarith
  refine ⟨?_, ?_, div_pos (by linarith) (by linarith),
    (div_lt_one (by linarith)).2 (by linarith), by ring⟩
  · rw [div_eq_iff h]
    ring
  · rw [div_eq_iff h]
    ring

end RicciFlow.Analysis.ZhongYangCorrection
