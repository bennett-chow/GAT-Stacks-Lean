/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! # The Andrews–Bryan comparison function for curve shortening

Source: ricciflow.org, `threetheorems/mean-curvature-flow/curve-shortening-flow/chords.html`,
sections "Why the arctangent works" (`#profile`), "The comparison function satisfies the
simpler equation" (`#identity`) and "Verify the cancellation" (`#algebra`). The comparison
function is due to Ben Andrews and Paul Bryan (Theorem 1 and its proof).

For a parameter `b > 0` and an arc length `ℓ` the comparison function is
`f(ℓ) = (2 / b) arctan (b sin (ℓ / 2))`. Write `s = sin (ℓ / 2)`, `r = cos (ℓ / 2)` and
`D = 1 + b² s²`. In the flow the parameter decays, `b = b₀ e^{-τ}`, so `b_τ = -b`.

For a function `v(τ, ℓ)` of time and arc length the page defines the operator
`𝓛 v = 4 v'' + v - ℓ v' + (4 v' / ℓ) H(v') - v_τ`, where `H(z) = (arccos z)²` and primes are
derivatives in `ℓ`. This file checks:

* `f' = r / D`, `4 f'' = -2 s / D - 4 b² s r² / D²` and `f_τ = f - 2 s / D`;
* the cancellation `4 f'' + f - (4 f' / s)(f' - r) - f_τ = 0` (`simpler_equation`);
* `H` is convex on `[-1, 1]`, `H(r) = ℓ² / 4`, `H'(r) = -ℓ / s`, hence the tangent-line bound
  `H(z) ≥ ℓ² / 4 - (ℓ / s)(z - r)` (`arccos_sq_tangent`);
* `𝓛 f ≥ 0` for `0 < ℓ ≤ π` (`contactOperator_nonneg`), the input of the two-point argument;
* shape facts: `f(0) = 0`, `f'(0) = 1`, `f(2π - ℓ) = f(ℓ)`, `0 ≤ f ≤ π / b`, and
  `f(ℓ) < 2 sin (ℓ / 2)`, the chord of the unit circle.

The two-point maximum principle, the first-contact inequality and the curvature estimate of
Grayson's theorem that use these facts are not proved here.
-/

namespace RicciFlow.MeanCurvatureFlow.AndrewsBryanChord

open Real

/-- The Andrews–Bryan comparison function `f(ℓ) = (2 / b) arctan (b sin (ℓ / 2))` for the
chord across an arc of length `ℓ`. For `b > 0` it lies below the unit-circle chord
`2 sin (ℓ / 2)` and tends to it as `b → 0`. -/
noncomputable def chordProfile (b ℓ : ℝ) : ℝ := 2 / b * Real.arctan (b * Real.sin (ℓ / 2))

/-- The operator `𝓛 v = 4 v'' + v - ℓ v' + (4 v' / ℓ)(arccos v')² - v_τ` of the chord page,
for a function `v τ ℓ` of time `τ` and arc length `ℓ`. Primes are derivatives in `ℓ`
(taken with `deriv`); `v_τ` is the derivative in `τ` at fixed `ℓ`. -/
noncomputable def contactOperator (v : ℝ → ℝ → ℝ) (τ ℓ : ℝ) : ℝ :=
  4 * deriv (deriv (v τ)) ℓ + v τ ℓ - ℓ * deriv (v τ) ℓ
    + 4 * deriv (v τ) ℓ / ℓ * Real.arccos (deriv (v τ) ℓ) ^ 2 - deriv (fun t => v t ℓ) τ

/-- The `ℓ`-derivative of the comparison function: `f' = r / D` with `r = cos (ℓ / 2)` and
`D = 1 + b² sin² (ℓ / 2)`. The chain rule gives `(2 / b) · b · (r / 2) / D`; `b > 0` is used
to cancel `b`. -/
theorem hasDerivAt_chordProfile {b : ℝ} (hb : 0 < b) (ℓ : ℝ) :
    HasDerivAt (chordProfile b)
      (Real.cos (ℓ / 2) / (1 + b ^ 2 * Real.sin (ℓ / 2) ^ 2)) ℓ := by
  have h1 : HasDerivAt (fun x => Real.sin (x / 2)) (Real.cos (ℓ / 2) * (1 / 2)) ℓ :=
    ((hasDerivAt_id ℓ).div_const 2).sin
  have h3 : HasDerivAt (chordProfile b) _ ℓ := ((h1.const_mul b).arctan).const_mul (2 / b)
  have hD : 0 < 1 + b ^ 2 * Real.sin (ℓ / 2) ^ 2 := by positivity
  convert h3 using 1
  field_simp

/-- The derivative of `f' = r / D`: `f'' = -s / (2 D) - b² s r² / D²`, i.e.
`4 f'' = -2 s / D - 4 b² s r² / D²`. It uses `r' = -s / 2` and `D' = b² s r`. -/
theorem hasDerivAt_chordProfile_slope (b ℓ : ℝ) :
    HasDerivAt (fun x => Real.cos (x / 2) / (1 + b ^ 2 * Real.sin (x / 2) ^ 2))
      (-Real.sin (ℓ / 2) / (2 * (1 + b ^ 2 * Real.sin (ℓ / 2) ^ 2))
        - b ^ 2 * Real.sin (ℓ / 2) * Real.cos (ℓ / 2) ^ 2
          / (1 + b ^ 2 * Real.sin (ℓ / 2) ^ 2) ^ 2) ℓ := by
  have hh : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) ℓ := (hasDerivAt_id ℓ).div_const 2
  have hs : HasDerivAt (fun x => Real.sin (x / 2)) (Real.cos (ℓ / 2) * (1 / 2)) ℓ := hh.sin
  have hc : HasDerivAt (fun x => Real.cos (x / 2)) (-Real.sin (ℓ / 2) * (1 / 2)) ℓ := hh.cos
  have hD : HasDerivAt (fun x => 1 + b ^ 2 * Real.sin (x / 2) ^ 2)
      (b ^ 2 * (2 * Real.sin (ℓ / 2) * (Real.cos (ℓ / 2) * (1 / 2)))) ℓ := by
    have := ((hs.pow 2).const_mul (b ^ 2)).const_add 1
    convert this using 1
    simp
  have hD0 : 0 < 1 + b ^ 2 * Real.sin (ℓ / 2) ^ 2 := by positivity
  convert hc.div hD hD0.ne' using 1
  field_simp

/-- The time derivative of the comparison function along `b = b₀ e^{-τ}`:
`f_τ = f - 2 s / D`. Indeed `∂_b f = -f / b + 2 s / (b D)` and `b_τ = -b`. The hypothesis
`b₀ > 0` keeps `b ≠ 0`. -/
theorem hasDerivAt_chordProfile_time {b₀ : ℝ} (hb₀ : 0 < b₀) (τ ℓ : ℝ) :
    HasDerivAt (fun t => chordProfile (b₀ * Real.exp (-t)) ℓ)
      (chordProfile (b₀ * Real.exp (-τ)) ℓ
        - 2 * Real.sin (ℓ / 2) / (1 + (b₀ * Real.exp (-τ)) ^ 2 * Real.sin (ℓ / 2) ^ 2)) τ := by
  have hB : HasDerivAt (fun t => b₀ * Real.exp (-t)) (b₀ * (Real.exp (-τ) * -1)) τ :=
    ((Real.hasDerivAt_exp (-τ)).comp τ (hasDerivAt_neg τ)).const_mul b₀
  have hb : 0 < b₀ * Real.exp (-τ) := by positivity
  have hinv := (hasDerivAt_const τ (2 : ℝ)).div hB hb.ne'
  have hat := (hB.mul_const (Real.sin (ℓ / 2))).arctan
  have hD : 0 < 1 + (b₀ * Real.exp (-τ)) ^ 2 * Real.sin (ℓ / 2) ^ 2 := by positivity
  have hprod : HasDerivAt (fun t => chordProfile (b₀ * Real.exp (-t)) ℓ) _ τ := hinv.mul hat
  convert hprod using 1
  simp only [chordProfile, Pi.div_apply]
  field_simp
  ring

/-- The cancellation behind the arctangent (page `#identity`, `#algebra`):
`4 f'' + f - (4 f' / s)(f' - r) - f_τ = 0` at every `ℓ`, with `b = b₀ e^{-τ}`. The term
`f - f_τ = 2 s / D` cancels `-2 s / D` in `4 f''`, and `f' - r = -r b² s² / D` makes
`-(4 f' / s)(f' - r)` cancel `-4 b² s r² / D²`. Where `s = 0` both sides vanish (Lean's
`x / 0 = 0`). -/
theorem simpler_equation {b₀ : ℝ} (hb₀ : 0 < b₀) (τ ℓ : ℝ) :
    4 * deriv (deriv (chordProfile (b₀ * Real.exp (-τ)))) ℓ
        + chordProfile (b₀ * Real.exp (-τ)) ℓ
        - 4 * deriv (chordProfile (b₀ * Real.exp (-τ))) ℓ / Real.sin (ℓ / 2)
          * (deriv (chordProfile (b₀ * Real.exp (-τ))) ℓ - Real.cos (ℓ / 2))
        - deriv (fun t => chordProfile (b₀ * Real.exp (-t)) ℓ) τ = 0 := by
  rw [(hasDerivAt_chordProfile_time hb₀ τ ℓ).deriv]
  have hb : 0 < b₀ * Real.exp (-τ) := by positivity
  have hd : deriv (chordProfile (b₀ * Real.exp (-τ))) = fun x =>
      Real.cos (x / 2) / (1 + (b₀ * Real.exp (-τ)) ^ 2 * Real.sin (x / 2) ^ 2) :=
    funext fun x => (hasDerivAt_chordProfile hb x).deriv
  rw [hd, (hasDerivAt_chordProfile_slope _ ℓ).deriv]
  have hD : 0 < 1 + (b₀ * Real.exp (-τ)) ^ 2 * Real.sin (ℓ / 2) ^ 2 := by positivity
  rcases eq_or_ne (Real.sin (ℓ / 2)) 0 with hs | hs
  · simp [hs]
  · field_simp
    ring

/-- `H(r) = ℓ² / 4` for `H(z) = (arccos z)²` and `r = cos (ℓ / 2)`, `0 ≤ ℓ ≤ 2π`: then
`ℓ / 2 ∈ [0, π]`, where `arccos ∘ cos` is the identity. -/
theorem arccos_cos_half_sq {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hℓ' : ℓ ≤ 2 * Real.pi) :
    Real.arccos (Real.cos (ℓ / 2)) ^ 2 = ℓ ^ 2 / 4 := by
  rw [Real.arccos_cos (by linarith) (by linarith)]
  ring

/-- `H'(r) = -ℓ / s` for `H(z) = (arccos z)²`, `r = cos (ℓ / 2)`, `s = sin (ℓ / 2)` and
`0 < ℓ < 2π`. From `arccos' z = -1 / √(1 - z²)` and `√(1 - r²) = s > 0`; the strict bounds on
`ℓ` keep `r ≠ ±1`. -/
theorem hasDerivAt_arccos_sq_cos_half {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2 * Real.pi) :
    HasDerivAt (fun z => Real.arccos z ^ 2) (-ℓ / Real.sin (ℓ / 2)) (Real.cos (ℓ / 2)) := by
  have hs : 0 < Real.sin (ℓ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsc := Real.sin_sq_add_cos_sq (ℓ / 2)
  have h1 : Real.cos (ℓ / 2) ≠ -1 := fun h => by nlinarith
  have h2 : Real.cos (ℓ / 2) ≠ 1 := fun h => by nlinarith
  have h : HasDerivAt (fun z => Real.arccos z ^ 2) _ (Real.cos (ℓ / 2)) :=
    (Real.hasDerivAt_arccos h1 h2).pow 2
  convert h using 1
  have hq : 1 - Real.cos (ℓ / 2) ^ 2 = Real.sin (ℓ / 2) ^ 2 := by linarith
  rw [Real.arccos_cos (by linarith) (by linarith), hq, Real.sqrt_sq hs.le]
  field_simp
  push_cast
  ring

/-- For `0 ≤ A ≤ π`, `A cos A ≤ sin A`. When `cos A ≤ 0` both sides have the right sign;
otherwise `0 < A < π / 2` and this is `A < tan A`. -/
lemma mul_cos_le_sin {A : ℝ} (h0 : 0 ≤ A) (hπ : A ≤ Real.pi) : A * Real.cos A ≤ Real.sin A := by
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ
  rcases le_or_gt (Real.cos A) 0 with hc | hc
  · nlinarith
  rcases eq_or_lt_of_le h0 with hA | hA
  · subst hA
    simp
  have hA2 : A < Real.pi / 2 := by
    by_contra hcon
    have := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp hcon) (by linarith)
    linarith
  have ht := Real.lt_tan hA hA2
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hc] at ht
  exact ht.le

/-- The derivative of `H(z) = (arccos z)²` on `(-1, 1)`: `H'(z) = -2 arccos z / √(1 - z²)`. -/
lemma hasDerivAt_arccos_sq {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y => Real.arccos y ^ 2)
      (2 * Real.arccos z * -(1 / √(1 - z ^ 2))) z := by
  have h : HasDerivAt (fun y => Real.arccos y ^ 2) _ z :=
    (Real.hasDerivAt_arccos (ne_of_gt hz.1) (ne_of_lt hz.2)).pow 2
  convert h using 1
  norm_num

/-- The second derivative of `H(z) = (arccos z)²` on `(-1, 1)`. With `q = 1 - z²`,
`H'' = 2 / q - 2 z arccos z / q^{3/2}`. -/
lemma hasDerivAt_deriv_arccos_sq {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y => 2 * Real.arccos y * -(1 / √(1 - y ^ 2)))
      (2 * -(1 / √(1 - z ^ 2)) * -(1 / √(1 - z ^ 2))
        + 2 * Real.arccos z * -(-((0 - 2 * z * 1) / (2 * √(1 - z ^ 2))) / √(1 - z ^ 2) ^ 2))
      z := by
  have hq : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  have hA := (Real.hasDerivAt_arccos (ne_of_gt hz.1) (ne_of_lt hz.2)).const_mul 2
  have hQ : HasDerivAt (fun y => 1 - y ^ 2) (0 - 2 * z * 1) z := by
    convert (hasDerivAt_pow 2 z).const_sub 1 using 1
    norm_num
  have hS := hQ.sqrt hq.ne'
  have hI : HasDerivAt (fun y => 1 / √(1 - y ^ 2)) _ z :=
    (hasDerivAt_const z (1 : ℝ)).div hS (Real.sqrt_pos.mpr hq).ne'
  have := hA.mul hI.neg
  convert this using 1
  simp only [Pi.neg_apply]
  ring

/-- `H(z) = (arccos z)²` is convex on `[-1, 1]`. Writing `z = cos A`, `A ∈ (0, π)`,
`H''(z) = 2 (sin A - A cos A) / sin³ A ≥ 0` by `mul_cos_le_sin`. -/
theorem convexOn_arccos_sq : ConvexOn ℝ (Set.Icc (-1) 1) (fun z => Real.arccos z ^ 2) := by
  have hint : interior (Set.Icc (-1 : ℝ) 1) = Set.Ioo (-1) 1 := interior_Icc
  have heq : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, deriv (fun y => Real.arccos y ^ 2) =ᶠ[nhds z]
      fun y => 2 * Real.arccos y * -(1 / √(1 - y ^ 2)) := fun z hz =>
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hz) fun y hy => (hasDerivAt_arccos_sq hy).deriv
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
  · exact (Real.continuous_arccos.pow 2).continuousOn
  · rw [hint]
    exact fun z hz => (hasDerivAt_arccos_sq hz).differentiableAt.differentiableWithinAt
  · rw [hint]
    exact fun z hz => ((hasDerivAt_deriv_arccos_sq hz).differentiableAt.congr_of_eventuallyEq
      (heq z hz)).differentiableWithinAt
  · rw [hint]
    intro z hz
    change 0 ≤ deriv (deriv (fun y => Real.arccos y ^ 2)) z
    rw [(heq z hz).deriv_eq, (hasDerivAt_deriv_arccos_sq hz).deriv]
    have hq : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    have hw := Real.sqrt_pos.mpr hq
    have hw2 := Real.sq_sqrt hq.le
    have hkey : z * Real.arccos z ≤ √(1 - z ^ 2) := by
      have := mul_cos_le_sin (Real.arccos_nonneg z) (Real.arccos_le_pi z)
      rwa [Real.cos_arccos hz.1.le hz.2.le, Real.sin_arccos, mul_comm] at this
    have hval : 2 * -(1 / √(1 - z ^ 2)) * -(1 / √(1 - z ^ 2))
        + 2 * Real.arccos z * -(-((0 - 2 * z * 1) / (2 * √(1 - z ^ 2))) / √(1 - z ^ 2) ^ 2)
        = 2 * (√(1 - z ^ 2) - z * Real.arccos z) / √(1 - z ^ 2) ^ 3 := by
      field_simp
      ring
    rw [hval]
    have : 0 ≤ √(1 - z ^ 2) - z * Real.arccos z := by linarith
    positivity

/-- The tangent-line bound for `H(z) = (arccos z)²` at `r = cos (ℓ / 2)`, `0 < ℓ < 2π`:
`H(z) ≥ ℓ² / 4 - (ℓ / s)(z - r)` for `z ∈ [-1, 1]`, from convexity, `H(r) = ℓ² / 4` and
`H'(r) = -ℓ / s`. -/
theorem arccos_sq_tangent {ℓ z : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2 * Real.pi)
    (hz : -1 ≤ z) (hz' : z ≤ 1) :
    ℓ ^ 2 / 4 - ℓ / Real.sin (ℓ / 2) * (z - Real.cos (ℓ / 2)) ≤ Real.arccos z ^ 2 := by
  have hconv := convexOn_arccos_sq
  have hd := hasDerivAt_arccos_sq_cos_half hℓ hℓ'
  have hv := arccos_cos_half_sq hℓ.le hℓ'.le
  have hzS : z ∈ Set.Icc (-1 : ℝ) 1 := ⟨hz, hz'⟩
  have hrS : Real.cos (ℓ / 2) ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  rcases lt_trichotomy z (Real.cos (ℓ / 2)) with h | h | h
  · have := hconv.slope_le_of_hasDerivAt hzS hrS h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at this
    have e : -ℓ / Real.sin (ℓ / 2) * (Real.cos (ℓ / 2) - z)
        = ℓ / Real.sin (ℓ / 2) * (z - Real.cos (ℓ / 2)) := by ring
    linarith
  · subst h
    rw [hv]
    simp
  · have := hconv.le_slope_of_hasDerivAt hrS hzS h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at this
    have e : -ℓ / Real.sin (ℓ / 2) * (z - Real.cos (ℓ / 2))
        = -(ℓ / Real.sin (ℓ / 2) * (z - Real.cos (ℓ / 2))) := by ring
    linarith

/-- The comparison function is a subsolution (`f_τ` is at most the rest of `𝓛`): `𝓛 f ≥ 0`
for `f(τ, ℓ) = chordProfile (b₀ e^{-τ}) ℓ` and `0 < ℓ ≤ π`. By `simpler_equation`,
`𝓛 f = (4 f'/s)(f' - r) - ℓ f' +
(4 f' / ℓ) H(f')`. Since `ℓ ≤ π`, `r ≥ 0`, so `0 ≤ f' = r / D ≤ 1`; multiplying the tangent-line
bound for `H` at `z = f'` by `4 f' / ℓ ≥ 0` gives `(4 f'/ℓ) H(f') ≥ ℓ f' - (4 f'/s)(f' - r)`. -/
theorem contactOperator_nonneg {b₀ : ℝ} (hb₀ : 0 < b₀) (τ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hℓ' : ℓ ≤ Real.pi) :
    0 ≤ contactOperator (fun t x => chordProfile (b₀ * Real.exp (-t)) x) τ ℓ := by
  have key := simpler_equation hb₀ τ ℓ
  unfold contactOperator
  change 0 ≤ 4 * deriv (deriv (chordProfile (b₀ * Real.exp (-τ)))) ℓ
      + chordProfile (b₀ * Real.exp (-τ)) ℓ - ℓ * deriv (chordProfile (b₀ * Real.exp (-τ))) ℓ
      + 4 * deriv (chordProfile (b₀ * Real.exp (-τ))) ℓ / ℓ
        * Real.arccos (deriv (chordProfile (b₀ * Real.exp (-τ))) ℓ) ^ 2
      - deriv (fun t => chordProfile (b₀ * Real.exp (-t)) ℓ) τ
  have hb : 0 < b₀ * Real.exp (-τ) := by positivity
  have hp := (hasDerivAt_chordProfile hb ℓ).deriv
  set p := deriv (chordProfile (b₀ * Real.exp (-τ))) ℓ with hpdef
  have hs : 0 < Real.sin (ℓ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hr : 0 ≤ Real.cos (ℓ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hD : 1 ≤ 1 + (b₀ * Real.exp (-τ)) ^ 2 * Real.sin (ℓ / 2) ^ 2 := by
    have : 0 ≤ (b₀ * Real.exp (-τ)) ^ 2 * Real.sin (ℓ / 2) ^ 2 := by positivity
    linarith
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one (by linarith)]
    linarith [Real.cos_le_one (ℓ / 2)]
  have ht := arccos_sq_tangent hℓ (by linarith [Real.pi_pos]) (by linarith) hp1
  have hm := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4 * p / ℓ)
  have e : 4 * p / ℓ * (ℓ ^ 2 / 4 - ℓ / Real.sin (ℓ / 2) * (p - Real.cos (ℓ / 2)))
      = ℓ * p - 4 * p / Real.sin (ℓ / 2) * (p - Real.cos (ℓ / 2)) := by
    field_simp
  linarith

/-- `f(0) = 0`: the chord of a degenerate arc vanishes. -/
theorem chordProfile_zero (b : ℝ) : chordProfile b 0 = 0 := by
  simp [chordProfile]

/-- `f'(0) = 1` for `b > 0`: the comparison function is tangent to the identity at `ℓ = 0`,
as the chord of a short arc is close to its length. -/
theorem deriv_chordProfile_zero {b : ℝ} (hb : 0 < b) : deriv (chordProfile b) 0 = 1 := by
  rw [(hasDerivAt_chordProfile hb 0).deriv]
  simp

/-- `f(2π - ℓ) = f(ℓ)`: the comparison is symmetric under exchanging the two arcs of a curve
of length `2π`, since `sin (π - ℓ / 2) = sin (ℓ / 2)`. -/
theorem chordProfile_two_pi_sub (b ℓ : ℝ) :
    chordProfile b (2 * Real.pi - ℓ) = chordProfile b ℓ := by
  simp only [chordProfile]
  rw [show (2 * Real.pi - ℓ) / 2 = Real.pi - ℓ / 2 by ring, Real.sin_pi_sub]

/-- `f(ℓ) ≥ 0` for `b > 0` and `0 ≤ ℓ ≤ 2π`, where `sin (ℓ / 2) ≥ 0`. -/
theorem chordProfile_nonneg {b ℓ : ℝ} (hb : 0 < b) (hℓ : 0 ≤ ℓ) (hℓ' : ℓ ≤ 2 * Real.pi) :
    0 ≤ chordProfile b ℓ := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (x := ℓ / 2) (by linarith) (by linarith)
  have : 0 ≤ Real.arctan (b * Real.sin (ℓ / 2)) := Real.arctan_nonneg.mpr (by positivity)
  unfold chordProfile
  positivity

/-- `f(ℓ) < π / b` for `b > 0`, since `arctan < π / 2`. -/
theorem chordProfile_lt_pi_div {b : ℝ} (hb : 0 < b) (ℓ : ℝ) :
    chordProfile b ℓ < Real.pi / b := by
  have h := mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two (b * Real.sin (ℓ / 2)))
    (by positivity : (0 : ℝ) < 2 / b)
  have e : 2 / b * (Real.pi / 2) = Real.pi / b := by field_simp
  unfold chordProfile
  linarith

/-- `f(ℓ) < 2 sin (ℓ / 2)` for `b > 0` and `0 < ℓ < 2π`: the comparison function lies strictly
below the chord `2 sin (ℓ / 2)` of the unit circle, because `arctan x < x` for `x > 0`. -/
theorem chordProfile_lt_chord {b ℓ : ℝ} (hb : 0 < b) (hℓ : 0 < ℓ) (hℓ' : ℓ < 2 * Real.pi) :
    chordProfile b ℓ < 2 * Real.sin (ℓ / 2) := by
  have hs : 0 < Real.sin (ℓ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h := mul_lt_mul_of_pos_left (Real.arctan_lt_self (by positivity : 0 < b * Real.sin (ℓ / 2)))
    (by positivity : (0 : ℝ) < 2 / b)
  have e : 2 / b * (b * Real.sin (ℓ / 2)) = 2 * Real.sin (ℓ / 2) := by field_simp
  unfold chordProfile
  linarith

end RicciFlow.MeanCurvatureFlow.AndrewsBryanChord
