/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The maximum speed bound and the escaping horn

Source: the harmonic map heat flow decay page of the DG Stacks Project,
`threetheorems/geometric-analysis/harmonic-maps/decay.html#motion`, and the escaping example
after it.

**The speed step.** Let `D(s) ≥ 0` be the energy dissipation of a harmonic map heat flow and
`M(t) = max |∂ₜu|(t)` its maximum speed. The page proves `s² D(s) → 0` and a local bound
`M(t)² ≤ B D(t - 1)` (a parabolic mean value inequality on `[t - 1, t]`). Then
`t M(t) → 0`. Indeed, for `t ≥ 2` we have `t ≤ 2 (t - 1)`, so
`(t M(t))² ≤ t² B D(t - 1) ≤ 4 B (t - 1)² D(t - 1) → 0`, and we take square roots.
The factor `4` is sharp at `t = 2`. No sign hypotheses on `B`, `D` or `M` are needed: the bound
itself forces `B D(t - 1) ≥ M(t)² ≥ 0`. This is `tendsto_mul_of_sq_le_shift`.

**The escaping horn.** On the surface of revolution `dr² + a(r)² dθ²` with
`a(r) = exp(-r - eʳ)` one has `a' = -(1 + eʳ) a` and `a'' = (1 + eʳ + e²ʳ) a`, so the Gaussian
curvature `K = -a''/a = -(1 + eʳ + e²ʳ)` is negative (`hornProfile_curvature`).
The radial speed `b(r) = (1 + eʳ) a(r)²` of the escaping map is positive and strictly
decreasing, since `b' = a² (eʳ - 2 (1 + eʳ)²) < 0`; so `b ≤ b(0) = 2 e⁻²` on `[0, ∞)` and
`b → 0`. The time to reach radius `R` is `∫₀ᴿ dr / b ≥ R e² / 2`, which tends to infinity: the
map escapes only in infinite time (`hornSpeed_escape`). With `r' = b` and `E(t) = π a(r(t))²`
one has `E' = -2π b(r)²` and `π a(r)²/b(r) = π/(1 + eʳ)`. These give two different integrals.
The total dissipation is `∫₀^∞ -E' dt = E(0) - E(∞) = π e⁻²`. The **area under the energy
curve** is `∫₀^∞ E dt = π ∫₀^∞ dr / (1 + eʳ) = π log 2` after the change of variables
`dt = dr/b`; the `r`-integral is `integral_Ioi_inv_one_add_exp` (antiderivative
`-log (1 + e⁻ʳ)`). The change of variables and the geometric realization are not formalized.

**A contrast.** The limit `t M(t) → 0` does not make the speed integrable in time:
`f(t) = 1 / (t log t)` has `t f(t) = 1 / log t → 0` but is not integrable on `(2, ∞)`, because
`log log t` is an antiderivative and is unbounded (`not_integrableOn_Ioi_inv_mul_log`).
-/

namespace RicciFlow.Analysis

open MeasureTheory Set Filter Topology

/-- **Speed step.** If `M(t)² ≤ B D(t - 1)` for `t > 2` and `s² D(s) → 0` as `s → ∞`, then
`t M(t) → 0`. Here `D` is the energy dissipation and `M` the maximum speed of a heat flow; the
local bound gives `(t M t)² ≤ t² B D(t - 1)`, and `t ≤ 2 (t - 1)` for `t ≥ 2` turns this into
`4 B ((t - 1)² D(t - 1))`, which tends to `0` by the decay hypothesis composed with `t ↦ t - 1`.
No sign conditions are assumed: the bound forces `B D(t - 1) ≥ 0`. -/
theorem tendsto_mul_of_sq_le_shift {D M : ℝ → ℝ} {B : ℝ}
    (hM : ∀ t : ℝ, 2 < t → M t ^ 2 ≤ B * D (t - 1))
    (hD : Tendsto (fun s : ℝ => s ^ 2 * D s) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ => t * M t) atTop (𝓝 0) := by
  -- the shifted decay `4 B (t - 1)² D(t - 1) → 0`
  have hshift : Tendsto (fun t : ℝ => 4 * B * ((t - 1) ^ 2 * D (t - 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t - 1) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id
    simpa using (hD.comp h1).const_mul (4 * B)
  -- squeeze `(t M t)²` between `0` and the shifted decay
  have hsq : Tendsto (fun t : ℝ => (t * M t) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun t => sq_nonneg _) ?_ hshift
    filter_upwards [eventually_gt_atTop 2] with t ht
    have h1 := hM t ht
    have h2 : 0 ≤ B * D (t - 1) := (sq_nonneg _).trans h1
    have h3 : t ^ 2 ≤ 4 * (t - 1) ^ 2 := by nlinarith
    calc (t * M t) ^ 2 = t ^ 2 * M t ^ 2 := by ring
      _ ≤ t ^ 2 * (B * D (t - 1)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
      _ ≤ 4 * (t - 1) ^ 2 * (B * D (t - 1)) := mul_le_mul_of_nonneg_right h3 h2
      _ = 4 * B * ((t - 1) ^ 2 * D (t - 1)) := by ring
  -- take square roots: `√((t M t)²) = |t M t|`
  have habs : Tendsto (fun t : ℝ => |t * M t|) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hsq
    simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h
    exact h
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 habs

/-- The profile `a(r) = exp(-r - eʳ)` of the escaping horn `dr² + a(r)² dθ²`. -/
noncomputable def hornProfile (r : ℝ) : ℝ := Real.exp (-r - Real.exp r)

/-- The defining formula of `hornProfile`, as a rewriting rule. -/
theorem hornProfile_apply (r : ℝ) : hornProfile r = Real.exp (-r - Real.exp r) := rfl

/-- The first derivative of the horn profile: `a'(r) = -(1 + eʳ) a(r)`. -/
theorem hasDerivAt_hornProfile (r : ℝ) :
    HasDerivAt hornProfile (-(1 + Real.exp r) * hornProfile r) r := by
  have h : HasDerivAt (fun x : ℝ => -x - Real.exp x) (-1 - Real.exp r) r :=
    (hasDerivAt_neg' r).sub (Real.hasDerivAt_exp r)
  refine h.exp.congr_deriv ?_
  rw [hornProfile_apply]
  ring

/-- The second derivative of the horn profile: `a''(r) = (1 + eʳ + e²ʳ) a(r)`. -/
theorem hasDerivAt_hornProfile_deriv (r : ℝ) :
    HasDerivAt (fun x : ℝ => -(1 + Real.exp x) * hornProfile x)
      ((1 + Real.exp r + Real.exp (2 * r)) * hornProfile r) r := by
  refine (((Real.hasDerivAt_exp r).const_add 1).neg.mul
    (hasDerivAt_hornProfile r)).congr_deriv ?_
  rw [Pi.neg_apply, show 2 * r = r + r by ring, Real.exp_add]
  ring

/-- **Curvature of the horn.** The Gaussian curvature `K = -a''/a` of `dr² + a(r)² dθ²` with
`a(r) = exp(-r - eʳ)` equals `-(1 + eʳ + e²ʳ)`, and so it is negative. -/
theorem hornProfile_curvature (r : ℝ) :
    -deriv (deriv fun x : ℝ => Real.exp (-x - Real.exp x)) r / Real.exp (-r - Real.exp r) =
        -(1 + Real.exp r + Real.exp (2 * r)) ∧
      -deriv (deriv fun x : ℝ => Real.exp (-x - Real.exp x)) r / Real.exp (-r - Real.exp r) <
        0 := by
  have hd : deriv (fun x : ℝ => Real.exp (-x - Real.exp x)) =
      fun x : ℝ => -(1 + Real.exp x) * hornProfile x :=
    funext fun x => (hasDerivAt_hornProfile x).deriv
  have hK : -deriv (deriv fun x : ℝ => Real.exp (-x - Real.exp x)) r /
      Real.exp (-r - Real.exp r) = -(1 + Real.exp r + Real.exp (2 * r)) := by
    rw [hd, (hasDerivAt_hornProfile_deriv r).deriv]
    have ha : hornProfile r ≠ 0 := (Real.exp_pos _).ne'
    rw [hornProfile_apply] at ha ⊢
    field_simp
  refine ⟨hK, ?_⟩
  rw [hK]
  have := Real.exp_pos r
  have := Real.exp_pos (2 * r)
  linarith

/-- **The escaping horn takes infinite time.** The radial speed `b(r) = (1 + eʳ) a(r)²`, with
`a(r) = exp(-r - eʳ)`, is positive, has derivative `a² (eʳ - 2 (1 + eʳ)²) < 0`, is strictly
decreasing, equals `2 e⁻²` at `r = 0`, is at most `2 e⁻²` on `[0, ∞)` and tends to `0`. Hence
the travel time `∫₀ᴿ dr / b` to radius `R` is at least `R e² / 2` and tends to infinity. -/
theorem hornSpeed_escape (b : ℝ → ℝ)
    (hb : ∀ r : ℝ, b r = (1 + Real.exp r) * Real.exp (-r - Real.exp r) ^ 2) :
    (∀ r : ℝ, 0 < b r) ∧
    (∀ r : ℝ, HasDerivAt b
      (Real.exp (-r - Real.exp r) ^ 2 * (Real.exp r - 2 * (1 + Real.exp r) ^ 2)) r) ∧
    StrictAnti b ∧ b 0 = 2 * Real.exp (-2) ∧ (∀ r : ℝ, 0 ≤ r → b r ≤ 2 * Real.exp (-2)) ∧
    Tendsto b atTop (𝓝 0) ∧
    (∀ R : ℝ, 0 ≤ R → R * Real.exp 2 / 2 ≤ ∫ r in (0 : ℝ)..R, 1 / b r) ∧
    Tendsto (fun R : ℝ => ∫ r in (0 : ℝ)..R, 1 / b r) atTop atTop := by
  obtain rfl : b = fun r : ℝ => (1 + Real.exp r) * Real.exp (-r - Real.exp r) ^ 2 := funext hb
  have hpos : ∀ r : ℝ, 0 < (1 + Real.exp r) * Real.exp (-r - Real.exp r) ^ 2 :=
    fun r => by positivity
  have hder : ∀ r : ℝ, HasDerivAt (fun r : ℝ => (1 + Real.exp r) * Real.exp (-r - Real.exp r) ^ 2)
      (Real.exp (-r - Real.exp r) ^ 2 * (Real.exp r - 2 * (1 + Real.exp r) ^ 2)) r := by
    intro r
    refine (((Real.hasDerivAt_exp r).const_add 1).mul
      ((hasDerivAt_hornProfile r).pow 2)).congr_deriv ?_
    simp only [Pi.pow_apply, hornProfile_apply]
    norm_num
    ring
  have hanti : StrictAnti fun r : ℝ => (1 + Real.exp r) * Real.exp (-r - Real.exp r) ^ 2 := by
    refine strictAnti_of_deriv_neg fun r => ?_
    rw [(hder r).deriv]
    have := Real.exp_pos r
    refine mul_neg_of_pos_of_neg (by positivity) ?_
    nlinarith
  have h0 : (1 + Real.exp 0) * Real.exp (-0 - Real.exp 0) ^ 2 = 2 * Real.exp (-2) := by
    rw [Real.exp_zero, sq, ← Real.exp_add]
    norm_num
  have hle : ∀ r : ℝ, 0 ≤ r →
      (1 + Real.exp r) * Real.exp (-r - Real.exp r) ^ 2 ≤ 2 * Real.exp (-2) := fun r hr =>
    h0 ▸ hanti.antitone hr
  -- `b r ≤ (1 + eʳ) e⁻²ʳ = e⁻²ʳ + e⁻ʳ → 0`
  have hlim : Tendsto (fun r : ℝ => (1 + Real.exp r) * Real.exp (-r - Real.exp r) ^ 2)
      atTop (𝓝 0) := by
    have hup : Tendsto (fun r : ℝ => Real.exp (-r) ^ 2 + Real.exp (-r)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.pow 2).add
        Real.tendsto_exp_neg_atTop_nhds_zero
    refine squeeze_zero (fun r => (hpos r).le) (fun r => ?_) hup
    have h1 : Real.exp (-r - Real.exp r) ^ 2 ≤ Real.exp (-r) ^ 2 := by
      gcongr
      have := Real.exp_pos r
      linarith
    have h2 : Real.exp r * Real.exp (-r) = 1 := by rw [← Real.exp_add]; simp
    calc (1 + Real.exp r) * Real.exp (-r - Real.exp r) ^ 2
        ≤ (1 + Real.exp r) * Real.exp (-r) ^ 2 := by gcongr
      _ = Real.exp (-r) ^ 2 + (Real.exp r * Real.exp (-r)) * Real.exp (-r) := by ring
      _ = Real.exp (-r) ^ 2 + Real.exp (-r) := by rw [h2, one_mul]
  -- the travel time to radius `R` is at least `R e² / 2`
  have hint : ∀ R : ℝ, 0 ≤ R → R * Real.exp 2 / 2 ≤
      ∫ r in (0 : ℝ)..R, 1 / ((1 + Real.exp r) * Real.exp (-r - Real.exp r) ^ 2) := by
    intro R hR
    have hc : Continuous fun r : ℝ => 1 / ((1 + Real.exp r) * Real.exp (-r - Real.exp r) ^ 2) :=
      continuous_const.div (by fun_prop) fun r => (hpos r).ne'
    have hmono := intervalIntegral.integral_mono_on (f := fun _ => Real.exp 2 / 2) (μ := volume) hR
      intervalIntegrable_const (hc.intervalIntegrable 0 R) fun x hx => by
        have hx' := one_div_le_one_div_of_le (hpos x) (hle x hx.1)
        have he : 1 / (2 * Real.exp (-2)) = Real.exp 2 / 2 := by
          rw [Real.exp_neg]
          field_simp
        exact he ▸ hx'
    simpa [mul_div_assoc] using hmono
  refine ⟨hpos, hder, hanti, h0, hle, hlim, hint, ?_⟩
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_id.atTop_mul_const (r := Real.exp 2 / 2) (by positivity))
  filter_upwards [eventually_ge_atTop 0] with R hR
  simpa [mul_div_assoc] using hint R hR

/-- **The radial integral for the area under the energy curve.**
`∫₀^∞ dr / (1 + eʳ) = log 2`. This is `(1/π) ∫₀^∞ E dt` after `dt = dr/b`, not the total
dissipation, which is `π e⁻²`. The function `F(r) = -log (1 + e⁻ʳ)` is an antiderivative,
`F(0) = -log 2` and `F(r) → 0` as `r → ∞`; the integrand is positive, so no separate
integrability check is needed. -/
theorem integral_Ioi_inv_one_add_exp :
    ∫ r in Ioi (0 : ℝ), 1 / (1 + Real.exp r) = Real.log 2 := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun r : ℝ => -Real.log (1 + Real.exp (-r)))
      (1 / (1 + Real.exp x)) x := by
    intro x _
    have hne : (1 : ℝ) + Real.exp (-x) ≠ 0 := by positivity
    refine ((((hasDerivAt_neg' x).exp).const_add 1).log hne).neg.congr_deriv ?_
    rw [Real.exp_neg]
    field_simp
    ring
  have hlim : Tendsto (fun r : ℝ => -Real.log (1 + Real.exp (-r))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => 1 + Real.exp (-r)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add Real.tendsto_exp_neg_atTop_nhds_zero
    simpa using (h1.log one_ne_zero).neg
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun x _ => by positivity) hlim]
  norm_num

/-- **Contrast: decay of `t f(t)` does not give integrability.** The function
`f(t) = 1 / (t log t)` satisfies `t f(t) = 1 / log t → 0`, yet it is not integrable on
`(2, ∞)`: its antiderivative `log log t` is unbounded, while an integrable derivative would force
a finite limit (`tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi`). -/
theorem not_integrableOn_Ioi_inv_mul_log :
    ¬ IntegrableOn (fun t : ℝ => 1 / (t * Real.log t)) (Ioi 2) ∧
      Tendsto (fun t : ℝ => t * (1 / (t * Real.log t))) atTop (𝓝 0) := by
  constructor
  · intro hint
    have hderiv : ∀ x ∈ Ioi (2 : ℝ), HasDerivAt (fun t : ℝ => Real.log (Real.log t))
        (1 / (x * Real.log x)) x := by
      intro x hx
      have hx0 : x ≠ 0 := by linarith [hx.out]
      have hl : Real.log x ≠ 0 := (Real.log_pos (by linarith [hx.out])).ne'
      convert (Real.hasDerivAt_log hx0).log hl using 1
      field_simp
    have hfin := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi hderiv hint
    exact not_tendsto_nhds_of_tendsto_atTop
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop) _ hfin
  · have hinv : Tendsto (fun t : ℝ => (Real.log t)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]

end RicciFlow.Analysis
