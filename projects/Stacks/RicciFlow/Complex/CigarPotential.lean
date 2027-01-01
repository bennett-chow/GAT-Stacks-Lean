/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The Kähler potential of the cigar soliton

Source: *Differential Geometry Stacks*, foundations / Kähler–Ricci flow,
`cigar-kahler-potential.html` (anchors `#cigar-radial-primitive`, `#integrate-radial-hessian`,
`#cigar-radial-distance-answer`, `#cigar-time-derivative`, `#cigar-two-potentials-answer`).

On `ℂ` write `s = |z|²` and `b = e^{4t}`. The cigar Kähler–Ricci flow has Kähler form
`ω(t) = i h(s, t) dz ∧ dz̄` with mixed entry `h(s, t) = 1 / (2 (b + s))`. Since
`i dz ∧ dz̄ = 2 dx ∧ dy`, the metric is `g = 2h (dx² + dy²)`.
A radial potential `U(s, t)` has `dd^c U = ω` when `d/ds (s · ∂_s U) = h`; this rule (the mixed
coefficient of `dd^c F(|z|²)` is `(s F′)′`) is the complex Hessian computation of the separate
radial Kähler potential module and is *not proved here*. This file works entirely with the
scalar radial coefficients.

The potential is `U(s, t) = ½ ∫₀^s log(1 + q/b) / q dq`. The substitution `q = b u` turns it
into `W(s/b)` with `W(x) = ½ ∫₀^x φ(u) du` and `φ(u) = log(1 + u)/u` (`φ(0) = 1`). We prove:

* `integrand_continuousOn`, `integrand_eq_integral`: `φ` is continuous on `[0, ∞)` and
  `φ(u) = ∫₀¹ dτ / (1 + τ u)` for `u ≥ 0` (the page's smoothness argument).
* `hasDerivAt_potential_space`: `∂_s U = φ(s/b) / (2b)`, so `s ∂_s U = ½ log(1 + s/b)`, whose
  `s`-derivative is the metric coefficient `h = 1/(2(b + s))`.
* `hasDerivAt_potential_time`: `∂_t U = −2 log(1 + s/b)`.
* `kahlerRicci_radial`: with the Ricci coefficient `r = −d/ds (s · d/ds log h) = b/(b + s)²`,
  `∂_t h = −2 r` and `d/ds (s · ∂_s ∂_t U) = −2 r`; so `∂_t ω = dd^c ∂_t U = −2 ρ` in radial
  coefficients (the passage from coefficients to forms is the rule above, not proved here).
* `cigar_distance`: the radial distance `R(r) = arsinh(r/√b)` has `R′(r) = 1/√(b + r²)`,
  `tanh² R = r²/(b + r²)`, and the circumference factor `2π tanh R` tends to `2π`.
* `solitonPotential_radial`: for `f(s) = −log(1 + s)`, `(s f′)′ = −1/(1 + s)²` and
  `∂_t U(s, 0) = 2 f(s)`.
-/

namespace RicciFlow.Complex.CigarPotential

open Filter Topology

/-- The integrand `φ(u) = log(1 + u)/u`, with its limiting value `φ(0) = 1`. Only `u > −1` is
meaningful; for `u ≤ −1` the value is Lean's junk value of `Real.log`. -/
noncomputable def integrand (u : ℝ) : ℝ := if u = 0 then 1 else Real.log (1 + u) / u

/-- The normalized primitive `W(x) = ½ ∫₀^x φ(u) du`. -/
noncomputable def primitive (x : ℝ) : ℝ := (1 / 2) * ∫ u in (0 : ℝ)..x, integrand u

/-- The cigar Kähler potential `U(s, t) = W(s e^{−4t}) = ½ ∫₀^s log(1 + q/b)/q dq`, `b = e^{4t}`,
as a function of `s = |z|²` and time `t`. -/
noncomputable def potential (s t : ℝ) : ℝ := primitive (s * Real.exp (-4 * t))

/-- The radial metric coefficient `h(s, t) = 1/(2(b + s))`, `b = e^{4t}`: the Kähler form is
`ω = i h dz ∧ dz̄` (`h` is the mixed entry), so `g = 2h (dx² + dy²)` since
`i dz ∧ dz̄ = 2 dx ∧ dy`. -/
noncomputable def metricCoeff (s t : ℝ) : ℝ := 1 / (2 * (Real.exp (4 * t) + s))

/-- The radial Ricci coefficient `r(s, t) = b/(b + s)²`, `b = e^{4t}`; `kahlerRicci_radial`
shows `r = −d/ds (s · d/ds log h)`. -/
noncomputable def ricciCoeff (s t : ℝ) : ℝ := Real.exp (4 * t) / (Real.exp (4 * t) + s) ^ 2

/-- The soliton potential `f(s) = −log(1 + s)` of the cigar at `t = 0`. -/
noncomputable def solitonPotential (s : ℝ) : ℝ := -Real.log (1 + s)

/-- `φ` is continuous at every `u > −1`; at `u = 0` this is `log(1 + u)/u → 1`, the slope of
`log` at `1`. -/
theorem integrand_continuousAt {u : ℝ} (hu : -1 < u) : ContinuousAt integrand u := by
  by_cases h0 : u = 0
  · subst h0
    rw [← continuousWithinAt_compl_self]
    have hlog : HasDerivAt Real.log 1 1 := by
      simpa using Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)
    have he : (fun t : ℝ => t⁻¹ • (Real.log (1 + t) - Real.log 1)) =ᶠ[𝓝[≠] 0] integrand := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ht
      simp [integrand, ht', div_eq_inv_mul]
    have h1 : integrand 0 = 1 := by simp [integrand]
    rw [ContinuousWithinAt, h1]
    exact hlog.tendsto_slope_zero.congr' he
  · have h1 : (1 : ℝ) + u ≠ 0 := (show (0 : ℝ) < 1 + u by linarith).ne'
    have hc : ContinuousAt (fun v : ℝ => Real.log (1 + v) / v) u :=
      ((continuousAt_const.add continuousAt_id).log h1).div continuousAt_id h0
    refine hc.congr ?_
    filter_upwards [isOpen_ne.mem_nhds h0] with v hv
    simp [integrand, hv]

/-- The integrand `φ(u) = log(1 + u)/u` is continuous on `[0, ∞)`. -/
theorem integrand_continuousOn : ContinuousOn integrand (Set.Ici 0) := fun u hu =>
  (integrand_continuousAt (by linarith [Set.mem_Ici.mp hu] : (-1 : ℝ) < u)).continuousWithinAt

/-- For `u ≥ 0`, `φ(u) = ∫₀¹ dτ/(1 + τu)`: the right side is visibly smooth in `u`, which is
the page's argument that `U` is smooth at the origin. -/
theorem integrand_eq_integral (u : ℝ) (hu : 0 ≤ u) :
    integrand u = ∫ τ in (0 : ℝ)..1, 1 / (1 + τ * u) := by
  rcases hu.eq_or_lt with h0 | hpos
  · subst h0
    simp [integrand]
  · have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ => Real.log (1 + τ * u) / u) (1 / (1 + τ * u)) τ := by
      intro τ hτ
      rw [Set.uIcc_of_le zero_le_one] at hτ
      have hpos' : 0 < 1 + τ * u := by nlinarith [hτ.1]
      have h := ((((hasDerivAt_id' τ).mul_const u).const_add 1).log hpos'.ne').div_const u
      refine h.congr_deriv ?_
      field_simp
    have hint : IntervalIntegrable (fun τ => 1 / (1 + τ * u)) MeasureTheory.volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      intro τ hτ
      rw [Set.uIcc_of_le zero_le_one] at hτ
      have hpos' : 0 < 1 + τ * u := by nlinarith [hτ.1]
      exact (continuousAt_const.div (continuousAt_const.add
        (continuousAt_id.mul continuousAt_const)) hpos'.ne').continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [integrand, hpos.ne']

/-- `W′(x) = φ(x)/2` for `x > −1`, by the fundamental theorem of calculus and the continuity of
`φ` at `x`. -/
theorem hasDerivAt_primitive {x : ℝ} (hx : -1 < x) :
    HasDerivAt primitive (integrand x / 2) x := by
  have hcont : ContinuousOn integrand (Set.Ioi (-1)) := fun u hu =>
    (integrand_continuousAt hu).continuousWithinAt
  have hsub : Set.uIcc 0 x ⊆ Set.Ioi (-1) := by
    intro u hu
    rcases Set.mem_uIcc.mp hu with h | h <;> (simp only [Set.mem_Ioi]; linarith [h.1, h.2])
  have hint : IntervalIntegrable integrand MeasureTheory.volume 0 x :=
    (hcont.mono hsub).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter integrand (𝓝 x) :=
    hcont.stronglyMeasurableAtFilter isOpen_Ioi x hx
  have h : HasDerivAt primitive _ x :=
    (intervalIntegral.integral_hasDerivAt_right hint hmeas
      (integrand_continuousAt hx)).const_mul (1 / 2)
  exact h.congr_deriv (by ring)

/-- `x φ(x) = log(1 + x)` for every `x` (both sides vanish at `x = 0`). -/
theorem mul_integrand (x : ℝ) : x * integrand x = Real.log (1 + x) := by
  by_cases h : x = 0
  · simp [h]
  · simp only [integrand, h, ↓reduceIte]
    field_simp

/-- The time derivative `∂_t U(s, t) = −2 log(1 + s/b)` whenever `s > −b`, `b = e^{4t}`: by the
chain rule, `∂_t W(s e^{−4t}) = W′(x) · (−4x) = −2 x φ(x)` with `x = s/b`. -/
theorem hasDerivAt_potential_time_of_lt {s t : ℝ} (hs : -Real.exp (4 * t) < s) :
    HasDerivAt (fun τ => potential s τ) (-2 * Real.log (1 + s / Real.exp (4 * t))) t := by
  have hb := Real.exp_pos (4 * t)
  have heq : Real.exp (-4 * t) = (Real.exp (4 * t))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  have hx : -1 < s * Real.exp (-4 * t) := by
    rw [heq, ← div_eq_mul_inv, lt_div_iff₀ hb]
    linarith
  have hin : HasDerivAt (fun τ => s * Real.exp (-4 * τ)) (s * (Real.exp (-4 * t) * (-4))) t :=
    (((hasDerivAt_id' t).const_mul (-4)).exp.const_mul s).congr_deriv (by ring)
  have h : HasDerivAt (fun τ => potential s τ) _ t := (hasDerivAt_primitive hx).comp t hin
  refine h.congr_deriv ?_
  rw [← mul_integrand, heq]
  ring

/-- **Space derivative of the cigar potential.** For `s ≥ 0` and `b = e^{4t}`:
`∂_s U = φ(s/b)/(2b)`; hence `s ∂_s U = ½ log(1 + s/b)` (with integration constant zero, which
is what smoothness at the origin forces); and `d/ds [½ log(1 + s/b)] = 1/(2(b + s)) = h(s, t)`,
the metric coefficient, which at `s = 0` equals `1/(2b)`. -/
theorem hasDerivAt_potential_space (s t : ℝ) (hs : 0 ≤ s) :
    HasDerivAt (fun σ => potential σ t)
        (integrand (s / Real.exp (4 * t)) / (2 * Real.exp (4 * t))) s ∧
      s * (integrand (s / Real.exp (4 * t)) / (2 * Real.exp (4 * t))) =
        1 / 2 * Real.log (1 + s / Real.exp (4 * t)) ∧
      HasDerivAt (fun σ => 1 / 2 * Real.log (1 + σ / Real.exp (4 * t))) (metricCoeff s t) s := by
  have hb := Real.exp_pos (4 * t)
  have hsb : 0 ≤ s / Real.exp (4 * t) := div_nonneg hs hb.le
  refine ⟨?_, ?_, ?_⟩
  · have heq : Real.exp (-4 * t) = (Real.exp (4 * t))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    have hx : -1 < s * Real.exp (-4 * t) := by
      rw [heq, ← div_eq_mul_inv]
      linarith
    have h : HasDerivAt (fun σ => potential σ t) _ s :=
      (hasDerivAt_primitive hx).comp s ((hasDerivAt_id' s).mul_const (Real.exp (-4 * t)))
    refine h.congr_deriv ?_
    rw [heq, div_eq_mul_inv s]
    ring
  · rw [← mul_integrand (s / Real.exp (4 * t))]
    field_simp
  · have hpos : 0 < 1 + s / Real.exp (4 * t) := by linarith
    have h := ((((hasDerivAt_id' s).div_const (Real.exp (4 * t))).const_add 1).log
      hpos.ne').const_mul (1 / 2)
    refine h.congr_deriv ?_
    have hbs : 0 < Real.exp (4 * t) + s := by linarith
    simp only [metricCoeff]
    field_simp

/-- **Time derivative of the cigar potential.** For `s ≥ 0`,
`∂_t U(s, t) = −2 log(1 + s/b)` with `b = e^{4t}`. -/
theorem hasDerivAt_potential_time (s t : ℝ) (hs : 0 ≤ s) :
    HasDerivAt (fun τ => potential s τ) (-2 * Real.log (1 + s / Real.exp (4 * t))) t :=
  hasDerivAt_potential_time_of_lt (by linarith [Real.exp_pos (4 * t)])

/-- **The Kähler–Ricci flow in radial coefficients.** For `s ≥ 0`, with `h = 1/(2(b + s))` and
`r = b/(b + s)²`, `b = e^{4t}`:

* `∂_t h = −2 r` (from `∂_t b = 4b`; the factor is `−2`, not `−1`);
* `d/ds (s · d/ds log h) = −r`, i.e. `r` is the Ricci coefficient `−(s (log h)′)′`;
* `d/ds (s · ∂_s ∂_t U) = −2 r`, i.e. `∂_t U` is a potential for `−2ρ`.

Together these say `∂_t ω = dd^c ∂_t U = −2ρ` once the rule "mixed coefficient of
`dd^c F(|z|²)` is `(s F′)′`" is applied (that rule is not proved here). -/
theorem kahlerRicci_radial (s t : ℝ) (hs : 0 ≤ s) :
    HasDerivAt (fun τ => metricCoeff s τ) (-2 * ricciCoeff s t) t ∧
      HasDerivAt (fun σ => σ * deriv (fun σ' => Real.log (metricCoeff σ' t)) σ)
        (-ricciCoeff s t) s ∧
      HasDerivAt (fun σ => σ * deriv (fun σ' => deriv (fun τ => potential σ' τ) t) σ)
        (-2 * ricciCoeff s t) s := by
  have hb := Real.exp_pos (4 * t)
  have hbs : 0 < Real.exp (4 * t) + s := by linarith
  have hsn : -Real.exp (4 * t) < s := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have he : HasDerivAt (fun τ => Real.exp (4 * τ)) (Real.exp (4 * t) * 4) t :=
      ((hasDerivAt_id' t).const_mul 4).exp.congr_deriv (by ring)
    have h0 := ((he.add_const s).const_mul 2).fun_inv (mul_pos two_pos hbs).ne'
    refine (h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?e)).congr_deriv ?d
    case e => simp [metricCoeff]
    case d =>
      simp only [ricciCoeff]
      field_simp
      ring
  · have hd : ∀ σ, -Real.exp (4 * t) < σ →
        HasDerivAt (fun σ' => Real.log (metricCoeff σ' t))
          (-1 * (Real.exp (4 * t) + σ)⁻¹) σ := by
      intro σ hσ
      have hpos : 0 < Real.exp (4 * t) + σ := by linarith
      have h0 := ((((hasDerivAt_id' σ).const_add (Real.exp (4 * t))).const_mul 2).fun_inv
        (mul_pos two_pos hpos).ne').log (inv_pos.mpr (mul_pos two_pos hpos)).ne'
      refine (h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun σ' => ?e)).congr_deriv ?d
      case e => simp [metricCoeff]
      case d => field_simp
    have hprod : HasDerivAt (fun σ => σ * (-1 * (Real.exp (4 * t) + σ)⁻¹))
        (-ricciCoeff s t) s := by
      have h := (hasDerivAt_id' s).fun_mul
        ((((hasDerivAt_id' s).const_add (Real.exp (4 * t))).fun_inv hbs.ne').const_mul (-1))
      refine h.congr_deriv ?_
      simp only [ricciCoeff]
      field_simp
      ring
    refine hprod.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hsn] with σ hσ
    rw [(hd σ hσ).deriv]
  · have hd : ∀ σ, -Real.exp (4 * t) < σ →
        HasDerivAt (fun σ' => deriv (fun τ => potential σ' τ) t)
          (-2 * (Real.exp (4 * t) + σ)⁻¹) σ := by
      intro σ hσ
      have hpos : 0 < 1 + σ / Real.exp (4 * t) := by
        have : -1 < σ / Real.exp (4 * t) := by
          rw [lt_div_iff₀ hb]
          linarith
        linarith
      have hσb : 0 < Real.exp (4 * t) + σ := by linarith
      have h := ((((hasDerivAt_id' σ).div_const (Real.exp (4 * t))).const_add 1).log
        hpos.ne').const_mul (-2)
      have hev : (fun σ' => deriv (fun τ => potential σ' τ) t) =ᶠ[𝓝 σ]
          fun σ' => -2 * Real.log (1 + σ' / Real.exp (4 * t)) := by
        filter_upwards [Ioi_mem_nhds hσ] with σ' hσ'
        exact (hasDerivAt_potential_time_of_lt hσ').deriv
      refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
      field_simp
    have hprod : HasDerivAt (fun σ => σ * (-2 * (Real.exp (4 * t) + σ)⁻¹))
        (-2 * ricciCoeff s t) s := by
      have h := (hasDerivAt_id' s).fun_mul
        ((((hasDerivAt_id' s).const_add (Real.exp (4 * t))).fun_inv hbs.ne').const_mul (-2))
      refine h.congr_deriv ?_
      simp only [ricciCoeff]
      field_simp
      ring
    refine hprod.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hsn] with σ hσ
    rw [(hd σ hσ).deriv]

/-- **Radial distance on the cigar.** For `b > 0`, the distance from the origin is
`R(r) = arsinh(r/√b)` in terms of the Euclidean radius `r = |z|`: `R′(r) = 1/√(b + r²)`, which
satisfies `R′(r)² = 2h(r², t) = 1/(b + r²)`, the coefficient of `dx² + dy²` in
`g = 2h (dx² + dy²)` (at `r = t = 0` both sides are `1`), and `tanh² R = r²/(b + r²)`, so the
circle of radius `r` has length
`2π tanh R → 2π` as `r → ∞`: the cigar is asymptotic to a cylinder. -/
theorem cigar_distance (b : ℝ) (hb : 0 < b) :
    (∀ r : ℝ, HasDerivAt (fun ρ => Real.arsinh (ρ / √b)) (1 / √(b + r ^ 2)) r ∧
      r ^ 2 / (b + r ^ 2) = Real.tanh (Real.arsinh (r / √b)) ^ 2) ∧
    Filter.Tendsto (fun r => 2 * Real.pi * Real.tanh (Real.arsinh (r / √b))) Filter.atTop
      (nhds (2 * Real.pi)) := by
  have hsb : 0 < √b := Real.sqrt_pos.mpr hb
  have htanh : ∀ x : ℝ, Real.tanh (Real.arsinh x) = x / √(1 + x ^ 2) := fun x => by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_arsinh, Real.cosh_arsinh]
  have hsq : ∀ r : ℝ, (r / √b) ^ 2 = r ^ 2 / b := fun r => by
    rw [div_pow, Real.sq_sqrt hb.le]
  refine ⟨fun r => ⟨?_, ?_⟩, ?_⟩
  · refine ((hasDerivAt_id' r).div_const √b).arsinh.congr_deriv ?_
    have hfac : √(b + r ^ 2) = √b * √(1 + (r / √b) ^ 2) := by
      rw [← Real.sqrt_mul hb.le, hsq]
      congr 1
      field_simp
    have h1 : 0 < √(1 + (r / √b) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [smul_eq_mul, hfac]
    field_simp
  · have hbr : b + r ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg hb (sq_nonneg r)).ne'
    rw [htanh, div_pow, Real.sq_sqrt (by positivity), hsq]
    field_simp
  · have hx : Tendsto (fun r : ℝ => r / √b) atTop atTop := tendsto_id.atTop_div_const hsb
    have hg : Tendsto (fun x : ℝ => x / √(1 + x ^ 2)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun x : ℝ => √((x ^ 2)⁻¹ + 1)) atTop (𝓝 1) := by
        have : Tendsto (fun x : ℝ => (x ^ 2)⁻¹ + 1) atTop (𝓝 (0 + 1)) :=
          (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)).add_const 1
        simpa using this.sqrt
      have h1 := h0.inv₀ one_ne_zero
      rw [inv_one] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      have hx2 : 1 + x ^ 2 = x ^ 2 * ((x ^ 2)⁻¹ + 1) := by
        field_simp
      have hpos : 0 < √((x ^ 2)⁻¹ + 1) := Real.sqrt_pos.mpr (by positivity)
      rw [hx2, Real.sqrt_mul (by positivity), Real.sqrt_sq hx.le]
      field_simp
    have hlim : Tendsto (fun r => Real.tanh (Real.arsinh (r / √b))) atTop (𝓝 1) :=
      (hg.comp hx).congr fun r => (htanh (r / √b)).symm
    simpa using hlim.const_mul (2 * Real.pi)

/-- **Kähler potential versus soliton potential.** For `s ≥ 0` and `f(s) = −log(1 + s)`:
`d/ds (s f′(s)) = −1/(1 + s)²`, which is `−r(s, 0)` (so `dd^c f = −ρ` at `t = 0` under the rule
in the module docstring), and `∂_t U(s, 0) = 2 f(s)`. -/
theorem solitonPotential_radial (s : ℝ) (hs : 0 ≤ s) :
    HasDerivAt (fun σ => σ * deriv solitonPotential σ) (-1 / (1 + s) ^ 2) s ∧
      deriv (fun τ => potential s τ) 0 = 2 * solitonPotential s := by
  refine ⟨?_, ?_⟩
  · have hd : ∀ σ, -1 < σ → HasDerivAt solitonPotential (-1 * (1 + σ)⁻¹) σ := by
      intro σ hσ
      have h : HasDerivAt solitonPotential _ σ :=
        (((hasDerivAt_id' σ).const_add 1).log (show (0 : ℝ) < 1 + σ by linarith).ne').neg
      exact h.congr_deriv (by ring)
    have hs1 : 0 < 1 + s := by linarith
    have hprod : HasDerivAt (fun σ => σ * (-1 * (1 + σ)⁻¹)) (-1 / (1 + s) ^ 2) s := by
      have h := (hasDerivAt_id' s).fun_mul
        ((((hasDerivAt_id' s).const_add 1).fun_inv hs1.ne').const_mul (-1))
      refine h.congr_deriv ?_
      field_simp
      ring
    refine hprod.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < s by linarith)] with σ hσ
    rw [(hd σ hσ).deriv]
  · rw [(hasDerivAt_potential_time s 0 hs).deriv]
    simp [solitonPotential]

end RicciFlow.Complex.CigarPotential
