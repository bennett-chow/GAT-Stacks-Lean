/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # The hairclip: entropy, sharpness of the exponent ½, and the distant past

Source: DG Stacks, `mean-curvature-flow/curve-shortening-flow/hairclip.html`
(#length, #compare-proof, #peak, #sharp, #contradiction, #count, #past).

The hairclip is the ancient curve-shortening flow whose graph at time `t` is
`u(x, t) = arsinh (b sin x)` with `b = q e^{-t}` and a parameter `q > 0`. The graph equation
`u_t = u_xx / (1 + u_x²)` is not proved here (the site row `probe_hairclip` checks it).
This file proves the one-variable calculations the page uses to show that the exponent `½`
in the curvature–entropy estimate `κ(1) ≤ C δ^{1/2}` cannot be raised.

* Slope (`hasDerivAt_arsinh_mul_sin`, `abs_slope_le`): `u_x = b cos x / √(1 + b² sin² x)` and
  `|u_x| ≤ b` for `b ≥ 0`, with equality at `x = 0`.
* Gaussian length (`gaussianLength_le`): with the one-dimensional heat weight
  `(4πτ)^{-1/2} e^{-|X - p|²/(4τ)}` at a centre `p = (p₁, p₂)` and scale `τ > 0`, the weighted
  length of the time-zero graph (`b = q`) is at most `√(1 + q²)`. The proof drops the term
  `(u - p₂)²` from the exponent, bounds the arclength factor `√(1 + u_x²)` by `√(1 + q²)` and
  uses `∫ (4πτ)^{-1/2} e^{-(x - p₁)²/(4τ)} dx = 1`.
* Excess (`excess_eq_le`): `√(1 + q²) - 1 = q² / (√(1 + q²) + 1) ≤ q² / 2`.
* Peak (`peak_slope_height`, `hasDerivAt_peak_height`, `peak_curvature_at_one`): at
  `x = π/2` the tangent is horizontal, the height is `arsinh b`, and the height moves with speed
  `-b / √(1 + b²)`; at `t = 1` this speed has size `q / √(e² + q²) ≥ q / √(e² + 1)` for
  `0 ≤ q ≤ 1`. (That this speed is the curvature at the peak uses the graph equation and
  `u_x = 0`; this identification is not proved here.)
* Sharpness (`exists_power_bound_fails`, `not_exists_power_bound`, `half_exponent_eq`): let
  `α > ½` and suppose `0 ≤ δ(q) ≤ q²/2` and `κ(q) ≥ q/√(e² + 1)` for `q ∈ (0, 1]`. Then no
  constant `C` gives `κ ≤ C δ^α` on all of `(0, 1]`. The hypothesis `0 ≤ δ` is needed: with
  `δ = -1`, `κ = 1`, `α = 2` and `C = 1` the other two inequalities hold and so does the bound.
  At `α = ½` the lower bound equals `(√2/√(e² + 1)) (q²/2)^{1/2}`. The page states sharpness
  on every small interval `(0, r]`; that rescaled form is not stated here.
* Distant past (`arcCount_eq`, `weight_ge_on_square`, `tendsto_arcCount`,
  `le_abs_arsinh_mul_sin`): the arithmetic of the page's count of arcs in the square
  `[-R, R]²`, the lower bound `e^{-1/2} (4πR²)^{-1/2}` for the weight on that square, the
  divergence of `e^{-1/2} R / (π √(4π))`, and the heights at `x = π/2 + jπ`. There
  `sin x = (-1)^j`, so the height is `(-1)^j arsinh b`: the heights alternate between
  `arsinh b` and `-arsinh b`. Once `b ≥ sinh R`, each has **absolute value at least** `R`
  (with `j = 1` and `b = sinh R` the height is `-R`). The lemma states only the absolute value
  bound. For `R > 0` the alternation is why the arc between consecutive such points crosses
  the whole strip `|y| ≤ R`. The count of arcs itself and the resulting entropy bound are not
  proved here.
-/

namespace RicciFlow.MeanCurvatureFlow.Hairclip

open Real MeasureTheory Filter

/-- **Slope of the hairclip.** For the graph `u(x) = arsinh (b sin x)` (amplitude parameter `b`),
the derivative is `u'(x) = b cos x / √(1 + b² sin² x)`, by the chain rule and
`arsinh' y = 1/√(1 + y²)`. No sign condition on `b` is needed. -/
theorem hasDerivAt_arsinh_mul_sin (b x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.arsinh (b * Real.sin y))
      (b * Real.cos x / Real.sqrt (1 + b ^ 2 * Real.sin x ^ 2)) x := by
  have h := ((Real.hasDerivAt_sin x).const_mul b).arsinh
  convert h using 1
  rw [mul_pow]
  ring

/-- **Slope bound.** For `b ≥ 0` the slope `b cos x / √(1 + b² sin² x)` of the hairclip has
absolute value at most `b` (since `|cos x| ≤ 1` and the square root is at least `1`), and the
bound is attained at `x = 0`. -/
theorem abs_slope_le {b : ℝ} (hb : 0 ≤ b) :
    (∀ x : ℝ, |b * Real.cos x / Real.sqrt (1 + b ^ 2 * Real.sin x ^ 2)| ≤ b) ∧
      b * Real.cos 0 / Real.sqrt (1 + b ^ 2 * Real.sin 0 ^ 2) = b := by
  refine ⟨fun x => ?_, by simp⟩
  have h1 : 1 ≤ Real.sqrt (1 + b ^ 2 * Real.sin x ^ 2) := by
    have h := Real.sqrt_le_sqrt
      (show (1 : ℝ) ≤ 1 + b ^ 2 * Real.sin x ^ 2 by nlinarith [sq_nonneg (b * Real.sin x)])
    rwa [Real.sqrt_one] at h
  have hpos : 0 < Real.sqrt (1 + b ^ 2 * Real.sin x ^ 2) := by linarith
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, abs_mul, abs_of_nonneg hb]
  have hc : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
  nlinarith

/-- The squared slope of the hairclip is at most `b²` when `b ≥ 0`. -/
theorem deriv_sq_le {b : ℝ} (hb : 0 ≤ b) (x : ℝ) :
    deriv (fun y : ℝ => Real.arsinh (b * Real.sin y)) x ^ 2 ≤ b ^ 2 := by
  rw [(hasDerivAt_arsinh_mul_sin b x).deriv]
  have h := (abs_slope_le hb).1 x
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- The normalized one-dimensional heat weight `(4πτ)^{-1/2} e^{-(x - p₁)²/(4τ)}` has total
integral `1` for `τ > 0` (Gaussian integral `∫ e^{-x²/(4τ)} dx = √(4πτ)`, after translating by
`p₁`), and it is integrable. -/
theorem integrable_and_integral_heatWeight {τ : ℝ} (hτ : 0 < τ) (p₁ : ℝ) :
    Integrable (fun x : ℝ => (4 * π * τ) ^ (-(1 : ℝ) / 2) *
        Real.exp (-(1 / (4 * τ)) * (x - p₁) ^ 2)) ∧
      (∫ x : ℝ, (4 * π * τ) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / (4 * τ)) * (x - p₁) ^ 2)) = 1 := by
  have hb : 0 < 1 / (4 * τ) := by positivity
  refine ⟨((integrable_exp_neg_mul_sq hb).comp_sub_right p₁).const_mul _, ?_⟩
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun x : ℝ => Real.exp (-(1 / (4 * τ)) * x ^ 2)) p₁,
    integral_gaussian]
  have h4 : 0 < 4 * π * τ := by positivity
  rw [show π / (1 / (4 * τ)) = 4 * π * τ by field_simp, Real.sqrt_eq_rpow, ← Real.rpow_add h4]
  norm_num

/-- **Gaussian length of the time-zero hairclip.** Let `τ > 0`, let `(p₁, p₂)` be a centre and
let `q ≥ 0`. The Gaussian-weighted length
`∫ (4πτ)^{-1/2} e^{-((x - p₁)² + (u(x) - p₂)²)/(4τ)} √(1 + u'(x)²) dx` of the graph
`u(x) = arsinh (q sin x)` exists (the integrand is integrable) and is at most `√(1 + q²)`.
The term `(u - p₂)² ≥ 0` is dropped from the exponent, `u'² ≤ q²` (from `q ≥ 0`) bounds the
arclength factor, and the remaining heat weight has integral `1` (from `τ > 0`). -/
theorem gaussianLength_le {τ q : ℝ} (p₁ p₂ : ℝ) (hτ : 0 < τ) (hq : 0 ≤ q) :
    Integrable (fun x : ℝ => (4 * Real.pi * τ) ^ (-(1 : ℝ) / 2) *
        Real.exp (-((x - p₁) ^ 2 + (Real.arsinh (q * Real.sin x) - p₂) ^ 2) / (4 * τ)) *
        Real.sqrt (1 + deriv (fun y : ℝ => Real.arsinh (q * Real.sin y)) x ^ 2)) ∧
      (∫ x : ℝ, (4 * Real.pi * τ) ^ (-(1 : ℝ) / 2) *
        Real.exp (-((x - p₁) ^ 2 + (Real.arsinh (q * Real.sin x) - p₂) ^ 2) / (4 * τ)) *
        Real.sqrt (1 + deriv (fun y : ℝ => Real.arsinh (q * Real.sin y)) x ^ 2)) ≤
        Real.sqrt (1 + q ^ 2) := by
  obtain ⟨hgi, hgint⟩ := integrable_and_integral_heatWeight hτ p₁
  set u : ℝ → ℝ := fun y => Real.arsinh (q * Real.sin y) with hu
  set f : ℝ → ℝ := fun x => (4 * Real.pi * τ) ^ (-(1 : ℝ) / 2) *
    Real.exp (-((x - p₁) ^ 2 + (u x - p₂) ^ 2) / (4 * τ)) *
    Real.sqrt (1 + deriv u x ^ 2) with hf
  set g : ℝ → ℝ := fun x => (4 * π * τ) ^ (-(1 : ℝ) / 2) *
    Real.exp (-(1 / (4 * τ)) * (x - p₁) ^ 2) with hg
  have hc : 0 ≤ (4 * Real.pi * τ) ^ (-(1 : ℝ) / 2) := by positivity
  have hfnn : ∀ x, 0 ≤ f x := fun x => by positivity
  have hle : ∀ x, f x ≤ Real.sqrt (1 + q ^ 2) * g x := by
    intro x
    have hexp : Real.exp (-((x - p₁) ^ 2 + (u x - p₂) ^ 2) / (4 * τ)) ≤
        Real.exp (-(1 / (4 * τ)) * (x - p₁) ^ 2) := by
      apply Real.exp_le_exp.mpr
      have h4 : 0 < 4 * τ := by positivity
      rw [div_le_iff₀ h4]
      have : -(1 / (4 * τ)) * (x - p₁) ^ 2 * (4 * τ) = -(x - p₁) ^ 2 := by
        field_simp
      nlinarith [sq_nonneg (u x - p₂)]
    have hsq : Real.sqrt (1 + deriv u x ^ 2) ≤ Real.sqrt (1 + q ^ 2) :=
      Real.sqrt_le_sqrt (by linarith [deriv_sq_le hq x])
    simp only [hf, hg]
    calc (4 * Real.pi * τ) ^ (-(1 : ℝ) / 2) *
          Real.exp (-((x - p₁) ^ 2 + (u x - p₂) ^ 2) / (4 * τ)) * Real.sqrt (1 + deriv u x ^ 2)
        ≤ (4 * Real.pi * τ) ^ (-(1 : ℝ) / 2) *
          Real.exp (-(1 / (4 * τ)) * (x - p₁) ^ 2) * Real.sqrt (1 + q ^ 2) := by
          gcongr
      _ = _ := by ring
  have hmeas : Measurable f := by
    have hd : Measurable (deriv u) := measurable_deriv u
    have hu' : Measurable u :=
      (Real.continuous_arsinh.comp (continuous_const.mul Real.continuous_sin)).measurable
    simp only [hf]
    fun_prop
  have hfi : Integrable f := by
    refine Integrable.mono' (hgi.const_mul (Real.sqrt (1 + q ^ 2)))
      hmeas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hfnn x)]
    exact hle x
  refine ⟨hfi, ?_⟩
  calc (∫ x, f x) ≤ ∫ x, Real.sqrt (1 + q ^ 2) * g x :=
        integral_mono hfi (hgi.const_mul _) hle
    _ = Real.sqrt (1 + q ^ 2) := by
        rw [integral_const_mul, hgint, mul_one]

/-- **Excess bound.** For every real `q`,
`√(1 + q²) - 1 = q² / (√(1 + q²) + 1)` (rationalize), and this is at most `q²/2` because the
denominator is at least `2`. -/
theorem excess_eq_le (q : ℝ) :
    Real.sqrt (1 + q ^ 2) - 1 = q ^ 2 / (Real.sqrt (1 + q ^ 2) + 1) ∧
      q ^ 2 / (Real.sqrt (1 + q ^ 2) + 1) ≤ q ^ 2 / 2 := by
  have hs : Real.sqrt (1 + q ^ 2) ^ 2 = 1 + q ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : 1 ≤ Real.sqrt (1 + q ^ 2) := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + q ^ 2 by nlinarith [sq_nonneg q])
    rwa [Real.sqrt_one] at h
  have hpos : 0 < Real.sqrt (1 + q ^ 2) + 1 := by linarith
  refine ⟨?_, div_le_div_of_nonneg_left (sq_nonneg q) two_pos (by linarith)⟩
  rw [eq_div_iff hpos.ne']
  nlinarith

/-- **The peak.** At `x = π/2` the hairclip `u(x) = arsinh (b sin x)` has a horizontal tangent
(`u'(π/2) = 0`, since `cos (π/2) = 0`) and height `arsinh b` (since `sin (π/2) = 1`). -/
theorem peak_slope_height (b : ℝ) :
    deriv (fun y : ℝ => Real.arsinh (b * Real.sin y)) (Real.pi / 2) = 0 ∧
      Real.arsinh (b * Real.sin (Real.pi / 2)) = Real.arsinh b := by
  rw [(hasDerivAt_arsinh_mul_sin b (π / 2)).deriv]
  simp

/-- **Speed of the peak.** With `b = q e^{-s}`, the peak height `arsinh (b sin (π/2))` has
time derivative `-b / √(1 + b²)` at time `t` (chain rule, with `b' = -b`). -/
theorem hasDerivAt_peak_height (q t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.arsinh (q * Real.exp (-s) * Real.sin (Real.pi / 2)))
      (-(q * Real.exp (-t)) / Real.sqrt (1 + (q * Real.exp (-t)) ^ 2)) t := by
  simp only [Real.sin_pi_div_two, mul_one]
  have h := (((hasDerivAt_neg t).exp).const_mul q).arsinh
  convert h using 1
  ring

/-- **Peak speed at time one.** For every `q`,
`q e^{-1} / √(1 + (q e^{-1})²) = q / √(e² + q²)`, and for `0 ≤ q ≤ 1` this is at least
`q / √(e² + 1)` (the denominator grows when `q²` is replaced by `1 ≥ q²`). -/
theorem peak_curvature_at_one {q : ℝ} :
    q * Real.exp (-1) / Real.sqrt (1 + (q * Real.exp (-1)) ^ 2) =
        q / Real.sqrt (Real.exp 2 + q ^ 2) ∧
      (0 ≤ q → q ≤ 1 → q / Real.sqrt (Real.exp 2 + 1) ≤ q / Real.sqrt (Real.exp 2 + q ^ 2)) := by
  refine ⟨?_, fun hq0 hq1 => ?_⟩
  · have hac : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have hkey : 1 + (q * Real.exp (-1)) ^ 2 = Real.exp (-1) ^ 2 * (Real.exp 2 + q ^ 2) := by
      rw [h2]
      linear_combination (-(1 + Real.exp (-1) * Real.exp 1)) * hac
    have hpos : 0 < Real.sqrt (Real.exp 2 + q ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [hkey, Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le]
    field_simp
  · apply div_le_div_of_nonneg_left hq0 (Real.sqrt_pos.mpr (by positivity))
    exact Real.sqrt_le_sqrt (by nlinarith)

/-- `√(e² + 1) < 3`, since `e² < 8`. -/
theorem sqrt_exp_two_add_one_lt_three : Real.sqrt (Real.exp 2 + 1) < 3 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have hpos := Real.exp_pos 1
  rw [Real.sqrt_lt' (by norm_num), h2]
  nlinarith

/-- **The exponent `α > ½` fails.** For `α > ½` and any real `C` there is `q ∈ (0, 1]` with
`C (q²/2)^α < q / √(e² + 1)`. Since `(q²/2)^α ≤ q^{2α} = q · q^{2α - 1}` for `q ≤ 1`, it suffices
to take `q^{2α - 1} ≤ 1/(3 max(C, 0) + 3)`, using `√(e² + 1) < 3`. -/
theorem exists_power_bound_fails {α : ℝ} (hα : 1 / 2 < α) (C : ℝ) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ C * (q ^ 2 / 2) ^ α < q / Real.sqrt (Real.exp 2 + 1) := by
  set D : ℝ := max C 0 + 1 with hD
  have hD0 : 0 < D := by positivity
  have hβ : 0 < 2 * α - 1 := by linarith
  set ε : ℝ := 1 / (3 * D) with hε
  have hε0 : 0 < ε := by positivity
  set q : ℝ := min 1 (ε ^ (1 / (2 * α - 1))) with hqdef
  have hq0 : 0 < q := lt_min one_pos (Real.rpow_pos_of_pos hε0 _)
  have hq1 : q ≤ 1 := min_le_left _ _
  refine ⟨q, hq0, hq1, ?_⟩
  have hqβ : q ^ (2 * α - 1) ≤ ε := by
    calc q ^ (2 * α - 1) ≤ (ε ^ (1 / (2 * α - 1))) ^ (2 * α - 1) :=
          Real.rpow_le_rpow hq0.le (min_le_right _ _) hβ.le
      _ = ε := by
          rw [← Real.rpow_mul hε0.le, one_div_mul_cancel hβ.ne', Real.rpow_one]
  have hsplit : (q ^ 2) ^ α = q * q ^ (2 * α - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, Real.rpow_sub hq0, Real.rpow_one]
    field_simp
    ring_nf
  have hpow : (q ^ 2 / 2) ^ α ≤ q * ε := by
    calc (q ^ 2 / 2) ^ α ≤ (q ^ 2) ^ α :=
          Real.rpow_le_rpow (by positivity) (by linarith [sq_nonneg q]) (by linarith)
      _ = q * q ^ (2 * α - 1) := hsplit
      _ ≤ q * ε := mul_le_mul_of_nonneg_left hqβ hq0.le
  have hnn : 0 ≤ (q ^ 2 / 2) ^ α := by positivity
  have hs3 := sqrt_exp_two_add_one_lt_three
  have hspos : 0 < Real.sqrt (Real.exp 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  calc C * (q ^ 2 / 2) ^ α ≤ D * (q ^ 2 / 2) ^ α :=
        mul_le_mul_of_nonneg_right (by simp only [hD]; linarith [le_max_left C 0]) hnn
    _ ≤ D * (q * ε) := mul_le_mul_of_nonneg_left hpow hD0.le
    _ = q / 3 := by simp only [hε]; field_simp
    _ < q / Real.sqrt (Real.exp 2 + 1) := div_lt_div_of_pos_left hq0 hspos hs3

/-- **No power bound with exponent above ½.** Let `α > ½`, and let `κ, δ : ℝ → ℝ` be any
functions with `0 ≤ δ q ≤ q²/2` and `κ q ≥ q / √(e² + 1)` for `q ∈ (0, 1]`. Then no constant
`C` satisfies `κ q ≤ C δ q ^ α` for all `q ∈ (0, 1]`. On the page `δ q` is the entropy excess
and `κ q` the peak curvature at time one of the hairclip with parameter `q`. This file proves
the inputs `√(1 + q²) - 1 ≤ q²/2` and `q / √(e² + q²) ≥ q / √(e² + 1)`; the definition of the
entropy, the bound `δ_q ≤ √(1 + q²) - 1` derived from `gaussianLength_le`, and the identification
of the peak speed with the curvature are not proved here. -/
theorem not_exists_power_bound {α : ℝ} (hα : 1 / 2 < α) (κ δ : ℝ → ℝ)
    (hδ0 : ∀ q : ℝ, 0 < q → q ≤ 1 → 0 ≤ δ q) (hδ : ∀ q : ℝ, 0 < q → q ≤ 1 → δ q ≤ q ^ 2 / 2)
    (hκ : ∀ q : ℝ, 0 < q → q ≤ 1 → q / Real.sqrt (Real.exp 2 + 1) ≤ κ q) :
    ¬ ∃ C : ℝ, ∀ q : ℝ, 0 < q → q ≤ 1 → κ q ≤ C * δ q ^ α := by
  rintro ⟨C, hC⟩
  obtain ⟨q, hq0, hq1, hlt⟩ := exists_power_bound_fails hα (max C 0)
  have h1 := hC q hq0 hq1
  have h2 := hκ q hq0 hq1
  have hnn : 0 ≤ δ q ^ α := Real.rpow_nonneg (hδ0 q hq0 hq1) α
  have h3 : δ q ^ α ≤ (q ^ 2 / 2) ^ α :=
    Real.rpow_le_rpow (hδ0 q hq0 hq1) (hδ q hq0 hq1) (by linarith)
  have h4 : C * δ q ^ α ≤ max C 0 * (q ^ 2 / 2) ^ α :=
    (mul_le_mul_of_nonneg_right (le_max_left C 0) hnn).trans
      (mul_le_mul_of_nonneg_left h3 (le_max_right C 0))
  linarith

/-- **The exponent ½ is consistent.** For `q ≥ 0`,
`q / √(e² + 1) = (√2 / √(e² + 1)) (q²/2)^{1/2}`, because `(q²/2)^{1/2} = q/√2`. So the lower
bound for the peak curvature at time one is exactly a constant multiple of `(q²/2)^{1/2}`. -/
theorem half_exponent_eq {q : ℝ} (hq : 0 ≤ q) :
    q / Real.sqrt (Real.exp 2 + 1) =
      Real.sqrt 2 / Real.sqrt (Real.exp 2 + 1) * (q ^ 2 / 2) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hq]
  have h2 : 0 < Real.sqrt 2 := by positivity
  field_simp

/-- **Arithmetic of the arc count.** For `R > 0`, the page's count `R/(2π)` of arcs, each of
length at least `2R`, times the weight lower bound `e^{-1/2} (4πR²)^{-1/2}`, equals
`e^{-1/2} R / (π √(4π))`. (The arc count itself is not proved here.) -/
theorem arcCount_eq {R : ℝ} (hR : 0 < R) :
    R / (2 * Real.pi) * (2 * R) * (Real.exp (-1 / 2) * (4 * Real.pi * R ^ 2) ^ (-(1 : ℝ) / 2)) =
      Real.exp (-1 / 2) * R / (Real.pi * Real.sqrt (4 * Real.pi)) := by
  have h4 : 0 ≤ 4 * Real.pi := by positivity
  have hs : 0 < Real.sqrt (4 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
    Real.sqrt_mul h4, Real.sqrt_sq hR.le]
  field_simp

/-- **Weight on the square.** For `R > 0` and a point `(x₁, x₂)` with `|x₁|, |x₂| ≤ R`, the
two-dimensional-scale heat weight `(4πR²)^{-1/2} e^{-(x₁² + x₂²)/(4R²)}` is at least
`e^{-1/2} (4πR²)^{-1/2}`, because `x₁² + x₂² ≤ 2R²`. -/
theorem weight_ge_on_square {R : ℝ} (hR : 0 < R) {x₁ x₂ : ℝ} (h₁ : |x₁| ≤ R) (h₂ : |x₂| ≤ R) :
    Real.exp (-1 / 2) * (4 * Real.pi * R ^ 2) ^ (-(1 : ℝ) / 2) ≤
      (4 * Real.pi * R ^ 2) ^ (-(1 : ℝ) / 2) * Real.exp (-(x₁ ^ 2 + x₂ ^ 2) / (4 * R ^ 2)) := by
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hR2 : 0 < 4 * R ^ 2 := by positivity
  rw [le_div_iff₀ hR2]
  have e1 : x₁ ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x₁]
  have e2 : x₂ ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x₂]
  nlinarith

/-- **The bound grows without limit.** `e^{-1/2} R / (π √(4π)) → ∞` as `R → ∞`, a positive
constant times `R`. -/
theorem tendsto_arcCount :
    Tendsto (fun R : ℝ => Real.exp (-1 / 2) * R / (Real.pi * Real.sqrt (4 * Real.pi)))
      atTop atTop := by
  have hc : 0 < Real.exp (-1 / 2) / (Real.pi * Real.sqrt (4 * Real.pi)) := by
    have : 0 < Real.sqrt (4 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    positivity
  convert tendsto_id.const_mul_atTop hc using 1
  funext R
  simp only [id]
  ring

/-- **Crossing the strip.** If `b ≥ sinh R`, then at every point `x = π/2 + jπ` (`j ∈ ℤ`) the
hairclip `arsinh (b sin x)` has absolute value at least `R`: there `sin x = ±1`, `arsinh` is odd
and increasing, and `arsinh (sinh R) = R`. -/
theorem le_abs_arsinh_mul_sin {b R : ℝ} (hb : Real.sinh R ≤ b) (j : ℤ) :
    R ≤ |Real.arsinh (b * Real.sin (Real.pi / 2 + j * Real.pi))| := by
  have hR : R ≤ Real.arsinh b := by
    rw [← Real.arsinh_sinh R]
    exact Real.arsinh_le_arsinh.mpr hb
  rw [Real.sin_add_int_mul_pi, Real.sin_pi_div_two, mul_one]
  rcases Int.even_or_odd j with hj | hj
  · rw [hj.neg_one_zpow, mul_one]
    exact hR.trans (le_abs_self _)
  · rw [hj.neg_one_zpow, mul_neg_one, Real.arsinh_neg, abs_neg]
    exact hR.trans (le_abs_self _)

end RicciFlow.MeanCurvatureFlow.Hairclip
