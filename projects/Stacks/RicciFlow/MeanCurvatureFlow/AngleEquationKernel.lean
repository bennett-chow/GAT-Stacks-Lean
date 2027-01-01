/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# One-variable estimates for the tangent-angle equation

Source: the existence proof for curve shortening flow,
`threetheorems/mean-curvature-flow/curve-shortening-flow/existence.html`
(anchors `#solve`, `#fixed`, `#bounds`, `#round`, `#center`, `#tail`).
There `u = s/q` is normalized arclength, `θ` the tangent angle and `φ = θ - u` the periodic
angle error, so `k = θ_u = 1 + φ_u` and `∫₀^{2π} k du = 2π` for any regular closed curve making
one positive turn, even when the curvature changes sign. In this gauge `φ` solves
`φ_τ = φ_uu + λ k`, and the solution is built by Duhamel's formula with the one-dimensional
heat kernel. This file checks the explicit one-variable computations used in that argument.
It does not formalize the angle equation, the fixed-point argument or the flow.

* The heat kernel `G_h(z) = (4πh)^{-1/2} exp(-z²/(4h))`, `h > 0`, has mass one
  (`integral_gaussianKernel`), derivative `G_h'(z) = -z/(2h) G_h(z)`
  (`hasDerivAt_gaussianKernel`), and `∫ |G_h'| = 1/√(πh) = 2 G_h(0)`
  (`integral_abs_deriv_gaussianKernel`, `two_mul_gaussianKernel_zero`). Hence a forcing term
  with `|f| ≤ F` gives `|∫ G_h'(x - z) f(z) dz| ≤ F/√(πh)`
  (`abs_integral_deriv_gaussianKernel_mul_le`).
* The time integral of that bound: `∫₀^h (π(h - r))^{-1/2} dr = 2√(h/π)`
  (`integral_inv_sqrt_pi_mul_sub`), so `∫₀^b (1 + (π(b - r))^{-1/2}) dr = b + 2√(b/π)`, the
  contraction factor of `#fixed` (`integral_one_add_inv_sqrt_pi_mul_sub`).
* The Beta integral `∫₀^h dr / √(r(h - r)) = π` of `#bounds` (`integral_inv_sqrt_mul_sub`).
* The mean-square identity of `#round`: if `∫₀^{2π} k = 2π` and `c` is the mean of `k²`, then
  `∫₀^{2π} (k - 1)² = 2π(c - 1)`, so `c ≥ 1` (`integral_sub_one_sq`, `one_le_meanSquare`).
* The absorption step of `#bounds` (`le_of_le_add_absorb`) and the tail weight of `#tail`
  (`exp_neg_integral_le`; the normalization `∫₀^∞ e^{-h} dh = 1` is Mathlib's
  `integral_exp_neg_Ioi_zero`).
-/

namespace RicciFlow.MeanCurvatureFlow.AngleEquationKernel

open MeasureTheory Real Set Filter Topology

/-- The one-dimensional heat kernel at time `h`:
`G_h(z) = (4πh)^{-1/2} exp(-z²/(4h))`. For `h > 0` it has mass one
(`integral_gaussianKernel`); that it solves `∂_h G = ∂_z² G` is not proved here.
For `h ≤ 0` the formula is junk. -/
noncomputable def gaussianKernel (h z : ℝ) : ℝ :=
  (4 * π * h) ^ (-(1 : ℝ) / 2) * Real.exp (-z ^ 2 / (4 * h))

/-- The kernel in the form `A · exp(-b z²)` with `b = 1/(4h)`, used with Mathlib's Gaussian
integrals. -/
lemma gaussianKernel_eq (h z : ℝ) :
    gaussianKernel h z = (4 * π * h) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / (4 * h)) * z ^ 2) := by
  unfold gaussianKernel
  congr 2
  ring

/-- The normalizing constant: `(4πh)^{-1/2} = 1/(2√(πh))` for `h > 0`. -/
lemma rpow_four_pi_mul (h : ℝ) (hh : 0 < h) :
    (4 * π * h) ^ (-(1 : ℝ) / 2) = 1 / (2 * Real.sqrt (π * h)) := by
  have h1 : (-(1 : ℝ) / 2) = -(1 / 2) := by ring
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h1, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, mul_assoc,
    Real.sqrt_mul (by norm_num), h4, one_div]

/-- **Mass one.** For `h > 0`, `∫ G_h(z) dz = 1`. This is Mathlib's Gaussian integral
`∫ exp(-b z²) = √(π/b)` with `b = 1/(4h)`; the hypothesis `h > 0` makes `b > 0` and fixes the
normalizing constant. -/
theorem integral_gaussianKernel {h : ℝ} (hh : 0 < h) : ∫ z, gaussianKernel h z = 1 := by
  simp_rw [gaussianKernel_eq]
  rw [integral_const_mul, integral_gaussian]
  have hpos : 0 < 4 * π * h := by positivity
  have hq : π / (1 / (4 * h)) = 4 * π * h := by
    rw [div_div_eq_mul_div, div_one]
    ring
  rw [hq, Real.sqrt_eq_rpow, ← Real.rpow_add hpos]
  norm_num

/-- **Derivative of the kernel.** `G_h'(z) = -z/(2h) · G_h(z)`: differentiate
`exp(-z²/(4h))` by the chain rule. No sign condition on `h` is needed for this formula. -/
theorem hasDerivAt_gaussianKernel (h z : ℝ) :
    HasDerivAt (gaussianKernel h) (-z / (2 * h) * gaussianKernel h z) z := by
  have hp : HasDerivAt (fun z : ℝ => z ^ 2) (2 * z) z := by
    simpa using hasDerivAt_pow 2 z
  have hq : HasDerivAt (fun z : ℝ => -z ^ 2 / (4 * h)) (-(2 * z) / (4 * h)) z :=
    hp.neg.div_const (4 * h)
  have h2 := hq.exp.const_mul ((4 * π * h) ^ (-(1 : ℝ) / 2))
  change HasDerivAt (fun z => (4 * π * h) ^ (-(1 : ℝ) / 2) * Real.exp (-z ^ 2 / (4 * h))) _ z
  convert h2 using 1
  unfold gaussianKernel
  ring

/-- **The peak value.** For `h > 0`, `2 G_h(0) = 1/√(πh)`. -/
theorem two_mul_gaussianKernel_zero {h : ℝ} (hh : 0 < h) :
    2 * gaussianKernel h 0 = 1 / Real.sqrt (π * h) := by
  have hs : 0 < Real.sqrt (π * h) := Real.sqrt_pos.2 (by positivity)
  rw [gaussianKernel, rpow_four_pi_mul h hh]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, mul_one]
  field_simp

/-- The half-line moment `∫₀^∞ x exp(-b x²) dx = 1/(2b)` for `b > 0`, by the fundamental
theorem of calculus with antiderivative `-exp(-b x²)/(2b)`. -/
lemma integral_Ioi_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x in Ioi (0 : ℝ), x * Real.exp (-b * x ^ 2) = 1 / (2 * b) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => -(1 / (2 * b)) * Real.exp (-b * x ^ 2))
      (x * Real.exp (-b * x ^ 2)) x := by
    intro x
    have hp : HasDerivAt (fun z : ℝ => z ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have := ((hp.const_mul (-b)).exp).const_mul (-(1 / (2 * b)))
    convert this using 1
    rw [show -(1 / (2 * b)) * (Real.exp (-b * x ^ 2) * (-b * (2 * x))) =
      (b * (1 / b)) * (x * Real.exp (-b * x ^ 2)) by ring, mul_one_div_cancel hb.ne', one_mul]
  have ht : Tendsto (fun x : ℝ => -(1 / (2 * b)) * Real.exp (-b * x ^ 2)) atTop
      (𝓝 (-(1 / (2 * b)) * 0)) :=
    Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.2 hb)))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x)
    (integrable_mul_exp_neg_mul_sq hb).integrableOn ht]
  simp

/-- **The `L¹` norm of the kernel derivative.** For `h > 0`,
`∫ |G_h'(z)| dz = ∫ |z|/(2h) G_h(z) dz = 1/√(πh)`. The integrand is even, so the integral is
twice the half-line integral. With `A = (4πh)^{-1/2}` the prefactor of `G_h`, that is
`2 [A/(2h)] ∫₀^∞ z exp(-z²/(4h)) dz = 2 [A/(2h)] (2h) = 2A = 1/√(πh)`, where the half-line
moment alone is `2h`; `h > 0` makes that moment finite. -/
theorem integral_abs_deriv_gaussianKernel {h : ℝ} (hh : 0 < h) :
    ∫ z, |-z / (2 * h) * gaussianKernel h z| = 1 / Real.sqrt (π * h) := by
  have hA0 : 0 ≤ (4 * π * h) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  have key : ∀ z : ℝ, |-z / (2 * h) * gaussianKernel h z| =
      ((4 * π * h) ^ (-(1 : ℝ) / 2) / (2 * h)) *
        (|z| * Real.exp (-(1 / (4 * h)) * |z| ^ 2)) := by
    intro z
    rw [gaussianKernel_eq, sq_abs, abs_mul, abs_mul, abs_div, abs_neg, abs_of_nonneg hA0,
      abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : (0 : ℝ) < 2 * h)]
    ring
  simp_rw [key]
  have habs := integral_comp_abs (f := fun x : ℝ => ((4 * π * h) ^ (-(1 : ℝ) / 2) / (2 * h)) *
      (x * Real.exp (-(1 / (4 * h)) * x ^ 2)))
  rw [habs, integral_const_mul, integral_Ioi_mul_exp_neg_mul_sq (by positivity),
    rpow_four_pi_mul h hh]
  have hs : 0 < Real.sqrt (π * h) := Real.sqrt_pos.2 (by positivity)
  field_simp
  ring

/-- **Kernel derivative against a bounded forcing.** For `h > 0` and any `f` with
`|f(z)| ≤ F` for all `z`, `|∫ G_h'(x - z) f(z) dz| ≤ F/√(πh)`. The bound uses only
`∫ |G_h'| = 1/√(πh)` (`integral_abs_deriv_gaussianKernel`) and translation invariance of
Lebesgue measure; no measurability or periodicity of `f` is assumed (if the product is not
integrable, the Bochner integral is `0` and the bound is trivial). -/
theorem abs_integral_deriv_gaussianKernel_mul_le {h F : ℝ} (hh : 0 < h) (f : ℝ → ℝ)
    (hf : ∀ z, |f z| ≤ F) (x : ℝ) :
    |∫ z, deriv (gaussianKernel h) (x - z) * f z| ≤ F / Real.sqrt (π * h) := by
  have hderiv : deriv (gaussianKernel h) = fun z => -z / (2 * h) * gaussianKernel h z :=
    funext fun z => (hasDerivAt_gaussianKernel h z).deriv
  have hgint : Integrable (fun z => |-z / (2 * h) * gaussianKernel h z|) :=
    Integrable.of_integral_ne_zero (by rw [integral_abs_deriv_gaussianKernel hh]; positivity)
  have hgx := hgint.comp_sub_left x
  have hsub := integral_sub_left_eq_self (fun z => |-z / (2 * h) * gaussianKernel h z|)
    volume x
  rw [hderiv]
  calc |∫ z, -(x - z) / (2 * h) * gaussianKernel h (x - z) * f z|
      ≤ ∫ z, F * |-(x - z) / (2 * h) * gaussianKernel h (x - z)| := by
        have hle := norm_integral_le_of_norm_le (μ := volume)
          (f := fun z => -(x - z) / (2 * h) * gaussianKernel h (x - z) * f z)
          (hgx.const_mul F) (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hf z) (abs_nonneg _))
        rwa [Real.norm_eq_abs] at hle
    _ = F / Real.sqrt (π * h) := by
        rw [integral_const_mul, hsub, integral_abs_deriv_gaussianKernel hh]
        ring

/-- **Time integral of the kernel bound.** For `h > 0`,
`∫₀^h dr/√(π(h - r)) = 2√(h/π)`. The integrand is improper at `r = h`; the proof uses the
continuous antiderivative `-2√(h - r)/√π` on `[0, h]`, whose derivative is nonnegative, so the
integrand is integrable. -/
theorem integral_inv_sqrt_pi_mul_sub {h : ℝ} (hh : 0 < h) :
    ∫ r in (0)..h, 1 / Real.sqrt (π * (h - r)) = 2 * Real.sqrt (h / π) := by
  have hsπ : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have hcont : ContinuousOn (fun r : ℝ => -(2 / Real.sqrt π) * Real.sqrt (h - r)) (Icc 0 h) :=
    (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
      |>.continuousOn
  have hderiv : ∀ r ∈ Ioo 0 h, HasDerivAt (fun r : ℝ => -(2 / Real.sqrt π) * Real.sqrt (h - r))
      (1 / Real.sqrt (π * (h - r))) r := by
    intro r hr
    have hpos : 0 < h - r := sub_pos.2 hr.2
    have hs : 0 < Real.sqrt (h - r) := Real.sqrt_pos.2 hpos
    have := (((hasDerivAt_id' r).const_sub h).sqrt hpos.ne').const_mul (-(2 / Real.sqrt π))
    convert this using 1
    rw [Real.sqrt_mul Real.pi_pos.le]
    field_simp
  have hnn : ∀ r ∈ Ioo 0 h, 0 ≤ 1 / Real.sqrt (π * (h - r)) := fun r _ => by positivity
  have hint : IntervalIntegrable (fun r => 1 / Real.sqrt (π * (h - r))) volume 0 h :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le).2
      (intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv hnn)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh.le hcont hderiv hint]
  simp only [sub_self, Real.sqrt_zero, mul_zero, sub_zero, zero_sub]
  rw [Real.sqrt_div hh.le]
  ring

/-- **The contraction factor.** For `b > 0`,
`∫₀^b (1 + 1/√(π(b - r))) dr = b + 2√(b/π)`: an upper bound for the operator norm of the
Duhamel time integral in `#fixed`, from `integral_inv_sqrt_pi_mul_sub`. For the contraction this
bound is multiplied by the Lipschitz bound `12π K²` of the forcing. -/
theorem integral_one_add_inv_sqrt_pi_mul_sub {b : ℝ} (hb : 0 < b) :
    ∫ r in (0)..b, (1 + 1 / Real.sqrt (π * (b - r))) = b + 2 * Real.sqrt (b / π) := by
  have hint : IntervalIntegrable (fun r => 1 / Real.sqrt (π * (b - r))) volume 0 b :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero
      (by rw [integral_inv_sqrt_pi_mul_sub hb]; positivity)
  rw [intervalIntegral.integral_add intervalIntegrable_const hint,
    integral_inv_sqrt_pi_mul_sub hb, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    mul_one]

/-- **The Beta integral.** For `h > 0`, `∫₀^h dr/√(r(h - r)) = π`. The antiderivative is
`arcsin((2r - h)/h)`, continuous on `[0, h]` with derivative `1/√(r(h - r))` on `(0, h)`
(the page uses the equivalent substitution `r = h sin² v`, not formalized here), and
`arcsin 1 - arcsin(-1) = π`. The integrand is improper at both ends; nonnegativity of the
derivative gives integrability. -/
theorem integral_inv_sqrt_mul_sub {h : ℝ} (hh : 0 < h) :
    ∫ r in (0)..h, 1 / Real.sqrt (r * (h - r)) = π := by
  have hcont : ContinuousOn (fun r : ℝ => Real.arcsin ((2 * r - h) / h)) (Icc 0 h) :=
    (Real.continuous_arcsin.comp
      (((continuous_const.mul continuous_id).sub continuous_const).div_const h)).continuousOn
  have hderiv : ∀ r ∈ Ioo 0 h, HasDerivAt (fun r : ℝ => Real.arcsin ((2 * r - h) / h))
      (1 / Real.sqrt (r * (h - r))) r := by
    intro r hr
    have hrh : 0 < r * (h - r) := mul_pos hr.1 (sub_pos.2 hr.2)
    have hs : 0 < Real.sqrt (r * (h - r)) := Real.sqrt_pos.2 hrh
    have hu : HasDerivAt (fun r : ℝ => (2 * r - h) / h) (2 * 1 / h) r :=
      (((hasDerivAt_id' r).const_mul 2).sub_const h).div_const h
    have h1 : (2 * r - h) / h ≠ -1 := by
      intro he
      rw [div_eq_iff hh.ne'] at he
      linarith [hr.1]
    have h2 : (2 * r - h) / h ≠ 1 := by
      intro he
      rw [div_eq_iff hh.ne'] at he
      linarith [hr.2]
    refine ((Real.hasDerivAt_arcsin h1 h2).comp r hu).congr_deriv ?_
    have e : 1 - ((2 * r - h) / h) ^ 2 = (2 * Real.sqrt (r * (h - r)) / h) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hrh.le]
      field_simp
      ring
    rw [e, Real.sqrt_sq (by positivity)]
    field_simp
  have hnn : ∀ r ∈ Ioo 0 h, 0 ≤ 1 / Real.sqrt (r * (h - r)) := fun r _ => by positivity
  have hint : IntervalIntegrable (fun r => 1 / Real.sqrt (r * (h - r))) volume 0 h :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le).2
      (intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv hnn)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh.le hcont hderiv hint]
  rw [show (2 * h - h) / h = 1 by rw [show 2 * h - h = h by ring, div_self hh.ne'],
    show (2 * 0 - h) / h = -1 by rw [show 2 * 0 - h = -h by ring, neg_div, div_self hh.ne'],
    Real.arcsin_one, Real.arcsin_neg_one]
  ring

/-- **Mean-square identity.** Let `k` be the curvature as a function of the normalized
arclength `u = s/q ∈ [0, 2π]`, with `k²` integrable and `∫₀^{2π} k du = 2π` (one positive
turn; this holds for every regular closed curve turning once, even if `k` changes sign).
Integrating `k` against the tangent angle instead would give `∫ k² du`. With
`c = (1/2π) ∫₀^{2π} k²`, `∫₀^{2π} (k - 1)² = 2π(c - 1)`: expand the square and use the
turning hypothesis for the cross term. That hypothesis also forces `k` to be integrable, since
a non-integrable `k` has interval integral `0`. -/
theorem integral_sub_one_sq {k : ℝ → ℝ}
    (hk2 : IntervalIntegrable (fun u => k u ^ 2) volume 0 (2 * π))
    (hmean : (∫ u in (0)..2 * π, k u) = 2 * π) :
    (∫ u in (0)..2 * π, (k u - 1) ^ 2) =
      2 * π * ((1 / (2 * π)) * (∫ u in (0)..2 * π, k u ^ 2) - 1) := by
  have hk : IntervalIntegrable k volume 0 (2 * π) :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero (by rw [hmean]; positivity)
  have hexp : ∀ u, (k u - 1) ^ 2 = (k u ^ 2 - 2 * k u) + 1 := fun u => by ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_add (hk2.sub (hk.const_mul 2)) intervalIntegrable_const,
    intervalIntegral.integral_sub hk2 (hk.const_mul 2), intervalIntegral.integral_const_mul,
    hmean, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_sub, ← mul_assoc (2 * π),
    mul_one_div_cancel (by positivity), one_mul]
  ring

/-- **The mean of `k²` is at least one.** Under the hypotheses of `integral_sub_one_sq`,
`c = (1/2π) ∫₀^{2π} k² ≥ 1`, since `2π(c - 1) = ∫ (k - 1)² ≥ 0`. -/
theorem one_le_meanSquare {k : ℝ → ℝ}
    (hk2 : IntervalIntegrable (fun u => k u ^ 2) volume 0 (2 * π))
    (hmean : (∫ u in (0)..2 * π, k u) = 2 * π) :
    1 ≤ (1 / (2 * π)) * (∫ u in (0)..2 * π, k u ^ 2) := by
  have h0 : 0 ≤ ∫ u in (0)..2 * π, (k u - 1) ^ 2 :=
    intervalIntegral.integral_nonneg (by positivity) (fun u _ => sq_nonneg _)
  rw [integral_sub_one_sq hk2 hmean] at h0
  exact sub_nonneg.1 ((mul_nonneg_iff_of_pos_left (by positivity)).1 h0)

/-- **Absorption.** If `M ≥ 0`, `M ≤ C + 2Cb + Cπ√b · M` and the small-time condition
`Cπ√b ≤ 1/2` holds, then `M ≤ 2(C + 2Cb)`: the last term is at most `M/2` and is absorbed into
the left side. Only `M ≥ 0` is needed among the sign conditions. -/
theorem le_of_le_add_absorb {C b M : ℝ} (hM : 0 ≤ M)
    (hle : M ≤ C + 2 * C * b + C * π * Real.sqrt b * M)
    (hsmall : C * π * Real.sqrt b ≤ 1 / 2) :
    M ≤ 2 * (C + 2 * C * b) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hsmall) hM]

/-- **Tail weight.** If `c ≥ 1` on `[τ, τ + h]` with `h ≥ 0` and `c` integrable there, then
`exp(-∫_τ^{τ+h} c) ≤ e^{-h}`, since `∫_τ^{τ+h} c ≥ h`. This is the bound on the ratio
`q(τ + h)/q(τ)` in `#tail`; integrability is needed because a non-integrable `c` has interval
integral `0`. -/
theorem exp_neg_integral_le {c : ℝ → ℝ} {τ h : ℝ} (hh : 0 ≤ h)
    (hc : IntervalIntegrable c volume τ (τ + h)) (hc1 : ∀ s ∈ Icc τ (τ + h), 1 ≤ c s) :
    Real.exp (-(∫ s in τ..τ + h, c s)) ≤ Real.exp (-h) := by
  have h1 : h ≤ ∫ s in τ..τ + h, c s := by
    have := intervalIntegral.integral_mono_on (by linarith : τ ≤ τ + h)
      intervalIntegrable_const hc hc1
    simpa using this
  exact Real.exp_le_exp.2 (by linarith)

end RicciFlow.MeanCurvatureFlow.AngleEquationKernel
