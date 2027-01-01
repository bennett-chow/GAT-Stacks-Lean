/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Group.Integral

/-! # One-variable facts behind the two-moduli test for the heat equation

Source: ricciflow.org, *Foundations*, heat kernel estimate, "When time regularity helps the
heat equation" (`foundations/heat-kernel-estimate/two-moduli.html`, sections `#periodic`,
`#suffices`, `#criterion`, `#answer`).

Let `K u z = (4πu)^(-1/2) exp(-z²/(4u))` be the heat kernel on the line at time `u > 0`
(normalized so that `∂_u K = ∂_z² K` and `∫ K u z dz = 1`). This file proves:

* the scaling law `K u z = u^(-1/2) K 1 (z/√u)`, the first derivative
  `∂_z K = -z/(2u) · K`, the second derivative `∂_z² K = K · (z²/(4u²) - 1/(2u))`, and its
  scaling `∂_z² K u z = u^(-3/2) · (∂_z² K 1)(z/√u)` (the case `n = 1`, `j = 2` of
  `D^j K_u(z) = u^(-(n+j)/2) (D^j K_1)(z/√u)`);
* the first derivative is integrable and has integral `0`;
* the exact absolute integral `∫ |∂_z² K u z| dz = 2 / (√(2πe) · u)`. This is the bound
  `∫ |D² K_u| ≤ C/u` used in `#suffices`, with the sharp constant `C = 2/√(2πe)` in one variable;
* the two Dini-test examples: for `0 < α ≤ 1`, `∫₀¹ (√r)^α / r dr = 2/α`, the spatial term
  `∫₀¹ ω(√r) dr/r` for the Hölder modulus `ω(s) = s^α` (finite, so Hölder moduli pass the test;
  with `ν(s) = s^α` as well the Dini integral of the minimum is `1/α`, see below), while
  `r ↦ 1/(r(1 - log r))` is not integrable
  on `(0, 1]` (the continuous modulus `m(r) = 1/(1 - log r)`, with `m(0⁺) = 0`, fails it);
* a concave function `ω` on `[0, 1]` with `ω 0 ≥ 0` is subadditive there.

The heat-equation estimates themselves (`‖D² P_u H_r‖ ≤ C′ m(r)/r` and the `C²` criterion)
are not proved here; these are the one-variable ingredients they use.
-/

open MeasureTheory Set Filter Topology

namespace RicciFlow.Analysis.TwoModuliDini

/-- The heat kernel on the real line, `K u z = (4πu)^(-1/2) · exp(-z²/(4u))`. It is meant for
times `u > 0`; for `u ≤ 0` the value is a junk value with no meaning (the derivative identities
below hold for every `u` only as formal identities). -/
noncomputable def heatKernel1 (u z : ℝ) : ℝ :=
  (4 * Real.pi * u) ^ (-(1 : ℝ) / 2) * Real.exp (-z ^ 2 / (4 * u))

/-- The heat kernel is positive at positive times. -/
theorem heatKernel1_pos {u : ℝ} (hu : 0 < u) (z : ℝ) : 0 < heatKernel1 u z :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

/-- The heat kernel is even in the space variable. -/
theorem heatKernel1_neg (u z : ℝ) : heatKernel1 u (-z) = heatKernel1 u z := by
  simp only [heatKernel1, neg_sq]

/-- **Scaling law.** For `u > 0`, `K u z = u^(-1/2) · K 1 (z/√u)`: the kernel at time `u` is the
kernel at time `1`, stretched by `√u` in space and scaled to keep unit mass. -/
theorem heatKernel1_eq_scale {u : ℝ} (hu : 0 < u) (z : ℝ) :
    heatKernel1 u z = u ^ (-(1 : ℝ) / 2) * heatKernel1 1 (z / Real.sqrt u) := by
  have hs : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
  have he : -(z / Real.sqrt u) ^ 2 / (4 * 1) = -z ^ 2 / (4 * u) := by
    rw [div_pow, hs]; ring
  simp only [heatKernel1]
  rw [he, show (4 * Real.pi * u) = u * (4 * Real.pi * 1) by ring,
    Real.mul_rpow hu.le (by positivity)]
  ring

/-- **First derivative.** `∂_z K u z = -z/(2u) · K u z`. As an identity of functions of `z` this
holds for every real `u` (both sides are junk when `u ≤ 0`). -/
theorem hasDerivAt_heatKernel1 (u z : ℝ) :
    HasDerivAt (heatKernel1 u) (-z / (2 * u) * heatKernel1 u z) z := by
  have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
  have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / (4 * u)) (-(2 * z) / (4 * u)) z :=
    hp.neg.div_const (4 * u)
  have h2 := h1.exp.const_mul ((4 * Real.pi * u) ^ (-(1 : ℝ) / 2))
  change HasDerivAt (fun x => (4 * Real.pi * u) ^ (-(1 : ℝ) / 2) * Real.exp (-x ^ 2 / (4 * u))) _ z
  convert h2 using 1
  simp only [heatKernel1]
  ring

/-- The first derivative as a function: `∂_z K u = fun z ↦ -z/(2u) · K u z`. -/
theorem deriv_heatKernel1 (u : ℝ) :
    deriv (heatKernel1 u) = fun z => -z / (2 * u) * heatKernel1 u z :=
  funext fun z => (hasDerivAt_heatKernel1 u z).deriv

/-- The derivative of `z ↦ -z/(2u) · K u z` is `K u z · (z²/(4u²) - 1/(2u))`
(product rule with `hasDerivAt_heatKernel1`). -/
theorem hasDerivAt_deriv_heatKernel1 (u z : ℝ) :
    HasDerivAt (fun x : ℝ => -x / (2 * u) * heatKernel1 u x)
      (heatKernel1 u z * (z ^ 2 / (4 * u ^ 2) - 1 / (2 * u))) z := by
  have h1 : HasDerivAt (fun x : ℝ => -x / (2 * u)) (-1 / (2 * u)) z :=
    (hasDerivAt_id z).neg.div_const (2 * u)
  convert h1.mul (hasDerivAt_heatKernel1 u z) using 1
  ring

/-- **Second derivative.** `∂_z² K u z = K u z · (z²/(4u²) - 1/(2u))`. It is negative for
`|z| < √(2u)` and positive for `|z| > √(2u)` when `u > 0`. -/
theorem deriv_deriv_heatKernel1 (u z : ℝ) :
    deriv (deriv (heatKernel1 u)) z =
      heatKernel1 u z * (z ^ 2 / (4 * u ^ 2) - 1 / (2 * u)) := by
  rw [deriv_heatKernel1]
  exact (hasDerivAt_deriv_heatKernel1 u z).deriv

/-- **Scaling of the second derivative.** For `u > 0`,
`∂_z² K u z = u^(-3/2) · (∂_z² K 1)(z/√u)`: the case `n = 1`, `j = 2` of
`D^j K_u(z) = u^(-(n+j)/2) (D^j K_1)(z/√u)`. -/
theorem deriv_deriv_heatKernel1_eq_scale {u : ℝ} (hu : 0 < u) (z : ℝ) :
    deriv (deriv (heatKernel1 u)) z =
      u ^ (-(3 : ℝ) / 2) * deriv (deriv (heatKernel1 1)) (z / Real.sqrt u) := by
  have h3 : u ^ (-(3 : ℝ) / 2) = u ^ (-(1 : ℝ) / 2) / u := by
    rw [← Real.rpow_sub_one hu.ne']; norm_num
  rw [deriv_deriv_heatKernel1, deriv_deriv_heatKernel1, heatKernel1_eq_scale hu z, h3, div_pow,
    Real.sq_sqrt hu.le]
  ring

/-- **Zero mean of the first derivative.** For `u > 0` the first derivative
`z ↦ -z/(2u) · K u z` is integrable on `ℝ` (it is a multiple of `z · exp(-z²/(4u))`) and its
integral is `0` (it is odd). -/
theorem integrable_and_integral_deriv_heatKernel1 {u : ℝ} (hu : 0 < u) :
    Integrable (fun z : ℝ => -z / (2 * u) * heatKernel1 u z) ∧
      (∫ z : ℝ, -z / (2 * u) * heatKernel1 u z) = 0 := by
  refine ⟨?_, ?_⟩
  · have hb : 0 < 1 / (4 * u) := by positivity
    refine ((integrable_mul_exp_neg_mul_sq hb).const_mul
      (-(1 / (2 * u)) * (4 * Real.pi * u) ^ (-(1 : ℝ) / 2))).congr
      (Eventually.of_forall fun z => ?_)
    simp only [heatKernel1]
    rw [show -(1 / (4 * u)) * z ^ 2 = -z ^ 2 / (4 * u) by ring]
    ring
  · set f : ℝ → ℝ := fun z => -z / (2 * u) * heatKernel1 u z with hf
    have hodd : ∀ z, f (-z) = -f z := fun z => by
      simp only [hf, heatKernel1_neg]; ring
    have h := integral_neg_eq_self f volume
    simp only [hodd, integral_neg] at h
    linarith

/-- For `u > 0` the second derivative `z ↦ K u z · (z²/(4u²) - 1/(2u))` is integrable on `ℝ`:
it is a combination of `z² exp(-z²/(4u))` and `exp(-z²/(4u))`. -/
theorem integrable_deriv_deriv_heatKernel1 {u : ℝ} (hu : 0 < u) :
    Integrable (fun z : ℝ => heatKernel1 u z * (z ^ 2 / (4 * u ^ 2) - 1 / (2 * u))) := by
  have hb : 0 < 1 / (4 * u) := by positivity
  have h2 : Integrable (fun z : ℝ => z ^ (2 : ℝ) * Real.exp (-(1 / (4 * u)) * z ^ 2)) :=
    integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num)
  have h0 := integrable_exp_neg_mul_sq hb
  refine ((h2.const_mul ((4 * Real.pi * u) ^ (-(1 : ℝ) / 2) / (4 * u ^ 2))).sub
    (h0.const_mul ((4 * Real.pi * u) ^ (-(1 : ℝ) / 2) / (2 * u)))).congr
    (Eventually.of_forall fun z => ?_)
  simp only [Pi.sub_apply, heatKernel1, Real.rpow_two]
  rw [show -(1 / (4 * u)) * z ^ 2 = -z ^ 2 / (4 * u) by ring]
  ring

/-- **Absolute integral of the second derivative.** For `u > 0`,
`∫ |∂_z² K u z| dz = 2 / (√(2πe) · u)`.

Proof: `∂_z² K = (∂_z K)′` with `∂_z K = -z/(2u) · K`. The integrand is even, so the integral is
twice the integral over `(0, ∞)`. With `a = √(2u)`, the second derivative is `≤ 0` on `(0, a]`
and `≥ 0` on `(a, ∞)`; the fundamental theorem of calculus and `∂_z K → 0` at `+∞` give
`-∂_z K(a)` on each piece, so the total is `-4 ∂_z K(a) = 2a/u · K u a`, and
`K u a = (4πu)^(-1/2) e^(-1/2)`. -/
theorem integral_abs_deriv_deriv_heatKernel1 {u : ℝ} (hu : 0 < u) :
    (∫ z : ℝ, |heatKernel1 u z * (z ^ 2 / (4 * u ^ 2) - 1 / (2 * u))|) =
      2 / (Real.sqrt (2 * Real.pi * Real.exp 1) * u) := by
  set f : ℝ → ℝ := fun z => heatKernel1 u z * (z ^ 2 / (4 * u ^ 2) - 1 / (2 * u)) with hf
  set F : ℝ → ℝ := fun z => -z / (2 * u) * heatKernel1 u z with hF
  set a := Real.sqrt (2 * u) with ha
  change (∫ z : ℝ, |f z|) = _
  have hint : Integrable f := integrable_deriv_deriv_heatKernel1 hu
  have hFint : Integrable F := (integrable_and_integral_deriv_heatKernel1 hu).1
  have hder : ∀ x, HasDerivAt F (f x) x := fun x => hasDerivAt_deriv_heatKernel1 u x
  have hlim : Tendsto F atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun x _ => hder x)
      hint.integrableOn hFint.integrableOn
  have ha0 : 0 < a := Real.sqrt_pos.2 (by positivity)
  have ha2 : a ^ 2 = 2 * u := Real.sq_sqrt (by positivity)
  have hfac : ∀ z : ℝ, z ^ 2 / (4 * u ^ 2) - 1 / (2 * u) = (z ^ 2 - a ^ 2) / (4 * u ^ 2) := by
    intro z
    rw [ha2, div_sub_div _ _ (by positivity) (by positivity),
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hneg : ∀ z ∈ Ioc 0 a, |f z| = -f z := by
    intro z hz
    apply abs_of_nonpos
    simp only [hf, hfac]
    apply mul_nonpos_of_nonneg_of_nonpos (heatKernel1_pos hu z).le
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.2 hz.2) (add_pos hz.1 ha0).le]
  have hpos : ∀ z ∈ Ioi a, |f z| = f z := by
    intro z hz
    apply abs_of_nonneg
    simp only [hf, hfac]
    apply mul_nonneg (heatKernel1_pos hu z).le
    apply div_nonneg _ (by positivity)
    nlinarith [mul_pos (sub_pos.2 (mem_Ioi.1 hz)) (add_pos ha0 (ha0.trans (mem_Ioi.1 hz)))]
  have heven : ∀ z : ℝ, |f (|z|)| = |f z| := by
    intro z
    simp only [hf, heatKernel1, sq_abs]
  have h1 : (∫ z : ℝ, |f z|) = 2 * ∫ z in Ioi (0 : ℝ), |f z| := by
    have := integral_comp_abs (f := fun z => |f z|)
    simp only [heven] at this
    exact this
  have hsplit : (∫ z in Ioi (0 : ℝ), |f z|) =
      (∫ z in Ioc 0 a, |f z|) + ∫ z in Ioi a, |f z| := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint.abs.integrableOn hint.abs.integrableOn, Ioc_union_Ioi_eq_Ioi ha0.le]
  have hmid : (∫ z in Ioc 0 a, |f z|) = -F a := by
    rw [setIntegral_congr_fun measurableSet_Ioc hneg, ← intervalIntegral.integral_of_le ha0.le,
      intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)
        hint.intervalIntegrable]
    simp only [hF]
    ring
  have htail : (∫ z in Ioi a, |f z|) = -F a := by
    rw [setIntegral_congr_fun measurableSet_Ioi hpos,
      integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hder x) hint.integrableOn hlim]
    ring
  have hexp : -a ^ 2 / (4 * u) = -(1 / 2) := by
    rw [ha2, div_eq_iff (by positivity)]
    ring
  have hr : (4 * Real.pi * u) ^ (-(1 : ℝ) / 2) = (Real.sqrt (4 * Real.pi * u))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    norm_num
  have he : Real.exp (-(1 / 2)) = (Real.sqrt (Real.exp 1))⁻¹ := by
    rw [Real.exp_neg, ← Real.exp_half]
  have hq : 0 < Real.sqrt (2 * Real.pi * Real.exp 1) := Real.sqrt_pos.2 (by positivity)
  have hs : 0 < Real.sqrt (4 * Real.pi * u) := Real.sqrt_pos.2 (by positivity)
  have hee : 0 < Real.sqrt (Real.exp 1) := Real.sqrt_pos.2 (by positivity)
  have hkey : Real.sqrt (2 * Real.pi * Real.exp 1) * a =
      Real.sqrt (4 * Real.pi * u) * Real.sqrt (Real.exp 1) := by
    rw [ha, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  have ha' : a = Real.sqrt (4 * Real.pi * u) * Real.sqrt (Real.exp 1) /
      Real.sqrt (2 * Real.pi * Real.exp 1) := by
    rw [eq_div_iff hq.ne', mul_comm, hkey]
  rw [h1, hsplit, hmid, htail]
  simp only [hF, heatKernel1]
  rw [hexp, hr, he, ha']
  field_simp
  ring

/-- **Dini test, Hölder moduli.** For `0 < α ≤ 1`, `∫₀¹ (√r)^α / r dr = 2/α`. This is the
spatial term `∫₀¹ ω(√r) dr/r` for `ω(s) = s^α`. With `ν(s) = s^α` as well, `r ≤ √r` on `(0, 1]`
gives `min{ω(√r), ν(r)} = r^α`, so the Dini integral `∫₀¹ min{ω(√r), ν(r)} dr/r` equals `1/α`;
with `ν(s) = s^(α/2)` instead the minimum is `ω(√r)` and the Dini integral is this `2/α`. Either
way it is finite. (Here `(√r)^α` is the real power; the integrand is `r^(α/2 - 1)`.) -/
theorem intervalIntegral_sqrt_rpow_div {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    (∫ r in (0 : ℝ)..1, Real.sqrt r ^ α / r) = 2 / α := by
  have hne : α / 2 - 1 ≠ 0 := (by linarith : α / 2 - 1 < 0).ne
  have heq : EqOn (fun r : ℝ => Real.sqrt r ^ α / r) (fun r => r ^ (α / 2 - 1))
      (uIcc 0 1) := by
    intro r hr
    rw [uIcc_of_le zero_le_one] at hr
    rcases hr.1.eq_or_lt with h0 | hpos
    · subst h0
      simp [Real.zero_rpow hne]
    · change Real.sqrt r ^ α / r = r ^ (α / 2 - 1)
      rw [Real.rpow_sub_one hpos.ne', Real.sqrt_eq_rpow, ← Real.rpow_mul hpos.le]
      congr 2
      ring
  rw [intervalIntegral.integral_congr heq, integral_rpow (Or.inl (by linarith))]
  have h2 : α / 2 - 1 + 1 = α / 2 := by ring
  rw [h2, Real.one_rpow, Real.zero_rpow (by positivity), sub_zero, one_div_div]

/-- **Dini test, a continuous modulus that fails.** The function `r ↦ 1/(r(1 - log r))` is not
integrable on `(0, 1]`. Its antiderivative `-log(1 - log r)` tends to `-∞` as `r → 0⁺`, so
`∫_ε^1 = log(1 - log ε)` is unbounded. For `m(r) = 1/(1 - log r)`, which is continuous with
`m(0⁺) = 0`, this is the integrand of the Dini integral `∫₀¹ m(r) dr/r`. The Lean statement
is the non-integrability; reading it as `I = ∞` for this nonnegative integrand is not proved
here. -/
theorem not_integrableOn_inv_mul_one_sub_log :
    ¬ IntegrableOn (fun r : ℝ => 1 / (r * (1 - Real.log r))) (Ioc 0 1) := by
  intro hint
  set f : ℝ → ℝ := fun r => 1 / (r * (1 - Real.log r)) with hf
  have hfpos : ∀ r ∈ Ioc (0 : ℝ) 1, 0 ≤ f r := by
    intro r hr
    have hl : Real.log r ≤ 0 := Real.log_nonpos hr.1.le hr.2
    have hp : 0 < r * (1 - Real.log r) := mul_pos hr.1 (by linarith)
    exact one_div_nonneg.2 hp.le
  have hftc : ∀ ε, 0 < ε → ε ≤ 1 → (∫ r in ε..1, f r) = Real.log (1 - Real.log ε) := by
    intro ε hε hε1
    have hder : ∀ x ∈ uIcc ε 1,
        HasDerivAt (fun r => -Real.log (1 - Real.log r)) (f x) x := by
      intro x hx
      rw [uIcc_of_le hε1] at hx
      have hx0 : 0 < x := hε.trans_le hx.1
      have hl : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx.2
      have hL : 0 < 1 - Real.log x := by linarith
      have h1 : HasDerivAt (fun r => 1 - Real.log r) (-x⁻¹) x := by
        simpa using (Real.hasDerivAt_log hx0.ne').const_sub 1
      have h2 := (h1.log hL.ne').neg
      convert h2 using 1
      simp only [hf]
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hε1).2
        (hint.mono_set (Ioc_subset_Ioc_left hε.le)))]
    simp
  have hbound : ∀ ε, 0 < ε → ε ≤ 1 →
      Real.log (1 - Real.log ε) ≤ ∫ r in Ioc (0 : ℝ) 1, f r := by
    intro ε hε hε1
    rw [← hftc ε hε hε1, intervalIntegral.integral_of_le hε1]
    exact setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioc hfpos)
      (Ioc_subset_Ioc_left hε.le).eventuallySubset
  obtain ⟨K, hKM, hK⟩ : ∃ K, (∫ r in Ioc (0 : ℝ) 1, f r) < K ∧ 0 < K :=
    ⟨max (∫ r in Ioc (0 : ℝ) 1, f r) 0 + 1, by linarith [le_max_left (∫ r in Ioc (0 : ℝ) 1, f r) 0],
      by linarith [le_max_right (∫ r in Ioc (0 : ℝ) 1, f r) 0]⟩
  have hε1 : Real.exp (1 - Real.exp K) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith [Real.add_one_le_exp K]
  have := hbound _ (Real.exp_pos _) hε1
  rw [Real.log_exp, sub_sub_cancel, Real.log_exp] at this
  linarith

/-- **Concave moduli are subadditive.** If `ω` is concave on `[0, 1]` and `ω 0 ≥ 0`, then
`ω (a + b) ≤ ω a + ω b` for `a, b ≥ 0` with `a + b ≤ 1`. Monotonicity is not needed. (Concavity
gives `ω c ≥ (c/(a+b)) ω(a+b) + (1 - c/(a+b)) ω 0 ≥ (c/(a+b)) ω(a+b)` for `c = a, b`.) -/
theorem add_le_add_of_concaveOn {ω : ℝ → ℝ} (hω : ConcaveOn ℝ (Icc 0 1) ω)
    (hω0 : 0 ≤ ω 0) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    ω (a + b) ≤ ω a + ω b := by
  rcases (add_nonneg ha hb).eq_or_lt with h0 | hs
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0 hb0
    simp only [add_zero]
    linarith
  · have hmem : a + b ∈ Icc (0 : ℝ) 1 := ⟨hs.le, hab⟩
    have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have key : ∀ c : ℝ, 0 ≤ c → c ≤ a + b → c / (a + b) * ω (a + b) ≤ ω c := by
      intro c hc hcs
      have h1 : 0 ≤ c / (a + b) := div_nonneg hc hs.le
      have h2 : 0 ≤ 1 - c / (a + b) := by rw [sub_nonneg, div_le_one hs]; exact hcs
      have := hω.2 hmem h0mem h1 h2 (by ring)
      simp only [smul_eq_mul, mul_zero, add_zero] at this
      rw [div_mul_cancel₀ c hs.ne'] at this
      linarith [mul_nonneg h2 hω0]
    have k1 := key a ha (by linarith)
    have k2 := key b hb (by linarith)
    have hsum : a / (a + b) * ω (a + b) + b / (a + b) * ω (a + b) = ω (a + b) := by
      rw [← add_mul, ← add_div, div_self hs.ne', one_mul]
    linarith

end RicciFlow.Analysis.TwoModuliDini
