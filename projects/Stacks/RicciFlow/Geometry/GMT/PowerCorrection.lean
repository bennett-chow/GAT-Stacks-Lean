/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # A power correction for monotonicity under an `L^p` curvature bound

This file checks the real-variable part of the section "A power correction for `p > m`" of the
DG Stacks page "Monotonicity under integral curvature bounds",
<https://ricciflow.org/threetheorems/geometric-measure-theory/power-error.html>.
The page cites Leon Simon, *Introduction to Geometric Measure Theory*, Chapter 4, §4, for
monotonicity under `L^p` mean curvature bounds; its derivation of the additive correction
through the integral chain rule is the page's own adaptation.

**Setting on the page.** `V` is an `m`-varifold with weight `μ` and first variation
`δV = -H μ` near a closed ball `B_R(x₀)`, and `A(t) = μ(B_t(x₀)) / t^m` is the mass ratio.
If `(∫_{B_R} |H|^p dμ)^{1/p} ≤ K` with `m < p`, then
`A(t)^{1/p} + K/(p - m) · t^{1 - m/p}` is nondecreasing on `(0, R]`.

**What is proved here.**

* `holder_mass`: Hölder's inequality with exponents `p` and `p/(p-1)` gives
  `∫_S |H| dμ ≤ K μ(S)^{1 - 1/p}` ("Where does the exponent come from?").
* `exponent_identity`: substituting `μ(B_t) = t^m A(t)` turns `t^{-m} K μ(B_t)^{1-1/p}` into
  `K t^{-m/p} A(t)^{1-1/p}`, because `-m + m(1 - 1/p) = -m/p`.
* `root_increment`: if `0 ≤ K`, `1 ≤ p`, `w ≥ 0`, `0 ≤ A ≤ F` on `[s, b]` (with `w` and
  `w A^{1-1/p}` integrable), where
  `F(t) = A(b) + K ∫_t^b w(r) A(r)^{1-1/p} dr` and `A(b) > 0`, then
  `A(s)^{1/p} - A(b)^{1/p} ≤ (K/p) ∫_s^b w` ("Take the root of a continuous bound").
* `power_corrected_mono`: the case `w(t) = t^{-m/p}`, where `∫_s^b t^{-m/p} dt = (b^α - s^α)/α`
  with `α = 1 - m/p` and `pα = p - m`; together with the case `A(b) = 0`
  ("Verify the estimate under the integral").
* `weighted_line_ratio` and `weighted_line_curvature`: the arithmetic of the readings for the
  weighted line with density `θ(x) = (1 - a|x|^{3/4})²` ("Derive the readings").

**What is not proved here.**

* The radial error inequality `A(t) ≤ A(b) + K ∫_t^b r^{-m/p} A(r)^{1-1/p} dr`, which the page
  derives from the first variation formula, is a *hypothesis* of `power_corrected_mono`.
  Neither varifolds nor first variation appear in this file.
* The density statement (existence of the limit as `s ↓ 0`, division by `ω_m`, upper
  semicontinuity, the lower bound `Θ ≥ 1` for integral varifolds) is not formalized.
* For the weighted line, the mean curvature `H = (θ'/θ) e_x` is not derived from the first
  variation. Only the arithmetic of the readings is checked: the derivative of
  `v(x) = 1 - a x^{3/4}`, the identity `4 v'(x)² = (9/4) a² x^{-1/2}` (which is `|H|² θ` when
  `θ = v²`), the integral `∫_{-1}^1 (9/4) a² |x|^{-1/2} dx = 9a²`, and the mass ratio
  `A(t) = (1/t) ∫_{-t}^t θ`.

**Method for `root_increment`.** The function `A` may jump, so `A^{1/p}` cannot be
differentiated. The page takes the root of the continuous upper bound `F` instead. We use the
chain rule for an integral with variable lower limit: for `f` integrable on `[s, b]` and
`F(t) = c + ∫_t^b f`, `Φ(F(s)) - Φ(c) = ∫_s^b Φ'(F(t)) f(t) dt`. The private lemma `chain_rule`
repeats the argument of the sibling module `RicciFlow.Geometry.GMT.LowerLimitChainRule` (not yet
on the main branch): `F` is absolutely continuous, `Φ` is Lipschitz on the range of `F`, and the
fundamental theorem of calculus for absolutely continuous functions applies. Here it is used with
`Φ(q) = q^{1/p}` on `[A(b), F(s)]`, where `F ≥ A(b) > 0` keeps `Φ'` continuous.
-/

namespace RicciFlow.Geometry.GMT.PowerCorrection

open MeasureTheory Set

/-- Chain rule for an integral with variable lower limit. For `s ≤ b`, `f` integrable on
`[s, b]` and `F(t) = c + ∫_t^b f`, if `Φ` has a continuous derivative `Φ'` on an interval
`[l, u]` containing `F([s, b])`, then `Φ(F(s)) - Φ(c) = ∫_s^b Φ'(F(t)) f(t) dt`.
This repeats the proof of `LowerLimitChainRule.lower_limit_chain_rule` in the sibling module,
which is not yet on the main branch. -/
private theorem chain_rule {f Φ Φ' : ℝ → ℝ} {c s b l u : ℝ} (hsb : s ≤ b)
    (hf : IntervalIntegrable f volume s b)
    (hΦ : ∀ x ∈ Icc l u, HasDerivAt Φ (Φ' x) x) (hΦ' : ContinuousOn Φ' (Icc l u))
    (hF : ∀ t ∈ Icc s b, c + ∫ r in t..b, f r ∈ Icc l u) :
    Φ (c + ∫ r in s..b, f r) - Φ c = ∫ t in s..b, Φ' (c + ∫ r in t..b, f r) * f t := by
  set F : ℝ → ℝ := fun t ↦ c + ∫ r in t..b, f r with hFdef
  have hFeq : F = fun t ↦ c - ∫ r in b..t, f r := by
    funext t
    simp only [hFdef, intervalIntegral.integral_symm t b, sub_neg_eq_add]
  have hb : b ∈ uIcc s b := right_mem_uIcc
  have hFac : AbsolutelyContinuousOnInterval F s b := by
    rw [hFeq]
    have h1 : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ c) s b :=
      (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
    exact h1.sub (hf.absolutelyContinuousOnInterval_intervalIntegral hb)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦ'
  have hΦlip : LipschitzOnWith C.toNNReal Φ (Icc l u) := by
    refine Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le (convex_Icc l u)
      (fun x hx ↦ (hΦ x hx).hasDerivWithinAt) (fun x hx ↦ ?_)
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
    exact (hC x hx).trans (le_max_left _ _)
  have hmaps : MapsTo F (uIcc s b) (Icc l u) := by
    intro t ht
    rw [uIcc_of_le hsb] at ht
    exact hF t ht
  have hHac : AbsolutelyContinuousOnInterval (Φ ∘ F) s b :=
    hΦlip.comp_absolutelyContinuousOnInterval hmaps hFac
  have hFTC := hHac.integral_deriv_eq_sub
  have hderiv : ∀ᵐ t, t ∈ uIoc s b →
      deriv (Φ ∘ F) t = Φ' (F t) * -f t := by
    filter_upwards [hf.ae_hasDerivAt_integral] with t ht htI
    have htI' : t ∈ uIcc s b := uIoc_subset_uIcc htI
    have hG := ht htI' b hb
    have hFd : HasDerivAt F (-f t) t := by
      rw [hFeq]
      simpa using hG.const_sub c
    have hFt : F t ∈ Icc l u := hmaps htI'
    exact ((hΦ (F t) hFt).comp t hFd).deriv
  rw [intervalIntegral.integral_congr_ae hderiv] at hFTC
  simp only [mul_neg, intervalIntegral.integral_neg, Function.comp_apply] at hFTC
  have hFb : F b = c := by simp [hFdef]
  rw [hFb] at hFTC
  simp only [hFdef] at hFTC ⊢
  linarith

/-- **Root of a continuous bound.** Let `0 ≤ K`, `1 ≤ p`, `s ≤ b`, and let `A, w ≥ 0` on
`[s, b]` with `A(b) > 0`. Suppose `A(t) ≤ F(t)` on `[s, b]`, where
`F(t) = A(b) + K ∫_t^b w(r) A(r)^{1 - 1/p} dr`. Then

  `A(s)^{1/p} - A(b)^{1/p} ≤ (K/p) ∫_s^b w`.

Proof. `F ≥ A(b) > 0` on `[s, b]`, since the integrand is nonnegative (`K, w, A ≥ 0`). The chain
rule with `Φ(q) = q^{1/p}` gives `F(s)^{1/p} - A(b)^{1/p} = (K/p) ∫_s^b w (A/F)^{1-1/p}`, written
as `F^{1/p - 1} A^{1 - 1/p}`. Since `0 ≤ A ≤ F` and `1 - 1/p ≥ 0` (this uses `1 ≤ p`), the factor
is at most `F^{1/p-1} F^{1-1/p} = 1`. Finally `A(s)^{1/p} ≤ F(s)^{1/p}` by the hypothesis at `s`.
The integrability of `w` is used for the right side, that of `w A^{1-1/p}` to define `F`. -/
theorem root_increment {A w : ℝ → ℝ} {K p s b : ℝ} (hK : 0 ≤ K) (hp : 1 ≤ p) (hsb : s ≤ b)
    (hAb : 0 < A b) (hA : ∀ t ∈ Icc s b, 0 ≤ A t) (hw : ∀ t ∈ Icc s b, 0 ≤ w t)
    (hwi : IntervalIntegrable w volume s b)
    (hwAi : IntervalIntegrable (fun t => w t * A t ^ (1 - 1 / p)) volume s b)
    (hle : ∀ t ∈ Icc s b, A t ≤ A b + K * ∫ r in t..b, w r * A r ^ (1 - 1 / p)) :
    A s ^ (1 / p) - A b ^ (1 / p) ≤ K / p * ∫ t in s..b, w t := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 ≤ 1 - 1 / p := by
    rw [sub_nonneg, div_le_one hp0]; exact hp
  set g : ℝ → ℝ := fun t => K * (w t * A t ^ (1 - 1 / p)) with hg
  have hgi : IntervalIntegrable g volume s b := hwAi.const_mul K
  have hg0 : ∀ t ∈ Icc s b, 0 ≤ g t := fun t ht =>
    mul_nonneg hK (mul_nonneg (hw t ht) (Real.rpow_nonneg (hA t ht) _))
  set F : ℝ → ℝ := fun t => A b + ∫ r in t..b, g r with hF
  have hFeq : ∀ t, A b + K * ∫ r in t..b, w r * A r ^ (1 - 1 / p) = F t := by
    intro t
    simp only [hF, hg, intervalIntegral.integral_const_mul]
  have hint : ∀ t ∈ Icc s b, 0 ≤ ∫ r in t..b, g r ∧ ∫ r in t..b, g r ≤ ∫ r in s..b, g r := by
    intro t ht
    constructor
    · exact intervalIntegral.integral_nonneg ht.2 (fun r hr => hg0 r ⟨ht.1.trans hr.1, hr.2⟩)
    · refine intervalIntegral.integral_mono_interval ht.1 ht.2 le_rfl ?_ hgi
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall (fun r hr => hg0 r (Ioc_subset_Icc_self hr))
  have hFmem : ∀ t ∈ Icc s b, F t ∈ Icc (A b) (F s) := fun t ht =>
    ⟨by simp only [hF]; linarith [(hint t ht).1], by simp only [hF]; linarith [(hint t ht).2]⟩
  have hFpos : ∀ t ∈ Icc s b, 0 < F t := fun t ht => hAb.trans_le (hFmem t ht).1
  have hΦ : ∀ x ∈ Icc (A b) (F s),
      HasDerivAt (fun x : ℝ => x ^ (1 / p)) (1 / p * x ^ (1 / p - 1)) x := fun x hx =>
    Real.hasDerivAt_rpow_const (Or.inl (hAb.trans_le hx.1).ne')
  have hΦ'c : ContinuousOn (fun x : ℝ => 1 / p * x ^ (1 / p - 1)) (Icc (A b) (F s)) :=
    continuousOn_const.mul
      (continuousOn_id.rpow_const fun x hx => Or.inl (hAb.trans_le hx.1).ne')
  have hchain := chain_rule hsb hgi hΦ hΦ'c hFmem
  have hKp : 0 ≤ K / p := div_nonneg hK hp0.le
  have hbound : ∫ t in s..b, 1 / p * F t ^ (1 / p - 1) * g t ≤ ∫ t in s..b, K / p * w t := by
    by_cases hI : IntervalIntegrable (fun t => 1 / p * F t ^ (1 / p - 1) * g t) volume s b
    · refine intervalIntegral.integral_mono_on hsb hI (hwi.const_mul _) (fun t ht => ?_)
      have hAF : A t ^ (1 - 1 / p) ≤ F t ^ (1 - 1 / p) :=
        Real.rpow_le_rpow (hA t ht) (hFeq t ▸ hle t ht) hq0
      have hcancel : F t ^ (1 / p - 1) * F t ^ (1 - 1 / p) = 1 := by
        rw [← Real.rpow_add (hFpos t ht), show 1 / p - 1 + (1 - 1 / p) = 0 by ring,
          Real.rpow_zero]
      have hFp : 0 ≤ F t ^ (1 / p - 1) := Real.rpow_nonneg (hFpos t ht).le _
      calc 1 / p * F t ^ (1 / p - 1) * g t
          = K / p * w t * (F t ^ (1 / p - 1) * A t ^ (1 - 1 / p)) := by
            simp only [hg]; ring
        _ ≤ K / p * w t * (F t ^ (1 / p - 1) * F t ^ (1 - 1 / p)) := by
            have := mul_nonneg hKp (hw t ht)
            gcongr
        _ = K / p * w t := by rw [hcancel, mul_one]
    · rw [intervalIntegral.integral_undef hI]
      exact intervalIntegral.integral_nonneg hsb (fun t ht => mul_nonneg hKp (hw t ht))
  have hroot : A s ^ (1 / p) ≤ F s ^ (1 / p) :=
    Real.rpow_le_rpow (hA s ⟨le_rfl, hsb⟩) (hFeq s ▸ hle s ⟨le_rfl, hsb⟩)
      (div_nonneg zero_le_one hp0.le)
  rw [intervalIntegral.integral_const_mul] at hbound
  have : F s ^ (1 / p) - A b ^ (1 / p) = ∫ t in s..b, 1 / p * F t ^ (1 / p - 1) * g t := hchain
  linarith

/-- **A power correction for `p > m`** (real-variable part). Let `0 ≤ K`, `1 ≤ m < p` and
`0 < s < b`. Let `A ≥ 0` on `[s, b]`, with `A(s) = 0` whenever `A(b) = 0`, and assume the radial
error inequality

  `A(t) ≤ A(b) + K ∫_t^b r^{-m/p} A(r)^{1 - 1/p} dr` for `t ∈ [s, b]`.

Then `A(s)^{1/p} + K/(p - m) · s^{1 - m/p} ≤ A(b)^{1/p} + K/(p - m) · b^{1 - m/p}`.

On the page `A(t) = μ(B_t(x₀))/t^m` is the mass ratio of a varifold and the error inequality is
derived from the first variation formula, Hölder's inequality (`holder_mass`) and
`exponent_identity`. Here that inequality is a **hypothesis**; the varifold is not formalized.
The hypothesis `A(b) = 0 → A(s) = 0` holds for the mass ratio since `μ(B_s) ≤ μ(B_b)`.

Proof. If `A(b) = 0` then `A(s) = 0`, and the claim reduces to `s^α ≤ b^α` with
`α = 1 - m/p > 0` (from `m < p`). Otherwise apply `root_increment` with `w(t) = t^{-m/p}`
(`1 ≤ p` follows from `1 ≤ m < p`) and compute `∫_s^b t^{-m/p} dt = (b^α - s^α)/α`;
then `(K/p)/α = K/(p - m)`. -/
theorem power_corrected_mono {A : ℝ → ℝ} {K p m s b : ℝ} (hK : 0 ≤ K) (hm : 1 ≤ m)
    (hmp : m < p) (hs : 0 < s) (hsb : s < b) (hA : ∀ t ∈ Icc s b, 0 ≤ A t)
    (hzero : A b = 0 → A s = 0)
    (hi : IntervalIntegrable (fun t => t ^ (-(m / p)) * A t ^ (1 - 1 / p)) volume s b)
    (hle : ∀ t ∈ Icc s b, A t ≤ A b + K * ∫ r in t..b, r ^ (-(m / p)) * A r ^ (1 - 1 / p)) :
    A s ^ (1 / p) + K / (p - m) * s ^ (1 - m / p) ≤
      A b ^ (1 / p) + K / (p - m) * b ^ (1 - m / p) := by
  have hp0 : 0 < p := by linarith
  have hpm : 0 < p - m := by linarith
  have hα : 0 < 1 - m / p := by
    rw [sub_pos, div_lt_one hp0]; exact hmp
  have hpow : s ^ (1 - m / p) ≤ b ^ (1 - m / p) := Real.rpow_le_rpow hs.le hsb.le hα.le
  rcases (hA b ⟨hsb.le, le_rfl⟩).lt_or_eq with hAb | hAb
  · have hr : -1 < -(m / p) := by
      rw [neg_lt_neg_iff, div_lt_one hp0]; exact hmp
    have hwi : IntervalIntegrable (fun t : ℝ => t ^ (-(m / p))) volume s b :=
      intervalIntegral.intervalIntegrable_rpow' hr
    have hroot := root_increment hK (by linarith) hsb.le hAb hA
      (fun t ht => Real.rpow_nonneg (hs.le.trans ht.1) _) hwi hi hle
    rw [integral_rpow (Or.inl hr), show -(m / p) + 1 = 1 - m / p by ring] at hroot
    have hcoef : K / p * ((b ^ (1 - m / p) - s ^ (1 - m / p)) / (1 - m / p)) =
        K / (p - m) * (b ^ (1 - m / p) - s ^ (1 - m / p)) := by
      field_simp
    rw [hcoef] at hroot
    linarith
  · have hAs := hzero hAb.symm
    rw [hAs, ← hAb, Real.zero_rpow (one_div_ne_zero hp0.ne')]
    have := div_nonneg hK hpm.le
    gcongr

/-- **Hölder's inequality for the mass of `|H|`.** Let `1 < p`, let `S` have finite
`μ`-measure, and let `H` be a.e. strongly measurable on `S` with `|H|^p` integrable on `S`.
If `(∫_S |H|^p dμ)^{1/p} ≤ K`, then

  `∫_S |H| dμ ≤ K μ(S)^{1 - 1/p}`.

This is Hölder's inequality for `|H| · 1` with the conjugate exponents `p` and `p/(p - 1)`;
the factor `(∫_S 1)^{(p-1)/p} = μ(S)^{1 - 1/p}` is finite by `μ(S) ≠ ∞`. On the page `S` is the
ball `B_t(x₀)` and `∫_S |H| dμ` is the total variation `‖δV‖(B_t)` of the first variation. -/
theorem holder_mass {X : Type*} [MeasurableSpace X] (μ : Measure X) (H : X → ℝ) (S : Set X)
    (p K : ℝ) (hp : 1 < p) (hS : μ S ≠ ⊤) (hH : AEStronglyMeasurable H (μ.restrict S))
    (hHp : IntegrableOn (fun x => |H x| ^ p) S μ)
    (hK : (∫ x in S, |H x| ^ p ∂μ) ^ (1 / p) ≤ K) :
    ∫ x in S, |H x| ∂μ ≤ K * μ.real S ^ (1 - 1 / p) := by
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.2 hS
  have hpq := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := by linarith
  have hmemH : MemLp H (ENNReal.ofReal p) (μ.restrict S) := by
    refine (integrable_norm_rpow_iff hH (by simp [hp0]) ENNReal.ofReal_ne_top).1 ?_
    simp only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs]
    exact hHp
  have hone : MemLp (fun _ : X => (1 : ℝ)) (ENNReal.ofReal (Real.conjExponent p))
      (μ.restrict S) := memLp_const 1
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Filter.Eventually.of_forall fun x => norm_nonneg (H x))
    (Filter.Eventually.of_forall fun _ => zero_le_one) hmemH.norm hone
  simp only [mul_one, Real.one_rpow, integral_const, smul_eq_mul, Real.norm_eq_abs,
    measureReal_restrict_apply_univ] at h
  rw [one_div (Real.conjExponent p), ← hpq.one_sub_inv, ← one_div] at h
  refine h.trans ?_
  gcongr

/-- **Where the exponent comes from.** For `t > 0`, `A ≥ 0` and `p > 0`,

  `t^{-m} · K (t^m A)^{1 - 1/p} = K t^{-m/p} A^{1 - 1/p}`.

With `A` the mass ratio, `t^m A = μ(B_t)`, so the right side of `holder_mass` divided by `t^m`
becomes `K t^{-m/p} A(t)^{1-1/p}`. The exponent arithmetic is `-m + m(1 - 1/p) = -m/p`;
`t > 0` and `A ≥ 0` make the real powers multiplicative. -/
theorem exponent_identity (t A m p K : ℝ) (ht : 0 < t) (hA : 0 ≤ A) (hp : 0 < p) :
    t ^ (-m) * (K * (t ^ m * A) ^ (1 - 1 / p)) = K * t ^ (-(m / p)) * A ^ (1 - 1 / p) := by
  rw [Real.mul_rpow (Real.rpow_nonneg ht.le _) hA, ← Real.rpow_mul ht.le]
  have h : t ^ (-m) * t ^ (m * (1 - 1 / p)) = t ^ (-(m / p)) := by
    rw [← Real.rpow_add ht]
    congr 1
    field_simp
    ring
  calc t ^ (-m) * (K * (t ^ (m * (1 - 1 / p)) * A ^ (1 - 1 / p)))
      = K * (t ^ (-m) * t ^ (m * (1 - 1 / p))) * A ^ (1 - 1 / p) := by ring
    _ = K * t ^ (-(m / p)) * A ^ (1 - 1 / p) := by rw [h]

/-- **Integral of an even integrand.** For `t ≥ 0` and `g` integrable on `[0, t]`,
`∫_{-t}^t g(|x|) dx = 2 ∫_0^t g(x) dx`. Used for the weighted line. -/
theorem integral_abs_symm (g : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hg : IntervalIntegrable g volume 0 t) :
    ∫ x in (-t)..t, g |x| = 2 * ∫ x in (0 : ℝ)..t, g x := by
  have heq : EqOn (fun x => g |x|) g (uIcc 0 t) := by
    intro x hx
    rw [uIcc_of_le ht] at hx
    simp [abs_of_nonneg hx.1]
  have h1 : IntervalIntegrable (fun x => g |x|) volume 0 t :=
    (intervalIntegrable_congr (heq.mono uIoc_subset_uIcc)).2 hg
  have h2 : IntervalIntegrable (fun x => g |x|) volume (-t) 0 := by
    have := (IntervalIntegrable.iff_comp_neg (f := fun x => g |x|)).1 h1
    simpa using this.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals h2 h1]
  have h3 : ∫ x in (-t)..0, g |x| = ∫ x in (0 : ℝ)..t, g |x| := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := t) (fun x => g |x|)
    simpa using this.symm
  rw [h3, intervalIntegral.integral_congr heq]
  ring

/-- **Mass ratio of the weighted line.** For the density `θ(x) = (1 - a|x|^{3/4})²`, the
identity `(1/t) ∫_{-t}^t θ = 2 (1 - (8a/7) t^{3/4} + (2a²/5) t^{3/2})` holds for every
`t > 0`. On the page the line is `(-1,1) × {0}`, so for `0 < t ≤ 1` this is the mass ratio
`A(t)` at the origin.

Expanding the square, `θ = 1 - 2a|x|^{3/4} + a²|x|^{3/2}`; the even integral is twice the
integral over `[0, t]`, and `∫_0^t x^r dx = t^{r+1}/(r + 1)` for `r = 3/4, 3/2`. Hence
`A(t) → 2 = ω₁` as `t ↓ 0`, so the density at the origin is one (that limit is not formalized). -/
theorem weighted_line_ratio (a t : ℝ) (ht : 0 < t) :
    (∫ x in (-t)..t, (1 - a * |x| ^ (3 / 4 : ℝ)) ^ 2) / t =
      2 * (1 - 8 * a / 7 * t ^ (3 / 4 : ℝ) + 2 * a ^ 2 / 5 * t ^ (3 / 2 : ℝ)) := by
  have hc : Continuous fun x : ℝ => (1 - a * x ^ (3 / 4 : ℝ)) ^ 2 := by
    have : Continuous fun x : ℝ => x ^ (3 / 4 : ℝ) := Real.continuous_rpow_const (by norm_num)
    fun_prop
  rw [integral_abs_symm (fun x : ℝ => (1 - a * x ^ (3 / 4 : ℝ)) ^ 2) ht.le
    (hc.intervalIntegrable _ _)]
  have hexp : EqOn (fun x : ℝ => (1 - a * x ^ (3 / 4 : ℝ)) ^ 2)
      (fun x => (1 - 2 * a * x ^ (3 / 4 : ℝ)) + a ^ 2 * x ^ (3 / 2 : ℝ)) (uIcc 0 t) := by
    intro x hx
    rw [uIcc_of_le ht.le] at hx
    have hsq : (x ^ (3 / 4 : ℝ)) ^ 2 = x ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.1]
      norm_num
    simp only
    rw [← hsq]
    ring
  have i34 : IntervalIntegrable (fun x : ℝ => x ^ (3 / 4 : ℝ)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow (Or.inl (by norm_num))
  have i32 : IntervalIntegrable (fun x : ℝ => x ^ (3 / 2 : ℝ)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow (Or.inl (by norm_num))
  rw [intervalIntegral.integral_congr hexp, intervalIntegral.integral_add
    (intervalIntegrable_const.sub (i34.const_mul _)) (i32.const_mul _),
    intervalIntegral.integral_sub intervalIntegrable_const (i34.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num)), integral_rpow (Or.inl (by norm_num)),
    intervalIntegral.integral_const, Real.rpow_add_one ht.ne', Real.rpow_add_one ht.ne']
  have h0 : (0 : ℝ) ^ (3 / 4 + 1 : ℝ) = 0 := Real.zero_rpow (by norm_num)
  have h0' : (0 : ℝ) ^ (3 / 2 + 1 : ℝ) = 0 := Real.zero_rpow (by norm_num)
  rw [h0, h0', smul_eq_mul]
  field_simp
  ring

/-- **Curvature reading of the weighted line.** Put `v(x) = 1 - a x^{3/4}` for `x > 0`, so that
`θ = v²` on the right half-line. Then

* `v'(x) = -(3a/4) x^{-1/4}`;
* `4 v'(x)² = (9/4) a² x^{-1/2}`;
* `∫_{-1}^1 (9/4) a² |x|^{-1/2} dx = 9a²`.

On the page, the mean curvature of the weighted line is `H = (θ'/θ) e_x`, so that
`|H|² θ = θ'²/θ = 4 v'²`; then the last integral is `∫ |H|² dμ` over `[-1, 1]` and `K = 3a`
bounds the `L²` norm. That formula for `H` is **not derived here**; only the arithmetic is
checked. The integral uses `2 ∫_0^1 x^{-1/2} dx = 4`. -/
theorem weighted_line_curvature (a : ℝ) :
    (∀ x : ℝ, 0 < x →
      HasDerivAt (fun y : ℝ => 1 - a * y ^ (3 / 4 : ℝ)) (-(3 * a / 4) * x ^ (-(1 / 4) : ℝ)) x ∧
        4 * (-(3 * a / 4) * x ^ (-(1 / 4) : ℝ)) ^ 2 = 9 / 4 * a ^ 2 * x ^ (-(1 / 2) : ℝ)) ∧
      ∫ x in (-1 : ℝ)..1, 9 / 4 * a ^ 2 * |x| ^ (-(1 / 2) : ℝ) = 9 * a ^ 2 := by
  refine ⟨fun x hx => ⟨?_, ?_⟩, ?_⟩
  · have := ((Real.hasDerivAt_rpow_const (p := (3 / 4 : ℝ)) (Or.inl hx.ne')).const_mul a)
      |>.const_sub 1
    convert this using 1
    norm_num
    ring
  · have hsq : (x ^ (-(1 / 4) : ℝ)) ^ 2 = x ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      norm_num
    rw [mul_pow, hsq]
    ring
  · rw [integral_abs_symm (fun x : ℝ => 9 / 4 * a ^ 2 * x ^ (-(1 / 2) : ℝ)) zero_le_one
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _),
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
    have h0 : (0 : ℝ) ^ (-(1 / 2) + 1 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    rw [h0, Real.one_rpow]
    ring

end RicciFlow.Geometry.GMT.PowerCorrection
