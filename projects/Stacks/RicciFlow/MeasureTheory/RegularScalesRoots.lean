/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Scalar steps behind mass bounds at every small scale

Source: Geometric Measure Theory, Chapter 12, §2, "Mass bounds at every small scale"
(`geometric-measure-theory/regular-scales.html`).

Under Allard's hypotheses, let `V` be an integral `m`-varifold of weight `μ` in the unit ball of
`ℝⁿ`, with generalized mean curvature `H ∈ Lᵖ(μ)` and `m < p < ∞`. Write `ωₘ` for the volume of
the unit `m`-ball and `α = 1 - m / p`. For an open ball `B_r(x)` in the unit ball the page uses

* the mass ratio `A(x, r) = μ(B_r(x)) / (ωₘ rᵐ)`, and
* the scaled curvature norm `h(x, r) = r ^ α * ‖H‖_{Lᵖ(μ; B_r(x))}`.

This file proves the real-number steps of the page. The varifold objects themselves do not appear:
each statement takes the relevant masses, norms and ratios as real numbers, with the inequalities
that the geometry supplies as hypotheses.

* `inclusion_ratio_le` (#move): moving the center by `s` and shrinking the radius to `1 - s`
  multiplies the upper bound for the mass ratio by at most `(1 - s) ^ (-m)`.
* `scaled_norm_le_ratio_rpow_mul` and `scaled_norm_mono` (#scale, #scaling): if the unscaled norm
  on `B_s(x)` is at most that on `B_r(x)`, then `h(x, s) ≤ (s / r) ^ α * h(x, r)`; and for
  `α ≥ 0` also `h(x, s) ≤ h(x, r)`.
* `rpow_scaling_root` (#scaling): the `p`-th root of `r ^ (p - m) * X` is `r ^ (1 - m / p)` times
  the `p`-th root of `X`; this is where the exponent `α` comes from.
* `delta0_pos`, `half_le_and_le_three_halves`, `exists_shift_lt` and `mass_ratio_bounds`
  (#uniform, #proof): the choice
  `δ₀ = min ((1 - 2 ^ (-1/p)) / c) ((d - b) / (b + c))` with `d = (3/2) ^ (1/p)`
  turns the two root estimates `1 ≤ A(x,s)^(1/p) + c h(x,s)` and
  `A(x,s)^(1/p) ≤ A(x,r)^(1/p) + c h(x,r)` into `1/2 ≤ A(x,s) ≤ 3/2`.
* `integral_norm_le_mass_rpow_mul` (#support): Hölder's inequality with the constant function `1`
  gives `∫ |H| dμ ≤ M ^ (1 - 1/p) ‖H‖_p` when the total mass is at most `M`. On the page the
  left side is the total variation `‖δV‖(B₁)`; that identification is not proved here.

The root estimates themselves (from Allard's monotonicity inequality) are hypotheses of
`mass_ratio_bounds`; they are not proved here.
-/

namespace RicciFlow.MeasureTheory.RegularScalesRoots

/-- **Inclusion factor** (#move). Let `ω > 0` be the volume of the unit `m`-disk, `μ₀` the mass
of the unit ball and `μ₁` the mass of the ball of radius `1 - s` about a center moved by `s`, so
that `μ₁ ≤ μ₀` by inclusion. Then the mass ratio `μ₁ / (ω (1 - s)ᵐ)` of the smaller ball is at
most the ratio `μ₀ / ω` of the unit ball times `(1 - s) ^ (-m)`. Only `s < 1` is used, to make
`(1 - s)ᵐ` positive. -/
theorem inclusion_ratio_le {m : ℕ} {s ω μ₀ μ₁ : ℝ} (hs : s < 1) (hω : 0 < ω) (h : μ₁ ≤ μ₀) :
    μ₁ / (ω * (1 - s) ^ m) ≤ μ₀ / ω * ((1 - s) ^ m)⁻¹ := by
  have ht : 0 < (1 - s) ^ m := pow_pos (by linarith) m
  rw [← div_div, div_eq_mul_inv (μ₁ / ω)]
  exact mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hω).mpr h)
    (inv_nonneg.mpr ht.le)

/-- **Decay of the scaled curvature norm** (#scale, #scaling). Write `Ks` and `Kr` for the
unscaled norms `‖H‖_{Lᵖ(μ; B_s(x))}` and `‖H‖_{Lᵖ(μ; B_r(x))}`, so `h(x, s) = s ^ α * Ks` and
`h(x, r) = r ^ α * Kr`. If `Ks ≤ Kr` (which holds for `s ≤ r` because `B_s(x) ⊆ B_r(x)`), then
`h(x, s) ≤ (s / r) ^ α * h(x, r)`. The proof is `s ^ α = (s / r) ^ α * r ^ α`, which uses
`0 ≤ s` and `0 < r`; no sign of `α` is needed. -/
theorem scaled_norm_le_ratio_rpow_mul {α s r Ks Kr : ℝ} (hs : 0 ≤ s) (hr : 0 < r)
    (h : Ks ≤ Kr) : s ^ α * Ks ≤ (s / r) ^ α * (r ^ α * Kr) := by
  rw [← mul_assoc, ← Real.mul_rpow (div_nonneg hs hr.le) hr.le, div_mul_cancel₀ s hr.ne']
  exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hs α)

/-- **Monotonicity of the scaled curvature norm** (#proof). With `Ks ≤ Kr` as in
`scaled_norm_le_ratio_rpow_mul`, `0 ≤ Kr`, `0 ≤ s ≤ r` and `α ≥ 0` (on the page `α = 1 - m/p > 0`
because `p > m`), the scaled norms satisfy `h(x, s) = s ^ α * Ks ≤ r ^ α * Kr = h(x, r)`. -/
theorem scaled_norm_mono {α s r Ks Kr : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s) (hsr : s ≤ r)
    (hKr : 0 ≤ Kr) (h : Ks ≤ Kr) : s ^ α * Ks ≤ r ^ α * Kr :=
  calc s ^ α * Ks ≤ s ^ α * Kr := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hs α)
    _ ≤ r ^ α * Kr := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs hsr hα) hKr

/-- **The exponent `α = 1 - m / p`** (#scaling). After magnification by `1 / r`, the `p`-th power
of the curvature norm is `r ^ (p - m) * X` with `X = ∫_{B_r(x)} |H| ^ p dμ`. Its `p`-th root is
`r ^ (1 - m / p) * X ^ (1 / p)`. Uses `0 ≤ r`, `0 ≤ X` (to split the root of a product) and
`p > 0` (so that `(p - m) / p = 1 - m / p`). -/
theorem rpow_scaling_root {r p m X : ℝ} (hr : 0 ≤ r) (hp : 0 < p) (hX : 0 ≤ X) :
    (r ^ (p - m) * X) ^ (1 / p) = r ^ (1 - m / p) * X ^ (1 / p) := by
  have hp0 : p ≠ 0 := hp.ne'
  rw [Real.mul_rpow (Real.rpow_nonneg hr _) hX, ← Real.rpow_mul hr,
    show (p - m) * (1 / p) = 1 - m / p by field_simp]

/-- **Positivity of `δ₀`** (#proof). With `d = (3/2) ^ (1/p)`, the threshold
`δ₀ = min ((1 - 2 ^ (-1/p)) / c) ((d - b) / (b + c))` is positive when `p > 0`, `c > 0`,
`0 ≤ b` and `b < d`. The first entry is positive because `2 ^ (-1/p) < 1`; the second because
`b < d`. Without `b < d` the second entry is not positive and no `δ₀ > 0` is produced. -/
theorem delta0_pos {p c b : ℝ} (hp : 0 < p) (hc : 0 < c) (hb : 0 ≤ b)
    (hbd : b < (3 / 2 : ℝ) ^ (1 / p)) :
    0 < min ((1 - (2 : ℝ) ^ (-1 / p)) / c) (((3 / 2 : ℝ) ^ (1 / p) - b) / (b + c)) := by
  have h2 : (2 : ℝ) ^ (-1 / p) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (div_neg_of_neg_of_pos (by norm_num) hp)
  exact lt_min (div_pos (by linarith) hc) (div_pos (by linarith) (by linarith))

/-- **From the root estimates to `1/2 ≤ A ≤ 3/2`** (#uniform, #proof). Let `p ≥ 1`, `c > 0`,
`b ≥ 0` and `0 ≤ δ ≤ δ₀`, where `δ₀ = min ((1 - 2 ^ (-1/p)) / c) ((d - b) / (b + c))` and
`d = (3/2) ^ (1/p)`. If a mass ratio `A ≥ 0` satisfies
`1 - c δ ≤ A ^ (1/p) ≤ (1 + δ) ^ (1/p) * b + c δ`, then `1/2 ≤ A ≤ 3/2`.

Lower bound: `δ ≤ (1 - 2 ^ (-1/p)) / c` gives `A ^ (1/p) ≥ 2 ^ (-1/p)`; raise to the power `p`.
Upper bound: `p ≥ 1` and `δ ≥ 0` give `(1 + δ) ^ (1/p) ≤ 1 + δ`, so
`A ^ (1/p) ≤ b + (b + c) δ ≤ d` by `δ ≤ (d - b) / (b + c)`; raise to the power `p`. -/
theorem half_le_and_le_three_halves {p c b δ A : ℝ} (hp : 1 ≤ p) (hc : 0 < c) (hb : 0 ≤ b)
    (hδ : 0 ≤ δ)
    (hδ₀ : δ ≤ min ((1 - (2 : ℝ) ^ (-1 / p)) / c) (((3 / 2 : ℝ) ^ (1 / p) - b) / (b + c)))
    (hA : 0 ≤ A) (hlow : 1 - c * δ ≤ A ^ (1 / p))
    (hup : A ^ (1 / p) ≤ (1 + δ) ^ (1 / p) * b + c * δ) :
    1 / 2 ≤ A ∧ A ≤ 3 / 2 := by
  have hp0 : 0 < p := by linarith
  have hpne : p ≠ 0 := hp0.ne'
  have hq : 0 < 1 / p := by positivity
  have hδ1 : δ * c ≤ 1 - (2 : ℝ) ^ (-1 / p) := (le_div_iff₀ hc).mp (hδ₀.trans (min_le_left _ _))
  have hδ2 : δ * (b + c) ≤ (3 / 2 : ℝ) ^ (1 / p) - b :=
    (le_div_iff₀ (by linarith)).mp (hδ₀.trans (min_le_right _ _))
  constructor
  · have key : (2 : ℝ) ^ (-1 / p) ≤ A ^ (1 / p) := by linarith
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) key hp0.le
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul hA,
      show -1 / p * p = -1 by field_simp, show 1 / p * p = 1 by field_simp, Real.rpow_one,
      Real.rpow_neg_one] at h
    linarith
  · have hle : (1 + δ) ^ (1 / p) ≤ 1 + δ :=
      Real.rpow_le_self_of_one_le (by linarith) ((div_le_one hp0).mpr hp)
    have hmul : (1 + δ) ^ (1 / p) * b ≤ (1 + δ) * b := mul_le_mul_of_nonneg_right hle hb
    have hu : A ^ (1 / p) ≤ (3 / 2 : ℝ) ^ (1 / p) := by linarith
    exact (Real.rpow_le_rpow_iff hA (by norm_num) hq).mp hu

/-- **A small shift exists** (#proof). For every real `m` and every `p > 0` there is
`a ∈ (0, 1/8)` with `b = (1 - 2a) ^ (-m/p) < d = (3/2) ^ (1/p)`. Reason: `a ↦ (1 - 2a) ^ (-m/p)`
is continuous at `0` with value `1`, and `1 < (3/2) ^ (1/p)` because `p > 0`. -/
theorem exists_shift_lt (m : ℝ) {p : ℝ} (hp : 0 < p) :
    ∃ a ∈ Set.Ioo (0 : ℝ) (1 / 8), (1 - 2 * a) ^ (-m / p) < (3 / 2 : ℝ) ^ (1 / p) := by
  have hd : 1 < (3 / 2 : ℝ) ^ (1 / p) := Real.one_lt_rpow (by norm_num) (by positivity)
  have hcont : ContinuousAt (fun a : ℝ => (1 - 2 * a) ^ (-m / p)) 0 :=
    ContinuousAt.rpow_const (by fun_prop) (Or.inl (by norm_num))
  have hev : ∀ᶠ a in nhds (0 : ℝ), (1 - 2 * a) ^ (-m / p) < (3 / 2 : ℝ) ^ (1 / p) :=
    hcont.eventually_lt continuousAt_const (by simpa using hd)
  have hI : ∀ᶠ a in nhdsWithin (0 : ℝ) (Set.Ioi 0), a ∈ Set.Ioo (0 : ℝ) (1 / 8) :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨a, haI, hlt⟩ := (hI.and (hev.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨a, haI, hlt⟩

/-- **Ball estimates near the center** (#uniform, #proof), scalar form. Fix `p ≥ 1`, `c > 0`,
`2a < 1` and `0 ≤ δ ≤ δ₀` with `b = (1 - 2a) ^ (-m/p)`, `d = (3/2) ^ (1/p)` and
`δ₀ = min ((1 - 2 ^ (-1/p)) / c) ((d - b) / (b + c))`. Let `As = A(x, s) ≥ 0`, `Ar = A(x, r) ≥ 0`
for the outer radius `r = 1 - 2a`, and `hs = h(x, s)`, `hr = h(x, r)`. Assume

* the two root estimates `1 ≤ As ^ (1/p) + c hs` and `As ^ (1/p) ≤ Ar ^ (1/p) + c hr`
  (on the page they come from Allard's monotonicity inequality; not proved here);
* the mass bound `Ar ≤ (1 + δ) (1 - 2a) ^ (-m)` (from `μ(B₁) ≤ (1 + δ) ωₘ` by inclusion);
* the curvature bounds `hs ≤ δ` and `hr ≤ δ`.

Then `1/2 ≤ As ≤ 3/2`. The mass bound gives `Ar ^ (1/p) ≤ (1 + δ) ^ (1/p) b`, and
`half_le_and_le_three_halves` finishes. -/
theorem mass_ratio_bounds {m p c a δ As Ar hs hr : ℝ} (hp : 1 ≤ p) (hc : 0 < c)
    (ha : 2 * a < 1) (hδ : 0 ≤ δ)
    (hδ₀ : δ ≤ min ((1 - (2 : ℝ) ^ (-1 / p)) / c)
      (((3 / 2 : ℝ) ^ (1 / p) - (1 - 2 * a) ^ (-m / p)) / ((1 - 2 * a) ^ (-m / p) + c)))
    (hAs : 0 ≤ As) (hAr : 0 ≤ Ar) (hlow : 1 ≤ As ^ (1 / p) + c * hs)
    (hup : As ^ (1 / p) ≤ Ar ^ (1 / p) + c * hr) (hmass : Ar ≤ (1 + δ) * (1 - 2 * a) ^ (-m))
    (hhs : hs ≤ δ) (hhr : hr ≤ δ) :
    1 / 2 ≤ As ∧ As ≤ 3 / 2 := by
  have h12 : 0 ≤ 1 - 2 * a := by linarith
  have hp0 : 0 < p := by linarith
  have hb : 0 ≤ (1 - 2 * a) ^ (-m / p) := Real.rpow_nonneg h12 _
  have hArp : Ar ^ (1 / p) ≤ (1 + δ) ^ (1 / p) * (1 - 2 * a) ^ (-m / p) := by
    calc Ar ^ (1 / p) ≤ ((1 + δ) * (1 - 2 * a) ^ (-m)) ^ (1 / p) :=
          Real.rpow_le_rpow hAr hmass (by positivity)
      _ = (1 + δ) ^ (1 / p) * (1 - 2 * a) ^ (-m / p) := by
          rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg h12 _), ← Real.rpow_mul h12,
            show -m * (1 / p) = -m / p by ring]
  refine half_le_and_le_three_halves hp hc hb hδ hδ₀ hAs ?_ ?_
  · linarith [mul_le_mul_of_nonneg_left hhs hc.le]
  · linarith [mul_le_mul_of_nonneg_left hhr hc.le]

/-- **Hölder with the constant function** (#support). Let `μ` be a measure of total mass at most
`M` (with `M ≥ 0`), `p > 1`, and `H ∈ Lᵖ(μ)` with values in a normed group. Then
`∫ |H| dμ ≤ M ^ (1 - 1/p) * (∫ |H| ^ p dμ) ^ (1/p)`. This is Hölder's inequality for `|H|` and
`1` with conjugate exponents `p` and `q = p / (p - 1)`, where `1/q = 1 - 1/p` and
`(∫ 1 dμ) ^ (1/q) ≤ M ^ (1/q)`. The finiteness of `μ` follows from the mass bound. -/
theorem integral_norm_le_mass_rpow_mul {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : MeasureTheory.Measure X) {M p : ℝ} (H : X → E) (hM0 : 0 ≤ M)
    (hM : μ Set.univ ≤ ENNReal.ofReal M) (hp : 1 < p)
    (hH : MeasureTheory.MemLp H (ENNReal.ofReal p) μ) :
    (∫ x, ‖H x‖ ∂μ) ≤ M ^ (1 - 1 / p) * (∫ x, ‖H x‖ ^ p ∂μ) ^ (1 / p) := by
  have hfin : MeasureTheory.IsFiniteMeasure μ := ⟨hM.trans_lt ENNReal.ofReal_lt_top⟩
  have hpq := Real.HolderConjugate.conjExponent hp
  have hq1 : 1 / p.conjExponent = 1 - 1 / p := by
    rw [one_div, one_div, hpq.one_sub_inv]
  have h := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (f := fun x => ‖H x‖) (g := fun _ => (1 : ℝ))
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.Eventually.of_forall fun _ => zero_le_one) hH.norm (MeasureTheory.memLp_const 1)
  simp only [mul_one, Real.one_rpow, MeasureTheory.integral_const, smul_eq_mul] at h
  have hreal : μ.real Set.univ ≤ M := ENNReal.toReal_le_of_le_ofReal hM0 hM
  have hI : 0 ≤ (∫ x, ‖H x‖ ^ p ∂μ) :=
    MeasureTheory.integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  calc (∫ x, ‖H x‖ ∂μ)
      ≤ (∫ x, ‖H x‖ ^ p ∂μ) ^ (1 / p) * μ.real Set.univ ^ (1 / p.conjExponent) := h
    _ ≤ (∫ x, ‖H x‖ ^ p ∂μ) ^ (1 / p) * M ^ (1 / p.conjExponent) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow MeasureTheory.measureReal_nonneg hreal
            (by rw [hq1, sub_nonneg]; exact (div_le_one (by linarith)).mpr hp.le))
          (Real.rpow_nonneg hI _)
    _ = M ^ (1 - 1 / p) * (∫ x, ‖H x‖ ^ p ∂μ) ^ (1 / p) := by rw [hq1, mul_comm]

end RicciFlow.MeasureTheory.RegularScalesRoots
