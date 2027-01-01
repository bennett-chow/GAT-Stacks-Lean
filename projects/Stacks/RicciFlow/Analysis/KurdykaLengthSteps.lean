/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Elementary steps of the finite-length argument for polynomial descent

Source: *Finite length for polynomial descent*, Geometric Analysis / Harmonic Maps,
`geometric-analysis/harmonic-maps/polynomial.html` (fold-out `#one-variable`, sections
`#theorem`, `#proof` with its figure `#reciprocal`, `#length` and `#critical`). The argument is
Krzysztof Kurdyka's: bound the length of a descending path `b` by integrating the reciprocal of the
smallest gradient norm on each level, along a curve `q(h)` of minimizing points on the
level `H = m + h`.

This file proves the elementary real-variable and inner-product steps of that argument. It does
**not** prove the finite-length theorem itself, the existence of the selection curve `q`, or the
finiteness of the critical values on a sphere (those are not proved here).

* `model_level_point`, `model_integral`: for `H(x) = x⁴` and `h ≥ 0`, the point
  `x = h^{1/4} ≥ 0` satisfies `x⁴ = h` and `4 x³ = 4 h^{3/4}` (this is `H'(x)`); and the interval
  integral `∫₀^δ dh / (4 h^{3/4})` equals `δ^{1/4}` for `δ ≥ 0`, although the integrand is
  unbounded near `0`.
* `one_div_norm_le_of_inner_eq_one`: in `ℝⁿ`, if `⟨g, v⟩ = 1` then `‖g‖ > 0` and
  `1 / ‖g‖ ≤ ‖v‖` (Cauchy–Schwarz). Applied to `g = ∇H(q(h))`, `v = q'(h)` after differentiating
  `H(q(h)) = m + h`.
* `speed_quotient_chain`: the three-line chain of the section "How does that curve control our
  path?", for real numbers.
* `integral_comp_mul_neg_deriv`, `length_le_of_pointwise`: the change of variables `y = h(s)`
  with reversed limits, and the resulting bound `∫_{s₁}^{s₂} L ≤ (C/c) ∫_{h(s₂)}^{h(s₁)} Q`.
* `integral_speed_le_sum_abs`: a `C¹` curve in `ℝⁿ` whose coordinates are each monotone on
  `[a, b]` has `∫_a^b ‖q'‖ ≤ ∑ᵢ |qᵢ(b) − qᵢ(a)|`.
* `inner_eq_zero_of_norm_eq_one`, `inner_ne_one_of_eq_smul`: a curve on the unit sphere has
  `⟨Y, Y'⟩ = 0`, so `⟨∇P(Y), Y'⟩ = 1` is impossible when `∇P(Y) = p h Y`.
-/

namespace RicciFlow.Analysis.KurdykaLengthSteps

open MeasureTheory

/-- The model `H(x) = x⁴` on the level `h ≥ 0`: the point `x = h^{1/4}` (real power) lies on the
level, `x⁴ = h`, and there the derivative `H'(x) = 4 x³` equals `4 h^{3/4}`. The hypothesis
`0 ≤ h` is used to combine the real powers (`Real.rpow_mul`). -/
theorem model_level_point (h : ℝ) (hh : 0 ≤ h) :
    (h ^ (1 / 4 : ℝ)) ^ 4 = h ∧ 4 * (h ^ (1 / 4 : ℝ)) ^ 3 = 4 * h ^ (3 / 4 : ℝ) := by
  constructor
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hh]
    norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hh]
    norm_num

/-- The reciprocal gradient of the model `x⁴` is integrable on levels: for `δ ≥ 0`,
`∫₀^δ dh / (4 h^{3/4}) = δ^{1/4}`. The integrand is unbounded near `h = 0` but is
`(1/4) h^{-3/4}` on `[0, δ]` with exponent `-3/4 > -1`, so it is integrable there (Lean's real
power gives `0 ^ (3/4) = 0` and `1 / 0 = 0`, which changes nothing on the null set `{0}`).
The value `δ^{1/4}` is the point `x ≥ 0` with `x⁴ = δ` (`model_level_point`). -/
theorem model_integral (δ : ℝ) (hδ : 0 ≤ δ) :
    (∫ h in (0 : ℝ)..δ, 1 / (4 * h ^ (3 / 4 : ℝ))) = δ ^ (1 / 4 : ℝ) := by
  have hcongr : Set.EqOn (fun h : ℝ => 1 / (4 * h ^ (3 / 4 : ℝ)))
      (fun h : ℝ => (1 / 4 : ℝ) * h ^ (-(3 / 4) : ℝ)) (Set.uIcc 0 δ) := by
    intro h hh
    rw [Set.uIcc_of_le hδ] at hh
    simp only
    rw [Real.rpow_neg hh.1, one_div, mul_inv, one_div]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num))]
  have e : (-(3 / 4 : ℝ) + 1) = 1 / 4 := by norm_num
  rw [e, Real.zero_rpow (by norm_num)]
  ring

/-- The chain-rule estimate: in `ℝⁿ`, if `⟨g, v⟩ = 1` then `‖g‖ > 0` and `1 / ‖g‖ ≤ ‖v‖`.
Proof: Cauchy–Schwarz gives `1 = ⟨g, v⟩ ≤ ‖g‖ ‖v‖`. On the page, `g = ∇H(q(h))` and
`v = q'(h)`, obtained by differentiating `H(q(h)) = m + h`. -/
theorem one_div_norm_le_of_inner_eq_one {n : ℕ} (g v : EuclideanSpace ℝ (Fin n))
    (hgv : inner ℝ g v = 1) : 0 < ‖g‖ ∧ 1 / ‖g‖ ≤ ‖v‖ := by
  have h1 : (1 : ℝ) ≤ ‖g‖ * ‖v‖ := by
    have := real_inner_le_norm g v
    rwa [hgv] at this
  have hg : 0 < ‖g‖ := by
    rcases (norm_nonneg g).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at h1
      linarith
  refine ⟨hg, ?_⟩
  rw [div_le_iff₀ hg]
  linarith [mul_comm ‖g‖ ‖v‖]

/-- The quotient chain of "How does that curve control our path?", for real numbers. Read
`B = ‖b'(s)‖`, `G = ‖∇H(b(s))‖`, `Hd = h'(s)` (the derivative of the height),
`Gq = ‖∇H(q(h(s)))‖` and `V = ‖q'(h(s))‖`. Hypotheses: the speed bound `B ≤ C G`, the descent
bound `c G² ≤ -Hd`, constants `c > 0` and `C ≥ 0`, the minimizing property `0 < Gq ≤ G`, and the
chain-rule estimate `1 / Gq ≤ V`. Conclusion:
`B / (-Hd) ≤ C / (c G) ≤ C / (c Gq) ≤ (C / c) V`. Here `-Hd ≥ c G² > 0` (from `Gq > 0`) makes the
first division legitimate, and `C ≥ 0` is needed for the first two steps. -/
theorem speed_quotient_chain {B G Gq Hd V C c : ℝ} (hB : B ≤ C * G) (hHd : c * G ^ 2 ≤ -Hd)
    (hc : 0 < c) (hC : 0 ≤ C) (hGq : 0 < Gq) (hGqG : Gq ≤ G) (hV : 1 / Gq ≤ V) :
    B / -Hd ≤ C / (c * G) ∧ C / (c * G) ≤ C / (c * Gq) ∧ C / (c * Gq) ≤ C / c * V := by
  have hG : 0 < G := lt_of_lt_of_le hGq hGqG
  have hcG2 : 0 < c * G ^ 2 := by positivity
  have hpos : 0 < -Hd := lt_of_lt_of_le hcG2 hHd
  refine ⟨?_, ?_, ?_⟩
  · calc B / -Hd ≤ C * G / -Hd := div_le_div_of_nonneg_right hB hpos.le
      _ ≤ C * G / (c * G ^ 2) := div_le_div_of_nonneg_left (by positivity) hcG2 hHd
      _ = C / (c * G) := by
        rw [div_eq_div_iff hcG2.ne' (by positivity)]
        ring
  · exact div_le_div_of_nonneg_left hC (by positivity) (mul_le_mul_of_nonneg_left hGqG hc.le)
  · calc C / (c * Gq) = C / c * (1 / Gq) := by rw [div_mul_div_comm, mul_one]
      _ ≤ C / c * V := mul_le_mul_of_nonneg_left hV (by positivity)

/-- Change of variables `y = h(s)` with reversed limits: if `h` has a derivative `h'` at every
point of `[s₁, s₂]`, `h'` is continuous there and `Q` is continuous on `h([s₁, s₂])`, then
`∫_{s₁}^{s₂} Q(h(s)) (-h'(s)) ds = ∫_{h(s₂)}^{h(s₁)} Q(y) dy`. No sign of `h'` is assumed; when
the height decreases the right side is over an interval in its natural order. -/
theorem integral_comp_mul_neg_deriv {s₁ s₂ : ℝ} {h h' Q : ℝ → ℝ}
    (hderiv : ∀ s ∈ Set.uIcc s₁ s₂, HasDerivAt h (h' s) s)
    (hcont : ContinuousOn h' (Set.uIcc s₁ s₂)) (hQ : ContinuousOn Q (h '' Set.uIcc s₁ s₂)) :
    (∫ s in s₁..s₂, Q (h s) * -h' s) = ∫ y in h s₂..h s₁, Q y := by
  have key := intervalIntegral.integral_comp_mul_deriv' hderiv hcont hQ
  rw [intervalIntegral.integral_symm (h s₁) (h s₂), ← key, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [Function.comp_apply]
  ring

/-- The length bound after the change of variables. Let `s₁ ≤ s₂`, let `h` have a continuous
derivative `h'` on `[s₁, s₂]`, let `Q` be continuous on `h([s₁, s₂])` and let `L` be integrable.
If `L(s) ≤ (C/c) Q(h(s)) (-h'(s))` for all `s ∈ [s₁, s₂]`, then
`∫_{s₁}^{s₂} L ≤ (C/c) ∫_{h(s₂)}^{h(s₁)} Q`. On the page `L = ‖b'‖`, `Q = ‖q'‖`, and the
pointwise bound is `speed_quotient_chain` multiplied by `-h'(s) > 0`. No sign of `C / c` is
needed for this step. -/
theorem length_le_of_pointwise {s₁ s₂ C c : ℝ} {h h' Q L : ℝ → ℝ} (hs : s₁ ≤ s₂)
    (hderiv : ∀ s ∈ Set.uIcc s₁ s₂, HasDerivAt h (h' s) s)
    (hcont : ContinuousOn h' (Set.uIcc s₁ s₂)) (hQ : ContinuousOn Q (h '' Set.uIcc s₁ s₂))
    (hL : IntervalIntegrable L volume s₁ s₂)
    (hpt : ∀ s ∈ Set.Icc s₁ s₂, L s ≤ C / c * Q (h s) * -h' s) :
    (∫ s in s₁..s₂, L s) ≤ C / c * ∫ y in h s₂..h s₁, Q y := by
  have hh : ContinuousOn h (Set.uIcc s₁ s₂) := fun s hs' =>
    (hderiv s hs').continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (fun s => C / c * Q (h s) * -h' s) volume s₁ s₂ :=
    ((continuousOn_const.mul (hQ.comp hh (Set.mapsTo_image h _))).mul
      hcont.neg).intervalIntegrable
  calc (∫ s in s₁..s₂, L s) ≤ ∫ s in s₁..s₂, C / c * Q (h s) * -h' s :=
        intervalIntegral.integral_mono_on hs hL hint hpt
    _ = C / c * ∫ s in s₁..s₂, Q (h s) * -h' s := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1
        ext s
        ring
    _ = C / c * ∫ y in h s₂..h s₁, Q y := by rw [integral_comp_mul_neg_deriv hderiv hcont hQ]

/-- The Euclidean norm is at most the `ℓ¹` norm: `√(∑ᵢ xᵢ²) ≤ ∑ᵢ |xᵢ|`. -/
theorem sqrt_sum_sq_le_sum_abs {n : ℕ} (x : Fin n → ℝ) :
    Real.sqrt (∑ i, x i ^ 2) ≤ ∑ i, |x i| := by
  rw [Real.sqrt_le_left (Finset.sum_nonneg fun i _ => abs_nonneg (x i))]
  calc (∑ i, x i ^ 2) = ∑ i, |x i| ^ 2 := by simp only [sq_abs]
    _ ≤ (∑ i, |x i|) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg (x i)

/-- Every point of `[a, b]` with `a < b` is an accumulation point of `[a, b]`. -/
theorem accPt_Icc {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b) :
    AccPt t (Filter.principal (Set.Icc a b)) := by
  rw [accPt_principal_iff_nhdsWithin]
  rcases ht.2.lt_or_eq with htb | htb
  · exact Filter.NeBot.mono (left_nhdsWithin_Ioo_neBot htb)
      (nhdsWithin_mono _ fun x hx => ⟨⟨ht.1.trans hx.1.le, hx.2.le⟩, ne_of_gt hx.1⟩)
  · rw [htb]
    exact Filter.NeBot.mono (right_nhdsWithin_Ioo_neBot hab)
      (nhdsWithin_mono _ fun x hx => ⟨⟨hx.1.le, hx.2.le⟩, ne_of_lt hx.2⟩)

/-- Length of a curve with monotone coordinates. Let `q : ℝ → ℝⁿ` (written `Fin n → ℝ`) have
derivative `q'` at each point of `[a, b]`, with each coordinate `q' · i` continuous on `[a, b]`
and each coordinate `q · i` monotone or antitone on `[a, b]`. Then
`∫_a^b √(∑ᵢ q'ᵢ(t)²) dt ≤ ∑ᵢ |qᵢ(b) − qᵢ(a)|`. Proof: the Euclidean norm is at most the sum of
the absolute coordinates, and for a monotone (antitone) coordinate the derivative is `≥ 0`
(`≤ 0`) on `[a, b]`, so `∫|q'ᵢ| = |qᵢ(b) − qᵢ(a)|` by the fundamental theorem of calculus. On the
page each summand `|qᵢ(b) − qᵢ(a)|` is at most the diameter of the ball `B`, so the sum is
bounded independently of the compact subinterval `[a, b]` (not proved here). The sum itself can
exceed the diameter: `q(t) = (3t/5, −4t/5)` on `[−1, 1]` stays in the closed unit ball, yet the
sum is `14/5 > 2`. By Cauchy–Schwarz the sum is at most `√n ‖q(b) − q(a)‖ ≤ √n diam B`. -/
theorem integral_speed_le_sum_abs {n : ℕ} {a b : ℝ} {q q' : ℝ → Fin n → ℝ} (hab : a ≤ b)
    (hderiv : ∀ (i : Fin n), ∀ t ∈ Set.Icc a b, HasDerivAt (fun t => q t i) (q' t i) t)
    (hcont : ∀ (i : Fin n), ContinuousOn (fun t => q' t i) (Set.Icc a b))
    (hmono : ∀ (i : Fin n), MonotoneOn (fun t => q t i) (Set.Icc a b) ∨
      AntitoneOn (fun t => q t i) (Set.Icc a b)) :
    (∫ t in a..b, Real.sqrt (∑ i, q' t i ^ 2)) ≤ ∑ i, |q b i - q a i| := by
  rcases hab.lt_or_eq with hab' | rfl
  swap
  · simp
  have hU : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hint : ∀ i, IntervalIntegrable (fun t => q' t i) volume a b := fun i =>
    ContinuousOn.intervalIntegrable_of_Icc hab (hcont i)
  have hftc : ∀ i, (∫ t in a..b, q' t i) = q b i - q a i := fun i =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hderiv i t (by rwa [hU] at ht)) (hint i)
  have habs : ∀ i, (∫ t in a..b, |q' t i|) = |q b i - q a i| := by
    intro i
    rw [← hftc i]
    rcases hmono i with hm | hm
    · have hpos : ∀ t ∈ Set.Icc a b, 0 ≤ q' t i := fun t ht =>
        (hderiv i t ht).hasDerivWithinAt.nonneg_of_monotoneOn (accPt_Icc hab' ht) hm
      rw [intervalIntegral.integral_congr (g := fun t => q' t i)
          (fun t ht => abs_of_nonneg (hpos t (by rwa [hU] at ht))),
        abs_of_nonneg (intervalIntegral.integral_nonneg hab hpos)]
    · have hneg : ∀ t ∈ Set.Icc a b, q' t i ≤ 0 := fun t ht =>
        (hderiv i t ht).hasDerivWithinAt.nonpos_of_antitoneOn (accPt_Icc hab' ht) hm
      have hle : (∫ t in a..b, q' t i) ≤ 0 := by
        have := intervalIntegral.integral_nonneg (μ := volume) (f := fun t => -q' t i) hab
          (fun t ht => neg_nonneg.mpr (hneg t ht))
        rwa [intervalIntegral.integral_neg, neg_nonneg] at this
      rw [intervalIntegral.integral_congr (g := fun t => -q' t i)
          (fun t ht => abs_of_nonpos (hneg t (by rwa [hU] at ht))),
        intervalIntegral.integral_neg, abs_of_nonpos hle]
  have int1 : IntervalIntegrable (fun t => Real.sqrt (∑ i, q' t i ^ 2)) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      ((continuousOn_finsetSum _ fun i _ => (hcont i).pow 2).sqrt)
  have int2 : IntervalIntegrable (fun t => ∑ i, |q' t i|) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (continuousOn_finsetSum _ fun i _ => (hcont i).abs)
  calc (∫ t in a..b, Real.sqrt (∑ i, q' t i ^ 2)) ≤ ∫ t in a..b, ∑ i, |q' t i| :=
        intervalIntegral.integral_mono_on hab int1 int2 fun t _ =>
          sqrt_sum_sq_le_sum_abs (fun i => q' t i)
    _ = ∑ i, ∫ t in a..b, |q' t i| :=
        intervalIntegral.integral_finsetSum fun i _ => (hint i).abs
    _ = ∑ i, |q b i - q a i| := Finset.sum_congr rfl fun i _ => habs i

/-- A differentiable curve on the unit sphere is orthogonal to its velocity: if `Y : ℝ → ℝⁿ`
has derivative `Y'` at `t ∈ (a, b)` and `‖Y s‖ = 1` for all `s ∈ (a, b)`, then
`⟨Y(t), Y'⟩ = 0`. Proof: `s ↦ ⟨Y s, Y s⟩` is constant `1` near `t`, so its derivative
`2 ⟨Y(t), Y'⟩` vanishes. -/
theorem inner_eq_zero_of_norm_eq_one {n : ℕ} {Y : ℝ → EuclideanSpace ℝ (Fin n)}
    {Y' : EuclideanSpace ℝ (Fin n)} {a b t : ℝ} (hY : HasDerivAt Y Y' t)
    (ht : t ∈ Set.Ioo a b) (hnorm : ∀ s ∈ Set.Ioo a b, ‖Y s‖ = 1) : inner ℝ (Y t) Y' = 0 := by
  have hd := HasDerivAt.inner ℝ hY hY
  have heq : (fun s => inner ℝ (Y s) (Y s)) =ᶠ[nhds t] fun _ => (1 : ℝ) :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs => by
      simp [hnorm s hs]
  have h0 : HasDerivAt (fun s => inner ℝ (Y s) (Y s)) 0 t :=
    (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq heq
  have := hd.unique h0
  rw [real_inner_comm (Y t) Y'] at this
  linarith

/-- No interval of critical values on the sphere. If `Y : ℝ → ℝⁿ` has derivative `Y'` at
`t ∈ (a, b)`, stays on the unit sphere on `(a, b)`, and the gradient `G = ∇P(Y(t))` satisfies
the critical-point equation `G = (p h) Y(t)`, then `⟨G, Y'⟩ ≠ 1`: indeed
`⟨G, Y'⟩ = p h ⟨Y(t), Y'⟩ = 0`. On the page `⟨∇P(Y), Y'⟩ = 1` comes from differentiating
`P(Y(h)) = h` (not proved here), so this contradiction rules out an interval of critical
values. -/
theorem inner_ne_one_of_eq_smul {n : ℕ} {Y : ℝ → EuclideanSpace ℝ (Fin n)}
    {Y' G : EuclideanSpace ℝ (Fin n)} {a b t p h : ℝ} (hY : HasDerivAt Y Y' t)
    (ht : t ∈ Set.Ioo a b) (hnorm : ∀ s ∈ Set.Ioo a b, ‖Y s‖ = 1)
    (hG : G = (p * h) • Y t) : inner ℝ G Y' ≠ 1 := by
  intro h1
  rw [hG, real_inner_smul_left, inner_eq_zero_of_norm_eq_one hY ht hnorm, mul_zero] at h1
  exact zero_ne_one h1

end RicciFlow.Analysis.KurdykaLengthSteps
