/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Scalar steps behind the two turns of the Bryant halving time

Source: *Why the Bryant halving time has exactly two turns*,
`two-conjectures/bryant-halving-critical-points.html` (sections `#derivative`, `#tip`,
`#end`, `#end-constants`, `#profile-bounds`).

Conventions. On the three-dimensional Bryant soliton the coordinate is the squared radius
`y = a²`, and `D = y d/dy`. The profile is `w(y) = (da/dρ)²`, with
`S = √(w (y + 2 + 2w))`, `Dw = 1 + w − S`, `B = S − 2w = yλ > 0` and
`A = 2S − 3w − 1 = yR/2`. A sphere of squared radius `Y` halves its radius at squared
radius `Y/4`; its curvature-scaled halving time is `H = A J`, where
`J(Y) = (1/Y) ∫_{Y/4}^{Y} dy / B(y)`. On the end we write `t = 1/Y`.

This file proves the following scalar statements. The Bryant profile itself, its existence,
the comparison argument that turns the residual signs into profile bounds, and the
finite-interval certificate are not proved here.

* Endpoint derivative (`hasDerivAt_quarterIntegral` and the two corollaries). For `B`
  continuous and nonvanishing on `(0, ∞)` and `Y > 0`,
  `I(Y) = ∫_{Y/4}^{Y} dy/B(y)` has derivative `E(Y) = 1/B(Y) − 1/(4 B(Y/4))`, so
  `Y J′(Y) = E(Y) − J(Y)`, and `H = A J` satisfies `Y H′ = (Y A′) J + A (E − J)`.
* Change of variables: `(1/Y) ∫_{Y/4}^{Y} dy/B(y) = ∫_{1/4}^{1} dz/B(Yz)`.
* End constants. If `1 − 6t²/z² ≤ F(z) ≤ 1` on `[1/4, 1]` and `F` is interval integrable,
  then `∫_{1/4}^1 F ≥ 3/4 − 18t²`, `F(1) − F(1/4)/4 ≤ 3/4 + 24t²`, and their difference is
  at most `42t²`. `end_constants` applies this to `F(z) = 1/B(Yz)` when
  `1 < B(y) < 1 + 6/y²` on `[Y/4, Y]`.
* Curvature factor. The algebraic identity `DA = 2 DS − 3 Dw = w + B − 1 − B(B − 1)/w`
  (assuming `w ≠ 0` and `S ≠ 0`), and the bound `DA < −(3/5) t A` when `0 < t ≤ 1/96`,
  `0 < w < 41t/40` and `1 + 9t²/5 < B < 1 + 6t²`.
* Sign on the end: `(DA) J + A (DJ) < 0` under the three end inequalities.
* Tip and end residuals of the trial functions: the exact identity for the tip quadratics
  `1 − y/6 + k y²`, the signs at `k = 0.011` and `k = 0.01112` for `0 < y ≤ 1/4`, and the
  signs for the end polynomials `L`, `L + 264 t⁴` and `t + 2t² − 25t³ + 1104t⁴`.
-/

namespace RicciFlow.Geometry.Metric.RicciSoliton.BryantHalvingTwoTurns

open Filter Topology

/-- The squared profile residual `w (y + 2 + 2w) − (1 + w − Dw)²` of a trial value `w` with
`D`-derivative `Dw = y dw/dy` at the squared radius `y`. Along the Bryant profile it vanishes,
since `S² = w (y + 2 + 2w)` and `S = 1 + w − Dw` (the profile equation;
not proved here). For a trial function its sign is the sign of
`S² − (1 + w − Dw)²`, where `S = √(w (y + 2 + 2w))` is computed from the trial value. -/
def profileResidual (y w Dw : ℝ) : ℝ := w * (y + 2 + 2 * w) - (1 + w - Dw) ^ 2

/-- **Endpoint derivative of the halving integral.** Let `B` be continuous on `(0, ∞)` with
`B y ≠ 0` there, and let `Y > 0`. Then `I(Y) = ∫_{Y/4}^{Y} dy / B(y)` has derivative
`1/B(Y) − (1/4)(1/B(Y/4))` at `Y`: the upper endpoint moves at speed one and the lower
endpoint at speed one quarter. Continuity and the nonvanishing of `B` make `1/B` continuous
near `Y` and `Y/4`, which is what the fundamental theorem of calculus uses. -/
theorem hasDerivAt_quarterIntegral {B : ℝ → ℝ} (hB : ContinuousOn B (Set.Ioi 0))
    (hB0 : ∀ y, 0 < y → B y ≠ 0) {Y : ℝ} (hY : 0 < Y) :
    HasDerivAt (fun Y => ∫ y in Y / 4..Y, 1 / B y) (1 / B Y - 1 / 4 * (1 / B (Y / 4))) Y := by
  have hfc : ContinuousOn (fun y => 1 / B y) (Set.Ioi 0) :=
    continuousOn_const.div hB fun y hy => hB0 y hy
  have hint : ∀ a b : ℝ, 0 < a → 0 < b →
      IntervalIntegrable (fun y => 1 / B y) MeasureTheory.volume a b := by
    intro a b ha hb
    refine ContinuousOn.intervalIntegrable (hfc.mono fun x hx => ?_)
    rcases le_total a b with h | h
    · rw [Set.uIcc_of_le h] at hx
      exact lt_of_lt_of_le ha hx.1
    · rw [Set.uIcc_of_ge h] at hx
      exact lt_of_lt_of_le hb hx.1
  have hderiv : ∀ u : ℝ, 0 < u →
      HasDerivAt (fun u => ∫ x in (1 : ℝ)..u, 1 / B x) (1 / B u) u := fun u hu =>
    intervalIntegral.integral_hasDerivAt_right (hint 1 u one_pos hu)
      (hfc.stronglyMeasurableAtFilter isOpen_Ioi u hu) (hfc.continuousAt (Ioi_mem_nhds hu))
  have h1 := hderiv Y hY
  have h2 := (hderiv (Y / 4) (by positivity)).comp Y ((hasDerivAt_id' Y).div_const 4)
  have h3 := h1.sub h2
  rw [show 1 / B Y - 1 / B (Y / 4) * (1 / 4) = 1 / B Y - 1 / 4 * (1 / B (Y / 4)) by ring] at h3
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hY] with Y' hY'
  exact (intervalIntegral.integral_interval_sub_left (hint 1 Y' one_pos hY')
    (hint 1 (Y' / 4) one_pos (by have : (0 : ℝ) < Y' := hY'; positivity))).symm

/-- **Logarithmic derivative of the averaged reciprocal speed.** With `B` as in
`hasDerivAt_quarterIntegral` and `Y > 0`, the average `J(Y) = (1/Y) ∫_{Y/4}^{Y} dy / B(y)`
satisfies `J′(Y) = (E(Y) − J(Y)) / Y` with `E(Y) = 1/B(Y) − 1/(4 B(Y/4))`. In the notation
`D = Y d/dY` this is `DJ = E − J` (quotient rule). -/
theorem hasDerivAt_quarterIntegral_div {B : ℝ → ℝ} (hB : ContinuousOn B (Set.Ioi 0))
    (hB0 : ∀ y, 0 < y → B y ≠ 0) {Y : ℝ} (hY : 0 < Y) :
    HasDerivAt (fun Y => (∫ y in Y / 4..Y, 1 / B y) / Y)
      ((1 / B Y - 1 / (4 * B (Y / 4)) - (∫ y in Y / 4..Y, 1 / B y) / Y) / Y) Y := by
  convert (hasDerivAt_quarterIntegral hB hB0 hY).div (hasDerivAt_id' Y) hY.ne' using 1
  field_simp

/-- **Derivative of the curvature-scaled halving time.** If `A` has derivative `A′` at
`Y > 0` and `B` is as in `hasDerivAt_quarterIntegral`, then `H = A J` has derivative
`A′ J + A (E − J)/Y`. Multiplying by `Y` gives the source formula `DH = (DA) J + A (E − J)`
(product rule). -/
theorem hasDerivAt_mul_quarterIntegral_div {B A : ℝ → ℝ} {A' : ℝ}
    (hB : ContinuousOn B (Set.Ioi 0)) (hB0 : ∀ y, 0 < y → B y ≠ 0) {Y : ℝ} (hY : 0 < Y)
    (hA : HasDerivAt A A' Y) :
    HasDerivAt (fun Y => A Y * ((∫ y in Y / 4..Y, 1 / B y) / Y))
      (A' * ((∫ y in Y / 4..Y, 1 / B y) / Y) +
        A Y * ((1 / B Y - 1 / (4 * B (Y / 4)) - (∫ y in Y / 4..Y, 1 / B y) / Y) / Y)) Y :=
  hA.mul (hasDerivAt_quarterIntegral_div hB hB0 hY)

/-- **Change of variables `y = Yz`.** For any function `B` and `Y ≠ 0`,
`(1/Y) ∫_{Y/4}^{Y} dy / B(y) = ∫_{1/4}^{1} dz / B(Yz)`. No integrability is needed: both
sides are Lebesgue interval integrals related by the linear substitution. -/
theorem inv_mul_quarterIntegral_eq (B : ℝ → ℝ) {Y : ℝ} (hY : Y ≠ 0) :
    1 / Y * (∫ y in Y / 4..Y, 1 / B y) = ∫ z in (1 / 4 : ℝ)..1, 1 / B (Y * z) := by
  rw [intervalIntegral.integral_comp_mul_left (fun y => 1 / B y) hY, smul_eq_mul, mul_one,
    show Y * (1 / 4) = Y / 4 by ring, one_div Y]

/-- **Reciprocal bounds.** If `1 < b < 1 + 6/y²`, then `1 − 6/y² ≤ 1/b ≤ 1`. The lower
bound is `1/b ≥ 2 − b`, the case `x = b − 1 ≥ 0` of `1/(1 + x) ≥ 1 − x`. With `y = Yz` and
`t = 1/Y` this is the hypothesis `1 − 6t²/z² ≤ F(z) ≤ 1` of the end estimates. -/
theorem inv_bounds_of_lt {y b : ℝ} (hb : 1 < b) (hb' : b < 1 + 6 / y ^ 2) :
    1 - 6 / y ^ 2 ≤ 1 / b ∧ 1 / b ≤ 1 := by
  have hb0 : 0 < b := by linarith
  have hx : 0 ≤ 6 / y ^ 2 := by positivity
  refine ⟨?_, (div_le_one hb0).mpr hb.le⟩
  rw [le_div_iff₀ hb0]
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hb.le)]

/-- **Lower bound for the end integral.** If `F` is interval integrable on `[1/4, 1]` and
`F(z) ≥ 1 − 6t²/z²` there, then `∫_{1/4}^{1} F ≥ 3/4 − 18t²`. The constant is
`6 · ∫_{1/4}^{1} z⁻² dz = 6 · 3 = 18`; integrability is used to compare the integrals. -/
theorem end_integral_lower {F : ℝ → ℝ} {t : ℝ}
    (hF : IntervalIntegrable F MeasureTheory.volume (1 / 4) 1)
    (hlow : ∀ z ∈ Set.Icc (1 / 4 : ℝ) 1, 1 - 6 * t ^ 2 / z ^ 2 ≤ F z) :
    3 / 4 - 18 * t ^ 2 ≤ ∫ z in (1 / 4 : ℝ)..1, F z := by
  have hIcc : Set.uIcc (1 / 4 : ℝ) 1 = Set.Icc (1 / 4) 1 := Set.uIcc_of_le (by norm_num)
  have hz0 : ∀ z ∈ Set.uIcc (1 / 4 : ℝ) 1, z ≠ 0 := by
    intro z hz
    rw [hIcc] at hz
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) hz.1)
  have hderiv : ∀ z ∈ Set.uIcc (1 / 4 : ℝ) 1,
      HasDerivAt (fun z => z + 6 * t ^ 2 * z⁻¹) (1 + 6 * t ^ 2 * -(z ^ 2)⁻¹) z := fun z hz =>
    (hasDerivAt_id' z).add ((hasDerivAt_inv (hz0 z hz)).const_mul (6 * t ^ 2))
  have hgi : IntervalIntegrable (fun z : ℝ => 1 + 6 * t ^ 2 * -(z ^ 2)⁻¹)
      MeasureTheory.volume (1 / 4) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.add (continuousOn_const.mul (ContinuousOn.neg ?_))
    exact (continuousOn_pow 2).inv₀ fun z hz => pow_ne_zero 2 (hz0 z hz)
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hgi
  have hmono := intervalIntegral.integral_mono_on (by norm_num) hgi hF fun z hz => by
    have := hlow z hz
    have hz2 : 6 * t ^ 2 / z ^ 2 = 6 * t ^ 2 * (z ^ 2)⁻¹ := by ring
    linarith
  rw [hval] at hmono
  norm_num at hmono
  linarith

/-- **Upper bound for the endpoint term.** If `F(1) ≤ 1` and `F(1/4) ≥ 1 − 6t²/(1/4)²`
`= 1 − 96t²`, then `F(1) − F(1/4)/4 ≤ 3/4 + 24t²`. The coefficient of `F(1/4)` is negative,
so its lower bound is the one used; `24 = 96/4`. -/
theorem end_endpoint_upper {F : ℝ → ℝ} {t : ℝ} (h1 : F 1 ≤ 1)
    (hquarter : 1 - 6 * t ^ 2 / (1 / 4) ^ 2 ≤ F (1 / 4)) :
    F 1 - F (1 / 4) / 4 ≤ 3 / 4 + 24 * t ^ 2 := by
  have h96 : 6 * t ^ 2 / (1 / 4) ^ 2 = 96 * t ^ 2 := by ring
  linarith

/-- **The end bound `DJ ≤ 42t²`.** If `F` is interval integrable on `[1/4, 1]` and
`1 − 6t²/z² ≤ F(z) ≤ 1` there, then `F(1) − F(1/4)/4 − ∫_{1/4}^{1} F ≤ 42t²`. This combines
`end_integral_lower` (constant 18) and `end_endpoint_upper` (constant 24). -/
theorem end_DJ_upper {F : ℝ → ℝ} {t : ℝ}
    (hF : IntervalIntegrable F MeasureTheory.volume (1 / 4) 1)
    (hbd : ∀ z ∈ Set.Icc (1 / 4 : ℝ) 1, 1 - 6 * t ^ 2 / z ^ 2 ≤ F z ∧ F z ≤ 1) :
    F 1 - F (1 / 4) / 4 - (∫ z in (1 / 4 : ℝ)..1, F z) ≤ 42 * t ^ 2 := by
  have hJ := end_integral_lower hF fun z hz => (hbd z hz).1
  have hE := end_endpoint_upper (hbd 1 (by norm_num)).2 (hbd (1 / 4) (by norm_num)).1
  linarith

/-- **End constants for the halving integral.** Let `Y > 0`, let `B` be continuous on
`[Y/4, Y]` with `1 < B(y) < 1 + 6/y²` there, and put `t = 1/Y`. Then
`J = (1/Y) ∫_{Y/4}^{Y} dy/B(y) ≥ 3/4 − 18t²` and
`E − J ≤ 42t²` with `E = 1/B(Y) − 1/(4 B(Y/4))`. The proof substitutes `y = Yz`
(`inv_mul_quarterIntegral_eq`) and applies the bounds above to `F(z) = 1/B(Yz)`; continuity
gives integrability and `inv_bounds_of_lt` gives `1 − 6t²/z² ≤ F(z) ≤ 1`. -/
theorem end_constants {B : ℝ → ℝ} {Y : ℝ} (hY : 0 < Y)
    (hB : ContinuousOn B (Set.Icc (Y / 4) Y))
    (hbd : ∀ y ∈ Set.Icc (Y / 4) Y, 1 < B y ∧ B y < 1 + 6 / y ^ 2) :
    3 / 4 - 18 * (1 / Y) ^ 2 ≤ 1 / Y * (∫ y in Y / 4..Y, 1 / B y) ∧
      1 / B Y - 1 / (4 * B (Y / 4)) - 1 / Y * (∫ y in Y / 4..Y, 1 / B y) ≤
        42 * (1 / Y) ^ 2 := by
  have hmaps : Set.MapsTo (fun z => Y * z) (Set.Icc (1 / 4 : ℝ) 1) (Set.Icc (Y / 4) Y) := by
    intro z hz
    constructor <;> nlinarith [hz.1, hz.2]
  have hF : IntervalIntegrable (fun z => 1 / B (Y * z)) MeasureTheory.volume (1 / 4) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num)]
    refine continuousOn_const.div (hB.comp (continuousOn_const.mul continuousOn_id) hmaps) ?_
    intro z hz
    exact ne_of_gt (lt_trans one_pos (hbd _ (hmaps hz)).1)
  have hbdF : ∀ z ∈ Set.Icc (1 / 4 : ℝ) 1,
      1 - 6 * (1 / Y) ^ 2 / z ^ 2 ≤ 1 / B (Y * z) ∧ 1 / B (Y * z) ≤ 1 := by
    intro z hz
    have hb := hbd _ (hmaps hz)
    have h := inv_bounds_of_lt hb.1 hb.2
    have he : 6 / (Y * z) ^ 2 = 6 * (1 / Y) ^ 2 / z ^ 2 := by ring
    rw [he] at h
    exact h
  have hJ := end_integral_lower hF fun z hz => (hbdF z hz).1
  have hDJ := end_DJ_upper hF hbdF
  rw [← inv_mul_quarterIntegral_eq B hY.ne'] at hJ hDJ
  simp only [mul_one, show Y * (1 / 4) = Y / 4 by ring] at hDJ
  refine ⟨hJ, ?_⟩
  rw [show 1 / (4 * B (Y / 4)) = 1 / B (Y / 4) / 4 by ring]
  exact hDJ

/-- **The curvature factor identity.** Let `S² = w (y + 2 + 2w)`, `Dw = 1 + w − S`, and let
`DS` satisfy `2 S DS = Dw (y + 2 + 2w) + w (y + 2 Dw)`, the `D`-derivative of the first
equation (`D y = y`). Put `B = S − 2w` and `A = 2S − 3w − 1`. If `w ≠ 0` and `S ≠ 0`, then
`DA = 2 DS − 3 Dw = w + B − 1 − B(B − 1)/w`, and `A = 2B + w − 1`. The hypothesis `S ≠ 0` is
needed to determine `DS`; on the Bryant profile `S > 0`. -/
theorem curvature_factor_identity {y w S Dw DS B A : ℝ} (hw : w ≠ 0) (hS : S ≠ 0)
    (hS2 : S ^ 2 = w * (y + 2 + 2 * w)) (hDw : Dw = 1 + w - S)
    (hDS : 2 * S * DS = Dw * (y + 2 + 2 * w) + w * (y + 2 * Dw))
    (hB : B = S - 2 * w) (hA : A = 2 * S - 3 * w - 1) :
    2 * DS - 3 * Dw = w + B - 1 - B * (B - 1) / w ∧ A = 2 * B + w - 1 := by
  subst hB hA hDw
  refine ⟨?_, by ring⟩
  have key : w * S * (2 * DS - 3 * (1 + w - S)) =
      w * S * (w + (S - 2 * w) - 1) - S * ((S - 2 * w) * (S - 2 * w - 1)) := by
    linear_combination w * hDS - (1 + 2 * w - S) * hS2
  apply mul_left_cancel₀ (mul_ne_zero hw hS)
  rw [key]
  field_simp

/-- **The curvature factor decreases on the end.** Let `0 < t ≤ 1/96`, `0 < w < 41t/40` and
`1 + 9t²/5 < B < 1 + 6t²`, and put `A = 2B + w − 1`. Then
`w + B − 1 − B(B − 1)/w < −(3/5) t A`. By `curvature_factor_identity` the left side is `DA`.
The decisive term is `B(B − 1)/w > (9t²/5)/(41t/40) = 72t/41`; the remaining terms are
`w + B − 1 < 41t/40 + 6t²` and `A < 1 + 41t/40 + 12t²`. -/
theorem curvature_factor_bound {t w B : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 96) (hw : 0 < w)
    (hw' : w < 41 * t / 40) (hB : 1 + 9 * t ^ 2 / 5 < B) (hB' : B < 1 + 6 * t ^ 2) :
    w + B - 1 - B * (B - 1) / w < -(3 / 5) * t * (2 * B + w - 1) := by
  have ht2 : 0 < t ^ 2 := by positivity
  have hB1 : 9 * t ^ 2 / 5 < B - 1 := by linarith
  have hBB : 9 * t ^ 2 / 5 < B * (B - 1) := by nlinarith
  have hq : 72 * t / 41 < B * (B - 1) / w := by
    rw [lt_div_iff₀ hw]
    have : 72 * t / 41 * w < 72 * t / 41 * (41 * t / 40) :=
      mul_lt_mul_of_pos_left hw' (by positivity)
    nlinarith
  have h1 : t * B < t * (1 + 6 * t ^ 2) := mul_lt_mul_of_pos_left hB' ht
  have h2 : t * w < t * (41 * t / 40) := mul_lt_mul_of_pos_left hw' ht
  have h3 : t * (41 / 40 - 72 / 41 + 3 / 5 + (6 + 123 / 200) * t + 36 / 5 * t ^ 2) < 0 := by
    refine mul_neg_of_pos_of_neg ht ?_
    nlinarith
  nlinarith

/-- **The sign of `DH` on the end.** Let `0 < t ≤ 1/96`, `A > 0`, `J ≥ 3/4 − 18t²`,
`DJ ≤ 42t²` and `DA < −(3/5) t A`. Then `(DA) J + A (DJ) < 0`. Indeed `J > 0`, so
`(DA) J + A (DJ) < t A [−(3/5)(3/4 − 18t²) + 42t]`, and the bracket is negative on
`(0, 1/96]` (numerically about `−0.0113` at `t = 1/96`; that value is not proved here). -/
theorem end_sign {t A J DA DJ : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 96) (hA : 0 < A)
    (hJ : 3 / 4 - 18 * t ^ 2 ≤ J) (hDJ : DJ ≤ 42 * t ^ 2) (hDA : DA < -(3 / 5) * t * A) :
    DA * J + A * DJ < 0 := by
  have hJ0 : 0 < J := by nlinarith
  have k1 : DA * J < -(3 / 5) * t * A * J := mul_lt_mul_of_pos_right hDA hJ0
  have k2 : A * DJ ≤ A * (42 * t ^ 2) := mul_le_mul_of_nonneg_left hDJ hA.le
  have k3 : t * A * (3 / 4 - 18 * t ^ 2) ≤ t * A * J :=
    mul_le_mul_of_nonneg_left hJ (by positivity)
  have k4 : t * A * (-(3 / 5) * (3 / 4 - 18 * t ^ 2) + 42 * t) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by nlinarith)
  nlinarith

/-- **Tip residual identity.** For the tip trial function `w = 1 − y/6 + k y²`, whose
`D`-derivative is `Dw = y w′ = −y/6 + 2k y²`, the squared residual is
`w (y + 2 + 2w) − (1 + w − Dw)² = y² (10k − 1/9 + yk/3 + y²k²)`. Here `1 + w − Dw = 2 − k y²`. -/
theorem tip_residual (y k : ℝ) :
    profileResidual y (1 - y / 6 + k * y ^ 2) (-(y / 6) + 2 * k * y ^ 2) =
      y ^ 2 * (10 * k - 1 / 9 + y * k / 3 + y ^ 2 * k ^ 2) := by
  unfold profileResidual
  ring

/-- **The lower tip quadratic.** For `0 < y ≤ 1/4` and `k = 0.011`, the residual of
`1 − y/6 + k y²` is negative, and the unsquared factor `1 + w − Dw = 2 − k y²` is positive.
The proof bounds the bracket `10k − 1/9 + yk/3 + y²k²` above by a negative number (its value
at `y = 1/4` is about `−0.000187`; this numerical value is not proved here). -/
theorem tip_lower_residual_neg {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1 / 4) :
    profileResidual y (1 - y / 6 + 11 / 1000 * y ^ 2) (-(y / 6) + 2 * (11 / 1000) * y ^ 2) < 0 ∧
      0 < 2 - y ^ 2 * (11 / 1000) := by
  rw [tip_residual]
  have hy2 : y ^ 2 ≤ 1 / 16 := by nlinarith
  refine ⟨mul_neg_of_pos_of_neg (by positivity) (by nlinarith), by nlinarith⟩

/-- **The upper tip quadratic.** For `0 < y ≤ 1/4` and `k = 0.01112`, the residual of
`1 − y/6 + k y²` is positive (already `10k − 1/9 > 0`), and the unsquared factor
`2 − k y²` is positive. -/
theorem tip_upper_residual_pos {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1 / 4) :
    0 < profileResidual y (1 - y / 6 + 1112 / 100000 * y ^ 2)
        (-(y / 6) + 2 * (1112 / 100000) * y ^ 2) ∧
      0 < 2 - y ^ 2 * (1112 / 100000) := by
  rw [tip_residual]
  have hy2 : y ^ 2 ≤ 1 / 16 := by nlinarith
  refine ⟨mul_pos (by positivity) (by nlinarith [sq_nonneg y]), by nlinarith⟩

/-- The two tip coefficients straddle the Taylor coefficient `1/90` of the profile:
`0.011 < 1/90 < 0.01112`. -/
theorem tip_coefficients_bracket : (11 / 1000 : ℝ) < 1 / 90 ∧ (1 / 90 : ℝ) < 1112 / 100000 := by
  constructor <;> norm_num

/-- **Residual of the end lower bound.** In the variable `t = 1/y` a trial function `f(t)` has
`Dw = −t f′(t)`. For `L = t + 2t² + 10t³` (so `L′ = 1 + 4t + 30t²`) and every `t > 0`, the
residual `L (1/t + 2 + 2L) − (1 + L + t L′)²` equals `t³(−76 − 148t − 400t² − 1400t³)`,
hence is negative; the unsquared factor `1 + L + t L′` is positive. -/
theorem end_lower_residual_neg {t : ℝ} (ht : 0 < t) :
    profileResidual (1 / t) (t + 2 * t ^ 2 + 10 * t ^ 3) (-(t * (1 + 4 * t + 30 * t ^ 2))) < 0 ∧
      0 < 1 + (t + 2 * t ^ 2 + 10 * t ^ 3) + t * (1 + 4 * t + 30 * t ^ 2) := by
  have h : profileResidual (1 / t) (t + 2 * t ^ 2 + 10 * t ^ 3)
      (-(t * (1 + 4 * t + 30 * t ^ 2))) =
      t ^ 3 * (-76 - 148 * t - 400 * t ^ 2 - 1400 * t ^ 3) := by
    unfold profileResidual
    field_simp
    ring
  rw [h]
  exact ⟨mul_neg_of_pos_of_neg (by positivity) (by nlinarith [pow_pos ht 2, pow_pos ht 3]),
    by positivity⟩

/-- **Residual of the end upper bound for `y ≥ 24`.** For `U = L + 264t⁴` (so
`U′ = 1 + 4t + 30t² + 1056t³`) and `0 < t ≤ 1/24`, the residual
`U (1/t + 2 + 2U) − (1 + U + t U′)²` equals
`t³(188 − 2260t − 4624t² − 15128t³ − 95040t⁴ − 1603008t⁵)`, which is positive; the
unsquared factor `1 + U + t U′` is positive. -/
theorem end_upper_residual_pos {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 24) :
    0 < profileResidual (1 / t) (t + 2 * t ^ 2 + 10 * t ^ 3 + 264 * t ^ 4)
        (-(t * (1 + 4 * t + 30 * t ^ 2 + 1056 * t ^ 3))) ∧
      0 < 1 + (t + 2 * t ^ 2 + 10 * t ^ 3 + 264 * t ^ 4) +
        t * (1 + 4 * t + 30 * t ^ 2 + 1056 * t ^ 3) := by
  have h : profileResidual (1 / t) (t + 2 * t ^ 2 + 10 * t ^ 3 + 264 * t ^ 4)
      (-(t * (1 + 4 * t + 30 * t ^ 2 + 1056 * t ^ 3))) =
      t ^ 3 * (188 - 2260 * t - 4624 * t ^ 2 - 15128 * t ^ 3 - 95040 * t ^ 4 -
        1603008 * t ^ 5) := by
    unfold profileResidual
    field_simp
    ring
  rw [h]
  have p2 := pow_le_pow_left₀ ht.le ht' 2
  have p3 := pow_le_pow_left₀ ht.le ht' 3
  have p4 := pow_le_pow_left₀ ht.le ht' 4
  have p5 := pow_le_pow_left₀ ht.le ht' 5
  refine ⟨mul_pos (by positivity) ?_, by positivity⟩
  norm_num at p2 p3 p4 p5
  linarith

/-- **Residual of the middle upper bound for `16 ≤ y ≤ 24`.** For
`M = t + 2t² − 25t³ + 1104t⁴` (so `M′ = 1 + 4t − 75t² + 4416t³`) and `1/24 ≤ t ≤ 1/16`, the
residual `M (1/t + 2 + 2M) − (1 + M + t M′)²` is `t²` times a degree-six polynomial `p`, and
`p > 0` there. The proof writes `p` in powers of `s = t − 1/24 ∈ [0, 1/48]` and bounds each
`sᵏ` by `s (1/48)^(k−1)`; numerically `p(1/24) ≈ 0.2955` (not proved here). The
unsquared factor is `1 + 2t + 6t² + t³(5520t − 100)`, positive because `t ≥ 1/24`. -/
theorem end_middle_residual_pos {t : ℝ} (ht : 1 / 24 ≤ t) (ht' : t ≤ 1 / 16) :
    0 < profileResidual (1 / t) (t + 2 * t ^ 2 - 25 * t ^ 3 + 1104 * t ^ 4)
        (-(t * (1 + 4 * t - 75 * t ^ 2 + 4416 * t ^ 3))) ∧
      0 < 1 + (t + 2 * t ^ 2 - 25 * t ^ 3 + 1104 * t ^ 4) +
        t * (1 + 4 * t - 75 * t ^ 2 + 4416 * t ^ 3) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have h : profileResidual (1 / t) (t + 2 * t ^ 2 - 25 * t ^ 3 + 1104 * t ^ 4)
      (-(t * (1 + 4 * t - 75 * t ^ 2 + 4416 * t ^ 3))) =
      t ^ 2 * (-35 + 1238 * t - 8560 * t ^ 2 - 16664 * t ^ 3 - 66158 * t ^ 4 +
        993600 * t ^ 5 - 28032768 * t ^ 6) := by
    unfold profileResidual
    field_simp
    ring
  rw [h]
  have hs0 : 0 ≤ t - 1 / 24 := by linarith
  have hs1 : t - 1 / 24 ≤ 1 / 48 := by linarith
  have hk : ∀ n : ℕ, (t - 1 / 24) ^ (n + 1) ≤ (t - 1 / 24) * (1 / 48) ^ n := fun n => by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hs1 n) hs0
  have k1 := hk 1
  have k2 := hk 2
  have k3 := hk 3
  have k4 := hk 4
  have k5 := hk 5
  have k6 : 0 ≤ (t - 1 / 24) ^ 6 := by positivity
  refine ⟨mul_pos (by positivity) ?_, ?_⟩
  · norm_num at k1 k2 k3 k4 k5
    nlinarith
  · have : 0 ≤ t ^ 3 * (5520 * t - 100) := mul_nonneg (by positivity) (by linarith)
    nlinarith [sq_nonneg t]

/-- The two upper bounds for the end profile agree at `y = 24`:
`M(1/24) = U(1/24)`, where `M = t + 2t² − 25t³ + 1104t⁴` and `U = t + 2t² + 10t³ + 264t⁴`.
Both equal `215/4608`. -/
theorem end_upper_bounds_agree :
    (1 / 24 : ℝ) + 2 * (1 / 24) ^ 2 - 25 * (1 / 24) ^ 3 + 1104 * (1 / 24) ^ 4 =
      1 / 24 + 2 * (1 / 24) ^ 2 + 10 * (1 / 24) ^ 3 + 264 * (1 / 24) ^ 4 := by
  norm_num

end RicciFlow.Geometry.Metric.RicciSoliton.BryantHalvingTwoTurns
