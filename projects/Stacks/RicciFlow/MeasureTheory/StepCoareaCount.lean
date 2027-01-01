/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # The one-dimensional coarea count for step functions

Source: Geometric Measure Theory, Chapter 5 §4, "Perimeters of superlevel sets",
page `geometric-measure-theory/bv-coarea.html`.

For a real number `a` write `levelIndicator a t = 𝟙{a > t}`, the indicator of the levels `t`
lying strictly below `a`. This file proves the explicit one-dimensional statements of the page.

* One jump (section `#bars`, and "for two numbers" in section `#limit`): for real `a, b`,
  `|𝟙{a > t} − 𝟙{b > t}|` is the indicator of `[min a b, max a b)`, so its integral over the
  line is `|a − b|` (`abs_levelIndicator_sub`, `integral_abs_levelIndicator_sub`).
* Layers (section `#proof`): for every real `a`,
  `∫ (𝟙{a > t} − 𝟙{0 > t}) dt = a` (`integral_levelIndicator_sub_zero`). The integrand is
  `1` on `[0, a)` and `−1` on `[a, 0)` (`levelIndicator_sub_zero`), hence integrable
  (`integrable_levelIndicator_sub`). Neither indicator is integrable alone
  (`not_integrable_levelIndicator`), which is why the page subtracts `𝟙{0 > t}`.
* Discrete coarea (section `#bars`, fold-out `#exact`): for successive values
  `v 0, …, v n` of a step function, the endpoint count at level `t` is
  `P(t) = ∑_{i < n} |𝟙{v (i+1) > t} − 𝟙{v i > t}|` (`perimeterCount`), and
  `∫ P(t) dt = ∑_{i < n} |v (i+1) − v i|`, the total variation (`integral_perimeterCount`).
* The worked example (section `#bars`, figure `#step-levels`): the values `2, 1, 3, 0, 2`
  padded by zeros. The jumps sum to `12`; `P = 4` on `[0, 1)`, `6` on `[1, 2)`, `2` on
  `[2, 3)` and `0` elsewhere; `∫ P = 12 = 4 + 6 + 2`; and `∫₀^{1/2} P = 2`, the widget readout
  at level `0.5`.
* The ramp substitution (section `#ramp`): for `j > 0`, every `u` and every `g : ℝ → ℝ`,
  `∫ j g(j(u − t)) dt = ∫ g`. With `g = F'` for the C¹ smoothstep `F(s) = 3s² − 2s³` on
  `[0, 1]` (`smoothstepDeriv`, which is `6s(1 − s)` on `[0, 1]` and `0` elsewhere) the value
  is `1`. The page asks for a smooth `F`; this C¹ choice only tests the substitution.
* `∑_{j ≥ 1} 2^{-j} = 1` (section `#limit`).

Not proved here: the Fleming–Rishel formula `|Du|(V) = ∫ P(E_t; V) dt` of the figure `#coarea`,
its weighted form (figure `#weighted`), and the identification of `P(t)` with the perimeter of the
superlevel set `{u > t}` of an actual step function on the line.
-/

namespace RicciFlow.MeasureTheory.StepCoareaCount

open _root_.MeasureTheory

/-- The level indicator `levelIndicator a t = 𝟙{a > t}`: it is `1` when the level `t` lies
strictly below the value `a`, and `0` otherwise. As a function of `t` it is the indicator of
the half-line `(-∞, a)`, which has infinite length. -/
noncomputable def levelIndicator (a t : ℝ) : ℝ := (Set.Iio a).indicator (fun _ => (1 : ℝ)) t

/-- The endpoint count at level `t` of the step function whose successive values are
`v 0, v 1, …, v n`: one for each jump `i` (from `v i` to `v (i + 1)`) at which exactly one of
the two neighbouring values lies strictly above `t`. In section `#bars` of the page these are
the endpoints of the colored intervals, that is, the perimeter of `{u > t}`; that
identification with an actual set is not proved here. -/
noncomputable def perimeterCount (v : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, |levelIndicator (v (i + 1)) t - levelIndicator (v i) t|

/-- The successive values of the page's example: `0` (to the left), then `2, 1, 3, 0, 2` on
the intervals `[i, i + 1)`, `i = 0, …, 4`, then `0` again (every index from `6` on). -/
def exampleValues (i : ℕ) : ℝ := [0, 2, 1, 3, 0, 2].getD i 0

/-- The derivative `F'(s) = 6s(1 − s)` of the C¹ smoothstep `F(s) = 3s² − 2s³` on `[0, 1]`,
extended by `0` outside `[0, 1]`. It is nonnegative with total integral `F(1) − F(0) = 1`. -/
noncomputable def smoothstepDeriv (s : ℝ) : ℝ :=
  (Set.Icc 0 1).indicator (fun s => 6 * s * (1 - s)) s

private theorem exampleValues_zero : exampleValues 0 = 0 := rfl
private theorem exampleValues_one : exampleValues 1 = 2 := rfl
private theorem exampleValues_two : exampleValues 2 = 1 := rfl
private theorem exampleValues_three : exampleValues 3 = 3 := rfl
private theorem exampleValues_four : exampleValues 4 = 0 := rfl
private theorem exampleValues_five : exampleValues 5 = 2 := rfl
private theorem exampleValues_six : exampleValues 6 = 0 := rfl

/-- A difference of two level indicators is a signed indicator of a bounded interval:
`𝟙{a > t} − 𝟙{b > t} = 𝟙_{[b, a)}(t) − 𝟙_{[a, b)}(t)` (one of the two intervals is empty). -/
theorem levelIndicator_sub (a b t : ℝ) :
    levelIndicator a t - levelIndicator b t =
      (Set.Ico b a).indicator (fun _ => (1 : ℝ)) t -
        (Set.Ico a b).indicator (fun _ => (1 : ℝ)) t := by
  simp only [levelIndicator, Set.indicator_apply, Set.mem_Iio, Set.mem_Ico]
  split_ifs <;> first | (simp_all; done) | (simp_all; linarith)

/-- One jump (section `#bars`): `|𝟙{a > t} − 𝟙{b > t}|` is the indicator of the levels
`min a b ≤ t < max a b`, those at which exactly one of `a, b` lies above `t`. -/
theorem abs_levelIndicator_sub (a b t : ℝ) :
    |levelIndicator a t - levelIndicator b t| =
      (Set.Ico (min a b) (max a b)).indicator (fun _ => (1 : ℝ)) t := by
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab]
    simp only [levelIndicator, Set.indicator_apply, Set.mem_Iio, Set.mem_Ico]
    split_ifs <;> first | (simp_all; done) | (simp_all; linarith)
  · rw [min_eq_right hab, max_eq_left hab]
    simp only [levelIndicator, Set.indicator_apply, Set.mem_Iio, Set.mem_Ico]
    split_ifs <;> first | (simp_all; done) | (simp_all; linarith)

/-- The indicator of a bounded interval `[a, b)` is integrable on the line. -/
theorem integrable_indicator_Ico_one (a b : ℝ) :
    Integrable (fun t => (Set.Ico a b).indicator (fun _ => (1 : ℝ)) t) :=
  (integrableOn_const (by simp [Real.volume_Ico])).integrable_indicator measurableSet_Ico

/-- The integral of the indicator of `[a, b)` is its length `max (b − a) 0`. -/
theorem integral_indicator_Ico_one (a b : ℝ) :
    (∫ t, (Set.Ico a b).indicator (fun _ => (1 : ℝ)) t) = max (b - a) 0 := by
  rw [integral_indicator measurableSet_Ico, setIntegral_const, Real.volume_real_Ico,
    smul_eq_mul, mul_one]

/-- One jump, integrated (section `#bars`; "for two numbers" in section `#limit`): the levels at
which `𝟙{a > t}` and `𝟙{b > t}` disagree form an interval of length `|a − b|`, so
`∫ |𝟙{a > t} − 𝟙{b > t}| dt = |a − b|`. The integrand is integrable
(`integrable_levelIndicator_sub`), so this is not Lean's junk value. -/
theorem integral_abs_levelIndicator_sub (a b : ℝ) :
    (∫ t, |levelIndicator a t - levelIndicator b t|) = |a - b| := by
  simp_rw [abs_levelIndicator_sub]
  rw [integral_indicator_Ico_one, max_eq_left (sub_nonneg.mpr min_le_max), max_sub_min_eq_abs,
    abs_sub_comm]

/-- A single level indicator `t ↦ 𝟙{a > t}` is not integrable on the line: it is `1` on the
half-line `(-∞, a)` of infinite length. This is why the layer identity subtracts `𝟙{0 > t}`
(section `#proof`: "without the subtraction the integral would be infinite"). -/
theorem not_integrable_levelIndicator (a : ℝ) : ¬ Integrable (fun t => levelIndicator a t) := by
  intro h
  have h2 : Integrable ((Set.Iio a).indicator (fun _ => (1 : ℝ))) := h
  have h3 : IntegrableOn (fun _ => (1 : ℝ)) (Set.Iio a) :=
    (integrable_indicator_iff measurableSet_Iio).mp h2
  rw [integrableOn_const_iff] at h3
  simp [Real.volume_Iio] at h3

/-- The layer integrand (section `#proof`): `𝟙{a > t} − 𝟙{0 > t}` is `1` on `[0, a)` when
`a ≥ 0`, `−1` on `[a, 0)` when `a < 0`, and `0` elsewhere. -/
theorem levelIndicator_sub_zero (a t : ℝ) :
    levelIndicator a t - levelIndicator 0 t =
      (Set.Ico 0 a).indicator (fun _ => (1 : ℝ)) t -
        (Set.Ico a 0).indicator (fun _ => (1 : ℝ)) t :=
  levelIndicator_sub a 0 t

/-- The difference of two level indicators is integrable on the line, although neither is
integrable alone (`not_integrable_levelIndicator`). -/
theorem integrable_levelIndicator_sub (a b : ℝ) :
    Integrable (fun t => levelIndicator a t - levelIndicator b t) := by
  simp_rw [levelIndicator_sub a b]
  exact (integrable_indicator_Ico_one b a).sub (integrable_indicator_Ico_one a b)

/-- `∫ (𝟙{a > t} − 𝟙{b > t}) dt = a − b` for all real `a, b`, with an integrable integrand. -/
theorem integral_levelIndicator_sub (a b : ℝ) :
    (∫ t, (levelIndicator a t - levelIndicator b t)) = a - b := by
  simp_rw [levelIndicator_sub a b]
  rw [integral_sub (integrable_indicator_Ico_one b a) (integrable_indicator_Ico_one a b),
    integral_indicator_Ico_one, integral_indicator_Ico_one, max_def, max_def]
  split_ifs <;> linarith

/-- The layer identity (section `#proof`): for every real `a`,
`a = ∫ (𝟙{a > t} − 𝟙{0 > t}) dt`. The integrand is integrable
(`integrable_levelIndicator_sub`), so the identity is a genuine integral. -/
theorem integral_levelIndicator_sub_zero (a : ℝ) :
    (∫ t, (levelIndicator a t - levelIndicator 0 t)) = a := by
  rw [integral_levelIndicator_sub, sub_zero]

/-- The endpoint count `t ↦ P(t)` of a step function is integrable on the line. -/
theorem integrable_perimeterCount (v : ℕ → ℝ) (n : ℕ) : Integrable (perimeterCount v n) :=
  integrable_finsetSum _ fun _ _ => (integrable_levelIndicator_sub _ _).abs

/-- The discrete coarea formula (section `#bars`, fold-out `#exact`): for a step function with
successive values `v 0, …, v n`, the integral over all levels of the endpoint count equals the
total variation, `∫ P(t) dt = ∑_{i < n} |v (i + 1) − v i|`. Each jump `i` is counted at the
levels of `[min, max)` of its two values, an interval of length `|v (i + 1) − v i|`. -/
theorem integral_perimeterCount (v : ℕ → ℝ) (n : ℕ) :
    (∫ t, perimeterCount v n t) = ∑ i ∈ Finset.range n, |v (i + 1) - v i| := by
  have hint : ∀ i ∈ Finset.range n,
      Integrable (fun t => |levelIndicator (v (i + 1)) t - levelIndicator (v i) t|) :=
    fun _ _ => (integrable_levelIndicator_sub _ _).abs
  rw [show (∫ t, perimeterCount v n t) =
      ∫ t, ∑ i ∈ Finset.range n, |levelIndicator (v (i + 1)) t - levelIndicator (v i) t|
      from rfl, integral_finsetSum _ hint]
  exact Finset.sum_congr rfl fun _ _ => integral_abs_levelIndicator_sub _ _

/-- The example's total variation (section `#bars`): the jumps of `0, 2, 1, 3, 0, 2, 0` have
sizes `2, 1, 2, 3, 2, 2`, with sum `12`. -/
theorem exampleValues_jumps :
    (∑ i ∈ Finset.range 6, |exampleValues (i + 1) - exampleValues i|) = 12 := by
  norm_num [Finset.sum_range_succ, exampleValues_zero, exampleValues_one, exampleValues_two,
    exampleValues_three, exampleValues_four, exampleValues_five, exampleValues_six]

/-- The example's endpoint count at every level `t` (section `#bars`, figure `#step-levels`):
`P(t) = 4` for `0 ≤ t < 1`, `6` for `1 ≤ t < 2`, `2` for `2 ≤ t < 3`, and `0` for `t < 0` or
`t ≥ 3`. The values at the three exceptional levels `1, 2, 3` follow the left-closed
convention of fold-out `#exact`. -/
theorem perimeterCount_example (t : ℝ) :
    perimeterCount exampleValues 6 t =
      (Set.Ico 0 1).indicator (fun _ => (4 : ℝ)) t +
        (Set.Ico 1 2).indicator (fun _ => (6 : ℝ)) t +
          (Set.Ico 2 3).indicator (fun _ => (2 : ℝ)) t := by
  simp only [perimeterCount, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd,
    exampleValues_zero, exampleValues_one, exampleValues_two, exampleValues_three,
    exampleValues_four, exampleValues_five, exampleValues_six, levelIndicator,
    Set.indicator_apply, Set.mem_Iio, Set.mem_Ico]
  rcases lt_or_ge t 0 with h0 | h0
  · have h1 : t < 1 := by linarith
    have h2 : t < 2 := by linarith
    have h3 : t < 3 := by linarith
    norm_num [h0, h1, h2, h3, not_le.mpr h0, not_le.mpr h1, not_le.mpr h2]
  rcases lt_or_ge t 1 with h1 | h1
  · have h2 : t < 2 := by linarith
    have h3 : t < 3 := by linarith
    norm_num [h0, h1, h2, h3, not_lt.mpr h0, not_le.mpr h1, not_le.mpr h2]
  rcases lt_or_ge t 2 with h2 | h2
  · have h3 : t < 3 := by linarith
    norm_num [h0, h1, h2, h3, not_lt.mpr h0, not_lt.mpr h1, not_le.mpr h2]
  rcases lt_or_ge t 3 with h3 | h3
  · norm_num [h0, h1, h2, h3, not_lt.mpr h0, not_lt.mpr h1, not_lt.mpr h2]
  · norm_num [h0, h1, h2, h3, not_lt.mpr h0, not_lt.mpr h1, not_lt.mpr h2, not_lt.mpr h3]

/-- The example's integral of perimeters (section `#bars`): `∫ P(t) dt = 12`, which is
`4 + 6 + 2` by `perimeterCount_example` and the total variation by `exampleValues_jumps`. -/
theorem integral_perimeterCount_example : (∫ t, perimeterCount exampleValues 6 t) = 12 := by
  rw [integral_perimeterCount, exampleValues_jumps]

/-- The widget readout of figure `#step-levels` at level `0.5`: the accumulated integral
`∫₀^{1/2} P(t) dt = 2`, since `P = 4` on `[0, 1/2]`. -/
theorem widget_integral : (∫ t in (0 : ℝ)..(1 / 2), perimeterCount exampleValues 6 t) = 2 := by
  have h : Set.EqOn (fun t => perimeterCount exampleValues 6 t) (fun _ => (4 : ℝ))
      (Set.uIcc 0 (1 / 2)) := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have h1 : t < 1 := by linarith [ht.2]
    simp only [perimeterCount_example, Set.indicator_apply, Set.mem_Ico]
    norm_num [ht.1, h1, not_le.mpr h1, not_le.mpr (h1.trans one_lt_two)]
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const]
  norm_num

/-- The ramp substitution (section `#ramp`): for `j > 0`, every level-shift `u` and every
`g : ℝ → ℝ`, `∫ j g(j(u − t)) dt = ∫ g(s) ds`. This is the substitution `s = j(u − t)`; the
hypothesis `j > 0` makes the Jacobian factor `j · |j⁻¹|` equal to `1`. No integrability
hypothesis is used: the translation and scaling identities for Lebesgue integrals hold for
every `g` (for a non-integrable `g` both sides are `0` by convention). -/
theorem integral_ramp_substitution (g : ℝ → ℝ) {j : ℝ} (hj : 0 < j) (u : ℝ) :
    (∫ t, j * g (j * (u - t))) = ∫ s, g s := by
  have h1 : (∫ t, g (j * (u - t))) = ∫ t, g (j * u + -j * t) := by
    congr 1 with t
    rw [show j * (u - t) = j * u + -j * t by ring]
  have h2 : (∫ t, g (j * u + -j * t)) = |(-j)⁻¹| • ∫ s, g (j * u + s) :=
    Measure.integral_comp_mul_left (fun s => g (j * u + s)) (-j)
  have h3 : (∫ s, g (j * u + s)) = ∫ s, g s := integral_add_left_eq_self g (j * u)
  rw [integral_const_mul, h1, h2, h3, abs_inv, abs_neg, abs_of_pos hj, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hj.ne', one_mul]

/-- The smoothstep derivative is nonnegative (`F' ≥ 0` in section `#ramp`). -/
theorem smoothstepDeriv_nonneg (s : ℝ) : 0 ≤ smoothstepDeriv s := by
  unfold smoothstepDeriv
  by_cases h : s ∈ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem h]
    exact mul_nonneg (mul_nonneg (by norm_num) h.1) (by linarith [h.2])
  · rw [Set.indicator_of_notMem h]

/-- The smoothstep derivative has unit mass: `∫ F' = F(1) − F(0) = 1` for
`F(s) = 3s² − 2s³` (section `#ramp`). -/
theorem integral_smoothstepDeriv : (∫ s, smoothstepDeriv s) = 1 := by
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => 3 * s ^ 2 - 2 * s ^ 3) (6 * x * (1 - x)) x := by
    intro x _
    have h := ((hasDerivAt_pow 2 x).const_mul 3).sub ((hasDerivAt_pow 3 x).const_mul 2)
    convert h using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hint : IntervalIntegrable (fun x : ℝ => 6 * x * (1 - x)) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ => 6 * x * (1 - x)).intervalIntegrable 0 1
  unfold smoothstepDeriv
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  norm_num

/-- The ramp normalization of section `#ramp` for the smoothstep: for `j > 0` and every `u`,
`∫ j F'(j(u − t)) dt = 1`. -/
theorem integral_ramp_smoothstep {j : ℝ} (hj : 0 < j) (u : ℝ) :
    (∫ t, j * smoothstepDeriv (j * (u - t))) = 1 := by
  rw [integral_ramp_substitution _ hj, integral_smoothstepDeriv]

/-- The geometric sum of section `#limit`: `∑_{j ≥ 1} 2^{-j} = 1`, written with the index
shifted to start at `0`. -/
theorem tsum_half_pow_succ : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1)) = 1 := by
  simp_rw [pow_succ]
  rw [tsum_mul_right, tsum_geometric_two]
  norm_num

end RicciFlow.MeasureTheory.StepCoareaCount
