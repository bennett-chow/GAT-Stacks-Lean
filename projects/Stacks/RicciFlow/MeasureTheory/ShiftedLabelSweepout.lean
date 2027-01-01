/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-! # Moving labels in the latitude sweepout, and energy against area at a collapsed slice

Source: Geometric Measure Theory, Chapter 14 §1, "Sphere sweepouts and width",
page `/geometric-measure-theory/sphere-sweepouts.html`: the fold-out `#profile`
("What is the plot measuring?"), the figure `#moving-maximum`, the figure `#energy-ellipse`
and the fold-out `#rank-loss` ("How do the three readings compare at a collapsed slice?").
This file checks the explicit calculations there. It does not formalize sweepouts, widths
or Ricci flow.

## The latitude sweepout under round Ricci flow

Under round Ricci flow the unit three-sphere has metric factor `a = 1 - 4t` (`metricFactor`),
and all areas scale by `a`. The latitude two-sphere of normalized height `q ∈ [-1, 1]` has
area `4π a (1 - q²)`. We record areas in units of `4π`, so the latitude has area
`a (1 - q²)` (`latitudeArea`). With *fixed* labels the slice with label `s` has height
`q = s`. With *shifting* labels the slice with label `s` has height
`q = s + 2t(1 - s²)` (`height t s`).

We prove the following; each item names the range of `t` it needs (the page uses
`0 ≤ t ≤ 1/5`).
* the endpoints stay fixed, `q(-1) = -1` and `q(1) = 1`, for every `t` (`height_neg_one`,
  `height_one`);
* `dq/ds = 1 - 4ts` for every `t` (`hasDerivAt_height`), and `1 - 4ts ≥ 1/5` for
  `0 ≤ t ≤ 1/5` and `s ∈ [-1, 1]` (`one_fifth_le_deriv_height`);
* for `0 ≤ t ≤ 1/5`, `q` is strictly increasing on `[-1, 1]` and maps `[-1, 1]` bijectively
  onto itself (`strictMonoOn_height`, `bijOn_height`): every latitude sphere occurs exactly
  once;
* the label `s* = -4t / (1 + √(1 + 16t²))` (`maximizer`) is the label of the equator,
  `q(s*) = 0` (`height_maximizer`, for every real `t`), it lies in `[-1, 0]`
  (`maximizer_mem_Icc`, for `t ≥ 0`), and for `t ≠ 0` it equals the root
  `(1 - √(1 + 16t²)) / (4t)` of `2t s² - s - 2t = 0` (`maximizer_eq_root`);
* the area satisfies `a (1 - q(s)²) ≤ a` for `t ≤ 1/4` and every real `s`
  (`latitudeArea_le`), and for `0 ≤ t ≤ 1/5` and `s ∈ [-1, 1]` equality holds exactly at
  `s = s*` (`latitudeArea_eq_metricFactor_iff`);
* the fixed label `s = 0` reads `a (1 - 4t²)` (`latitudeArea_zero`), strictly less than the
  maximum `a` when `0 < t < 1/4` (`latitudeArea_zero_lt`). So for every `0 < t ≤ 1/5` the
  slice labelled zero has smaller area than the equator, and following that one label
  misses the maximum. The page's reading, not formalized here: in a general sweepout one
  needs estimates uniform over nearly maximal slices. The `#profile` fold-out compares
  areas within one family; it does not identify the maximum with the width, and nothing
  here compares time derivatives (the gap `a - a (1 - 4t²) = 4t² (1 - 4t)` has derivative
  `8t (1 - 6t)`, which changes sign at `t = 1/6`).

The figure `#moving-maximum` reads "Maximizer −0.193, Maximum 0.600, At zero 0.576". The
slider runs from `0` to `0.2` in 160 steps and starts at step 80; we take `t = 1/10`,
the time the figure prints ("Time 0.100"); the figure's script was not read. We prove
`-0.1926 < s* < -0.1925`, `a = 3/5`, the area at `s*` is `3/5`, and the area at label zero is
`0.576` (`moving_maximum_widget`).

## Energy and area densities after adding `ε² g₀`

Let `λ₁, λ₂` be the stretches (singular values) of the differential at a point of a slice,
and `ε > 0`. After adding `ε² g₀` to the pullback metric, the length factors are
`aᵢ = √(λᵢ² + ε²)` (`lengthFactor`). The page identifies the energy per unit round area in
the new conformal parameters with
`e = (λ₁² a₂ / a₁ + λ₂² a₁ / a₂) / 2` (`energyDensity`), and the area density is `λ₁ λ₂`.
We prove, for every real `λ₁, λ₂` and every `ε > 0` (the page takes `λᵢ ≥ 0`; the
algebra does not need it):
* `e - λ₁ λ₂ = (λ₁ a₂ - λ₂ a₁)² / (2 a₁ a₂)` (`energyDensity_sub_area`), hence
  `λ₁ λ₂ ≤ e` (`area_le_energyDensity`) with equality iff `λ₁ a₂ = λ₂ a₁`
  (`energyDensity_eq_area_iff`);
* `e ≤ a₁ a₂` (`energyDensity_le`), because each `λᵢ² ≤ aᵢ²`.

The figure `#energy-ellipse` at `λ = (2, 1)` and `ε = 1` (its slider starts at `ε = 1`)
reads "Energy 2.055, Area 2.000". We prove `e = 13√10 / 20` and `2.055 < e < 2.056`
(`energy_ellipse_widget`); the area density is `2 · 1 = 2`. At rank one, `λ = (2, 0)`, the
energy density is `2ε / √(4 + ε²)` (`energyDensity_rank_one`) and tends to `0` as `ε → 0⁺`
(`tendsto_energyDensity_rank_one`), although one stretch is still `2`.

Not proved here: anything about sweepouts, the widths `W_A` and `W_E`, their equality,
uniformization, or the Ricci flow argument that uses these calculations.
-/

namespace RicciFlow.MeasureTheory.ShiftedLabelSweepout

open Filter Topology

/-! ### The latitude sweepout with shifting labels -/

/-- The height `q = s + 2t(1 - s²)` of the latitude slice carrying label `s` at time `t`, for
the shifting labels of the figure `#moving-maximum`. With fixed labels the height would be
`s` itself. -/
noncomputable def height (t s : ℝ) : ℝ := s + 2 * t * (1 - s ^ 2)

/-- The metric factor `a = 1 - 4t`. On the page it is the factor of the round unit three-sphere
under Ricci flow, so that all areas at time `t` are `a` times the areas at time `0`; here it is
just this formula. It is positive for `t < 1/4`. -/
noncomputable def metricFactor (t : ℝ) : ℝ := 1 - 4 * t

/-- The formula `a (1 - q(s)²)` with `q = height t s`. The page reads it as the area of the slice
with label `s` at time `t`, in units of `4π`, since the latitude of height `q` has area
`4π a (1 - q²)`; that identification is not proved here. -/
noncomputable def latitudeArea (t s : ℝ) : ℝ := metricFactor t * (1 - height t s ^ 2)

/-- The label `s* = -4t / (1 + √(1 + 16t²))` of the equator `q = 0` (the copper point of the
figure `#moving-maximum`). This form also makes sense at `t = 0`, where `s* = 0`. -/
noncomputable def maximizer (t : ℝ) : ℝ := -4 * t / (1 + √(1 + 16 * t ^ 2))

/-- The endpoint label `s = -1` is the south pole `q = -1` at every time. -/
theorem height_neg_one (t : ℝ) : height t (-1) = -1 := by
  unfold height
  ring

/-- The endpoint label `s = 1` is the north pole `q = 1` at every time. -/
theorem height_one (t : ℝ) : height t 1 = 1 := by
  unfold height
  ring

/-- The derivative of the relabelling: `dq/ds = 1 - 4ts`. -/
theorem hasDerivAt_height (t s : ℝ) : HasDerivAt (height t) (1 - 4 * t * s) s := by
  have h₁ : HasDerivAt ((fun _ : ℝ => (1 : ℝ)) - fun x : ℝ => x ^ 2) (0 - 2 * s) s := by
    simpa using HasDerivAt.sub (hasDerivAt_const s (1 : ℝ)) (hasDerivAt_pow 2 s)
  have h := HasDerivAt.add (hasDerivAt_id' s) (HasDerivAt.const_mul (2 * t) h₁)
  convert h using 1
  · funext x
    simp only [height, Pi.add_apply, Pi.sub_apply]
  · ring

/-- For `0 ≤ t ≤ 1/5` and `s ∈ [-1, 1]` the relabelling has slope `1 - 4ts ≥ 1/5`: since
`t ≥ 0` and `s ≤ 1` we have `ts ≤ t ≤ 1/5`. -/
theorem one_fifth_le_deriv_height {t s : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ 1 / 5)
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) : 1 / 5 ≤ 1 - 4 * t * s := by
  have h := mul_le_mul_of_nonneg_left hs.2 ht₀
  linarith

/-- For `0 ≤ t ≤ 1/5` the relabelling is strictly increasing on `[-1, 1]`. The proof uses
`q(b) - q(a) = (b - a)(1 - 2t(a + b))` and `2t(a + b) ≤ 4t ≤ 4/5` for `a, b ≤ 1`. -/
theorem strictMonoOn_height {t : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ 1 / 5) :
    StrictMonoOn (height t) (Set.Icc (-1) 1) := by
  intro a ha b hb hab
  have key : height t b - height t a = (b - a) * (1 - 2 * t * (a + b)) := by
    unfold height
    ring
  have h1 : t * (a + b) ≤ t * 2 := mul_le_mul_of_nonneg_left (by linarith [ha.2, hb.2]) ht₀
  have h2 : 0 < (b - a) * (1 - 2 * t * (a + b)) := mul_pos (by linarith) (by linarith)
  linarith

/-- For `0 ≤ t ≤ 1/5` the relabelling maps `[-1, 1]` bijectively onto `[-1, 1]`: every
latitude sphere occurs exactly once in the relabelled family. Injectivity comes from
`strictMonoOn_height`; surjectivity from the intermediate value theorem and the fixed
endpoints `height_neg_one`, `height_one`. -/
theorem bijOn_height {t : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ 1 / 5) :
    Set.BijOn (height t) (Set.Icc (-1) 1) (Set.Icc (-1) 1) := by
  have hmono := strictMonoOn_height ht₀ ht
  have hcont : Continuous (height t) :=
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_height t s).continuousAt
  refine ⟨?_, hmono.injOn, ?_⟩
  · have h := hmono.monotoneOn.mapsTo_Icc
    rwa [height_neg_one, height_one] at h
  · have h := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hcont.continuousOn
    rwa [height_neg_one, height_one] at h

/-- The label `s*` carries the equator: `q(s*) = 0`, for every real `t`. With
`r = √(1 + 16t²)` the numerator of `q(s*)` is `2t(r² - 1 - 16t²) = 0`. -/
theorem height_maximizer (t : ℝ) : height t (maximizer t) = 0 := by
  simp only [height, maximizer]
  have hr0 : 0 ≤ √(1 + 16 * t ^ 2) := Real.sqrt_nonneg _
  have hr : √(1 + 16 * t ^ 2) ^ 2 = 1 + 16 * t ^ 2 := Real.sq_sqrt (by positivity)
  set r := √(1 + 16 * t ^ 2)
  have hD : 1 + r ≠ 0 := by positivity
  field_simp
  linear_combination 2 * t * hr

/-- For `t ≥ 0` the equator's label lies in `[-1, 0]`: the numerator `-4t` is `≤ 0`, and
`4t ≤ √(1 + 16t²) < 1 + √(1 + 16t²)`. -/
theorem maximizer_mem_Icc {t : ℝ} (ht₀ : 0 ≤ t) : maximizer t ∈ Set.Icc (-1) 0 := by
  have hr : 4 * t ≤ √(1 + 16 * t ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hpos : 0 < 1 + √(1 + 16 * t ^ 2) := by positivity
  unfold maximizer
  constructor
  · rw [le_div_iff₀ hpos]
    linarith
  · rw [div_le_iff₀ hpos]
    linarith

/-- For `t ≠ 0` the label of the equator is the root `(1 - √(1 + 16t²)) / (4t)` of
`2t s² - s - 2t = 0` (the equation `q(s) = 0`). The two forms agree because
`(1 - r)(1 + r) = 1 - r² = -16t²` for `r = √(1 + 16t²)`. -/
theorem maximizer_eq_root {t : ℝ} (ht : t ≠ 0) :
    maximizer t = (1 - √(1 + 16 * t ^ 2)) / (4 * t) := by
  have hr : √(1 + 16 * t ^ 2) ^ 2 = 1 + 16 * t ^ 2 := Real.sq_sqrt (by positivity)
  have hD : 1 + √(1 + 16 * t ^ 2) ≠ 0 := by positivity
  unfold maximizer
  rw [div_eq_div_iff hD (mul_ne_zero four_ne_zero ht)]
  linear_combination hr

/-- For `t ≤ 1/4` (so that `a ≥ 0`) every slice has area at most `a` (units of `4π`):
`a (1 - q²) ≤ a` because `a q² ≥ 0`. -/
theorem latitudeArea_le {t : ℝ} (ht : t ≤ 1 / 4) (s : ℝ) :
    latitudeArea t s ≤ metricFactor t := by
  have ha : 0 ≤ metricFactor t := by
    unfold metricFactor
    linarith
  have h := mul_nonneg ha (sq_nonneg (height t s))
  unfold latitudeArea
  nlinarith

/-- For `0 ≤ t ≤ 1/5` and `s ∈ [-1, 1]`, the slice with label `s` has the maximal area `a`
exactly when `s = s*`. Here `a > 0` forces `q(s) = 0`, and `q` is injective on `[-1, 1]`
(`strictMonoOn_height`) with `q(s*) = 0` and `s* ∈ [-1, 0]`. -/
theorem latitudeArea_eq_metricFactor_iff {t s : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ 1 / 5)
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    latitudeArea t s = metricFactor t ↔ s = maximizer t := by
  constructor
  · intro h
    have ha : 0 < metricFactor t := by
      unfold metricFactor
      linarith
    have h0 : metricFactor t * height t s ^ 2 = 0 := by
      unfold latitudeArea at h
      linear_combination -h
    have hq : height t s = 0 := by
      rcases mul_eq_zero.1 h0 with h1 | h1
      · exact absurd h1 ha.ne'
      · exact (pow_eq_zero_iff two_ne_zero).1 h1
    have hm := maximizer_mem_Icc ht₀
    exact (strictMonoOn_height ht₀ ht).injOn hs ⟨hm.1, hm.2.trans zero_le_one⟩
      (hq.trans (height_maximizer t).symm)
  · rintro rfl
    unfold latitudeArea
    rw [height_maximizer]
    ring

/-- The fixed label `s = 0` (height `q = 2t`) reads the area `a (1 - 4t²)`, in units of `4π`. -/
theorem latitudeArea_zero (t : ℝ) :
    latitudeArea t 0 = metricFactor t * (1 - 4 * t ^ 2) := by
  simp only [latitudeArea, height]
  ring

/-- For `0 < t < 1/4` the fixed label `s = 0` reads strictly less than the maximum `a`:
`a (1 - 4t²) < a` since `a > 0` and `4t² > 0`. -/
theorem latitudeArea_zero_lt {t : ℝ} (ht₀ : 0 < t) (ht : t < 1 / 4) :
    latitudeArea t 0 < metricFactor t := by
  rw [latitudeArea_zero]
  unfold metricFactor
  have ha : 0 < 1 - 4 * t := by linarith
  have h := mul_pos ha (by positivity : (0 : ℝ) < 4 * t ^ 2)
  nlinarith

/-- The readouts of the figure `#moving-maximum` at `t = 1/10`: the maximizing label
`s* ≈ -0.193` (proved: `-0.1926 < s* < -0.1925`), the metric factor `a = 3/5`, the maximum
area `3/5` at `s*`, and the area `0.576 = (3/5)(24/25)` at label zero, in units of `4π`.
The value `t = 1/10` is the time the figure prints. -/
theorem moving_maximum_widget :
    (-0.1926 : ℝ) < maximizer (1 / 10) ∧ maximizer (1 / 10) < -0.1925 ∧
      metricFactor (1 / 10) = 3 / 5 ∧ latitudeArea (1 / 10) (maximizer (1 / 10)) = 3 / 5 ∧
      latitudeArea (1 / 10) 0 = 0.576 := by
  have hlo : (1.077 : ℝ) < √(1 + 16 * (1 / 10 : ℝ) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : √(1 + 16 * (1 / 10 : ℝ) ^ 2) < 1.0771 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpos : 0 < 1 + √(1 + 16 * (1 / 10 : ℝ) ^ 2) := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold maximizer
    rw [lt_div_iff₀ hpos]
    linarith
  · unfold maximizer
    rw [div_lt_iff₀ hpos]
    linarith
  · unfold metricFactor
    norm_num
  · unfold latitudeArea
    rw [height_maximizer]
    unfold metricFactor
    norm_num
  · rw [latitudeArea_zero]
    unfold metricFactor
    norm_num

/-! ### Energy against area after adding `ε² g₀` -/

/-- The length factor `√(λ² + ε²)` of a direction with stretch `λ` in the perturbed metric
`f*g + ε² g₀`. It is positive when `ε > 0`. -/
noncomputable def lengthFactor (l ε : ℝ) : ℝ := √(l ^ 2 + ε ^ 2)

/-- The page's formula for the energy per unit round area after the conformal
reparametrization for `f*g + ε² g₀` (taken here as the definition): with
`aᵢ = lengthFactor λᵢ ε`, `e = (λ₁² a₂ / a₁ + λ₂² a₁ / a₂) / 2`. -/
noncomputable def energyDensity (l₁ l₂ ε : ℝ) : ℝ :=
  (l₁ ^ 2 * lengthFactor l₂ ε / lengthFactor l₁ ε +
    l₂ ^ 2 * lengthFactor l₁ ε / lengthFactor l₂ ε) / 2

/-- For `ε > 0` the length factor `√(λ² + ε²)` is positive. -/
lemma lengthFactor_pos (l : ℝ) {ε : ℝ} (hε : 0 < ε) : 0 < lengthFactor l ε :=
  Real.sqrt_pos.2 (by positivity)

/-- The square of the length factor is `λ² + ε²`. -/
lemma lengthFactor_sq (l ε : ℝ) : lengthFactor l ε ^ 2 = l ^ 2 + ε ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The excess of energy density over area density at a point, for `ε > 0`:
`e - λ₁ λ₂ = (λ₁ a₂ - λ₂ a₁)² / (2 a₁ a₂)`. Only `a₁, a₂ ≠ 0` (from `ε > 0`) is used. -/
theorem energyDensity_sub_area (l₁ l₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    energyDensity l₁ l₂ ε - l₁ * l₂ =
      (l₁ * lengthFactor l₂ ε - l₂ * lengthFactor l₁ ε) ^ 2 /
        (2 * lengthFactor l₁ ε * lengthFactor l₂ ε) := by
  have h₁ := (lengthFactor_pos l₁ hε).ne'
  have h₂ := (lengthFactor_pos l₂ hε).ne'
  unfold energyDensity
  field_simp
  ring

/-- Energy density dominates area density, `λ₁ λ₂ ≤ e`, for `ε > 0`: the excess in
`energyDensity_sub_area` is a square over the positive number `2 a₁ a₂`. -/
theorem area_le_energyDensity (l₁ l₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    l₁ * l₂ ≤ energyDensity l₁ l₂ ε := by
  have hden := mul_pos (mul_pos two_pos (lengthFactor_pos l₁ hε)) (lengthFactor_pos l₂ hε)
  have h := energyDensity_sub_area l₁ l₂ hε
  have h' := div_nonneg (sq_nonneg (l₁ * lengthFactor l₂ ε - l₂ * lengthFactor l₁ ε)) hden.le
  linarith

/-- For `ε > 0`, energy density equals area density exactly when `λ₁ a₂ = λ₂ a₁`. -/
theorem energyDensity_eq_area_iff (l₁ l₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    energyDensity l₁ l₂ ε = l₁ * l₂ ↔
      l₁ * lengthFactor l₂ ε = l₂ * lengthFactor l₁ ε := by
  have hden := mul_pos (mul_pos two_pos (lengthFactor_pos l₁ hε)) (lengthFactor_pos l₂ hε)
  rw [← sub_eq_zero, energyDensity_sub_area l₁ l₂ hε, div_eq_zero_iff, or_iff_left hden.ne',
    pow_eq_zero_iff two_ne_zero, sub_eq_zero]

/-- For `ε > 0` the energy density is at most the perturbed area density `a₁ a₂`: since
`λᵢ² ≤ λᵢ² + ε² = aᵢ²`, each term `λ₁² a₂ / a₁` and `λ₂² a₁ / a₂` is at most `a₁ a₂`. -/
theorem energyDensity_le (l₁ l₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    energyDensity l₁ l₂ ε ≤ lengthFactor l₁ ε * lengthFactor l₂ ε := by
  have ha₁ := lengthFactor_pos l₁ hε
  have ha₂ := lengthFactor_pos l₂ hε
  have hs₁ := lengthFactor_sq l₁ ε
  have hs₂ := lengthFactor_sq l₂ ε
  have h₁ : l₁ ^ 2 * lengthFactor l₂ ε / lengthFactor l₁ ε ≤
      lengthFactor l₁ ε * lengthFactor l₂ ε := by
    rw [div_le_iff₀ ha₁]
    have e : lengthFactor l₁ ε * lengthFactor l₂ ε * lengthFactor l₁ ε =
        (l₁ ^ 2 + ε ^ 2) * lengthFactor l₂ ε := by
      rw [← hs₁]
      ring
    rw [e]
    nlinarith [mul_nonneg (sq_nonneg ε) ha₂.le]
  have h₂ : l₂ ^ 2 * lengthFactor l₁ ε / lengthFactor l₂ ε ≤
      lengthFactor l₁ ε * lengthFactor l₂ ε := by
    rw [div_le_iff₀ ha₂]
    have e : lengthFactor l₁ ε * lengthFactor l₂ ε * lengthFactor l₂ ε =
        (l₂ ^ 2 + ε ^ 2) * lengthFactor l₁ ε := by
      rw [← hs₂]
      ring
    rw [e]
    nlinarith [mul_nonneg (sq_nonneg ε) ha₁.le]
  unfold energyDensity
  linarith

/-- The readouts of the figure `#energy-ellipse` at stretches `(2, 1)` and `ε = 1`: here
`a₁ = √5`, `a₂ = √2`, and `e = (4√(2/5) + √(5/2)) / 2 = 13√10 / 20 ≈ 2.0555` (proved:
`2.055 < e < 2.056`), against the area density `2 · 1 = 2`. -/
theorem energy_ellipse_widget :
    energyDensity 2 1 1 = 13 * √10 / 20 ∧ (2.055 : ℝ) < energyDensity 2 1 1 ∧
      energyDensity 2 1 1 < 2.056 := by
  have h5 : lengthFactor 2 1 = √5 := by
    unfold lengthFactor
    norm_num
  have h2 : lengthFactor 1 1 = √2 := by
    unfold lengthFactor
    norm_num
  have h10 : √10 = √2 * √5 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have s2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have p2 : 0 < √2 := by positivity
  have p5 : 0 < √5 := by positivity
  have he : energyDensity 2 1 1 = 13 * √10 / 20 := by
    unfold energyDensity
    rw [h5, h2, h10, div_add_div _ _ p5.ne' p2.ne', div_div,
      div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination (-50) * s2 + (20 - 26 * √2 ^ 2) * s5
  have hlo : (3.162 : ℝ) < √10 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : √10 < 3.163 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨he, ?_, ?_⟩ <;> rw [he] <;> linarith

/-- At rank one, stretches `(2, 0)`, the energy density is `2ε / √(4 + ε²)` for `ε > 0`. -/
theorem energyDensity_rank_one {ε : ℝ} (hε : 0 < ε) :
    energyDensity 2 0 ε = 2 * ε / √(4 + ε ^ 2) := by
  have h0 : lengthFactor 0 ε = ε := by
    unfold lengthFactor
    rw [show (0 : ℝ) ^ 2 + ε ^ 2 = ε ^ 2 by ring]
    exact Real.sqrt_sq hε.le
  have h4 : lengthFactor 2 ε = √(4 + ε ^ 2) := by
    unfold lengthFactor
    norm_num
  unfold energyDensity
  rw [h0, h4]
  ring

/-- At rank one, stretches `(2, 0)`, the energy density tends to `0` as `ε → 0⁺`, although
one stretch is still `2`: the limit `2ε / √(4 + ε²) → 0`. -/
theorem tendsto_energyDensity_rank_one :
    Tendsto (fun ε : ℝ => energyDensity 2 0 ε) (𝓝[>] 0) (𝓝 0) := by
  have hc : Tendsto (fun ε : ℝ => 2 * ε / √(4 + ε ^ 2)) (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt (fun ε : ℝ => 2 * ε / √(4 + ε ^ 2)) 0 := by
      fun_prop (disch := positivity)
    simpa using h.tendsto
  refine Tendsto.congr' ?_ (hc.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (energyDensity_rank_one hε).symm

end RicciFlow.MeasureTheory.ShiftedLabelSweepout
