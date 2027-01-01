/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Every slope at the origin, yet no derivative

This file checks the explicit calculations around Rademacher's theorem on the page
`/geometric-measure-theory/slopes.html` (section `#obstacle`, fold-out `#bound`, section `#move`
with its figure `#two-steps`, paragraph `#error`, fold-out `#zero`). Rademacher's theorem itself
is Mathlib's `LipschitzWith.ae_differentiableAt` and is not restated here.

The example is the function `cubic (x, y) = x³ / (x² + y²)` on `ℝ × ℝ`. At the origin the
denominator vanishes and Lean's convention `a / 0 = 0` gives `cubic 0 = 0`, the page's value.

* Slopes (`#obstacle`). `cubic (t • v) = t * cubic v` for all real `t` and all `v`, so the
  derivative along every line through the origin exists (a two-sided limit) and equals
  `cubic v`. Since `cubic (1, 0) = 1`, `cubic (0, 1) = 0` and `cubic (1, 1) = 1 / 2`, the map
  `v ↦ cubic v` is not additive, and `cubic` has no Fréchet derivative at `0`.
* Bounds (`#bound`). `|cubic p| ≤ |p.1|` everywhere. Off the origin, with `r² = x² + y²`, the
  partial derivatives are `f_x = 3x²/r² − 2x⁴/r⁴` and `f_y = −2x³y/r⁴`; the expressions on the
  right satisfy `|f_x| ≤ 5` and `|f_y| ≤ 2` for all real `x, y`. The page's Lipschitz bound six
  (integration along segments) is not proved here.
* Moving base (section `#move`, figure `#two-steps`). For `t ≠ 0`,
  `(cubic (t, s t) − cubic (t, 0)) / t = 1 / (1 + s²) − 1`, which is `−1/2` at `s = 1` for every
  `t`, while the same quotient based at the origin is `0`. For the smooth comparison function
  `g (x, y) = x + x y` the moving-base quotient is `s t`, which tends to `0`.
* Moving box (paragraph `#error`). The unit square and its translate by `t • (1/2, 1/4)` overlap
  in area `(1 − t/2)(1 − t/4)` for `0 ≤ t ≤ 2`, so their symmetric difference has area
  `2 (1 − (1 − t/2)(1 − t/4))`, which tends to `0` as `t → 0`. At `t = 1` these are `0.375`
  and `1.25`, the widget's readings.
* Cube and ball (`#zero`). For `r ≠ 0`, `ω (√m r)^m / (2r)^m = ω m^{m/2} / 2^m`: the ratio does
  not depend on `r`. That the cube of side `2r` lies in the ball of radius `√m r` is not proved
  here.
-/

namespace RicciFlow.Analysis.ConeCubicObstacle

open Filter Topology

/-- The page's example `f (x, y) = x³ / (x² + y²)`. At the origin the denominator is zero and
Lean's convention `a / 0 = 0` gives the value `0`, as on the page. -/
noncomputable def cubic (p : ℝ × ℝ) : ℝ := p.1 ^ 3 / (p.1 ^ 2 + p.2 ^ 2)

/-- The page's smooth comparison function `g (x, y) = x + x y`. -/
def smoothCompare (p : ℝ × ℝ) : ℝ := p.1 + p.1 * p.2

/-- The translation vector `t • (1/2, 1/4)` of the moving square in the widget of `#moving-box`.
-/
noncomputable def boxShift (t : ℝ) : ℝ × ℝ := t • ((1 : ℝ) / 2, (1 : ℝ) / 4)

/-- The fixed unit square `[0, 1] × [0, 1]` of the widget in `#moving-box`. -/
def unitSquare : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1

/-- Homogeneity of degree one: `f (t v) = t f (v)` for every real `t` and every `v`, including
`t = 0` and `v = 0` (where both sides are `0`). -/
theorem cubic_smul :
    ∀ (t : ℝ) (v : ℝ × ℝ), cubic (t • v) = t * cubic v := by
  intro t v
  obtain ⟨x, y⟩ := v
  simp only [Prod.smul_mk, smul_eq_mul, cubic]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · have h2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    rw [show (t * x) ^ 3 = t ^ 2 * (t * x ^ 3) by ring,
      show (t * x) ^ 2 + (t * y) ^ 2 = t ^ 2 * (x ^ 2 + y ^ 2) by ring,
      mul_div_mul_left _ _ h2, mul_div_assoc]

/-- Every directional derivative of `f` at the origin exists, as a two-sided limit, and the
derivative along `v` is `f v`: by `cubic_smul` the function `t ↦ f (t v)` is the linear
function `t ↦ t f (v)`. -/
theorem hasLineDerivAt_cubic :
    ∀ (v : ℝ × ℝ), HasLineDerivAt ℝ cubic (cubic v) 0 v := by
  intro v
  have h : (fun t : ℝ => cubic (0 + t • v)) = fun t => t * cubic v := by
    funext t
    rw [zero_add, cubic_smul]
  unfold HasLineDerivAt
  rw [h]
  simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (cubic v)

/-- The three values used on the page: `f (1, 0) = 1`, `f (0, 1) = 0` and `f (1, 1) = 1/2`. -/
theorem cubic_values :
    cubic (1, 0) = 1 ∧ cubic (0, 1) = 0 ∧ cubic (1, 1) = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [cubic]

/-- `f` has no (Fréchet) derivative at the origin. A derivative `A` would give the line
derivative `A v` along each `v`, which equals `f v` by `hasLineDerivAt_cubic`; then
`A (1, 1) = A (1, 0) + A (0, 1) = 1 + 0`, while `f (1, 1) = 1/2`. -/
theorem not_differentiableAt_cubic :
    ¬ DifferentiableAt ℝ cubic 0 := by
  intro h
  have key : ∀ v, fderiv ℝ cubic 0 v = cubic v := fun v =>
    (h.hasFDerivAt.hasLineDerivAt v).unique (hasLineDerivAt_cubic v)
  have hsum : ((1 : ℝ), (1 : ℝ)) = ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by simp
  have hadd := (fderiv ℝ cubic 0).map_add ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
  rw [← hsum, key, key, key] at hadd
  obtain ⟨h1, h2, h3⟩ := cubic_values
  rw [h1, h2, h3] at hadd
  norm_num at hadd

/-- `|f (x, y)| ≤ |x|` everywhere (the page's bound used at the origin): off the origin
`|x|³ = |x| x² ≤ |x| (x² + y²)`, and at the origin both sides are `0`. -/
theorem abs_cubic_le :
    ∀ p : ℝ × ℝ, |cubic p| ≤ |p.1| := by
  rintro ⟨x, y⟩
  simp only [cubic]
  rcases eq_or_ne (x ^ 2 + y ^ 2) 0 with h | h
  · rw [h, div_zero, abs_zero]
    exact abs_nonneg _
  · have hD : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    rw [abs_div, abs_of_pos hD, div_le_iff₀ hD, abs_pow,
      show |x| ^ 3 = |x| * |x| ^ 2 by ring, sq_abs]
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg y]) (abs_nonneg x)

/-- The partial derivative in `x` off the origin: with `r² = x² + y² ≠ 0`,
`f_x = 3x²/r² − 2x⁴/r⁴` (quotient rule). -/
theorem hasDerivAt_cubic_fst :
    ∀ x y : ℝ, x ^ 2 + y ^ 2 ≠ 0 → HasDerivAt (fun u => cubic (u, y)) (3 * x ^ 2 / (x ^ 2 + y ^ 2)
    - 2 * x ^ 4 / (x ^ 2 + y ^ 2) ^ 2) x := by
  intro x y h
  change HasDerivAt (fun u => u ^ 3 / (u ^ 2 + y ^ 2)) _ x
  have h1 : HasDerivAt (fun u : ℝ => u ^ 3) (3 * x ^ 2) x := by
    simpa using hasDerivAt_pow 3 x
  have h2 : HasDerivAt (fun u : ℝ => u ^ 2 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
  convert h1.div h2 h using 1
  field_simp

/-- The partial derivative in `y` off the origin: with `r² = x² + y² ≠ 0`,
`f_y = −2x³y/r⁴` (quotient rule with constant numerator). -/
theorem hasDerivAt_cubic_snd :
    ∀ x y : ℝ, x ^ 2 + y ^ 2 ≠ 0 → HasDerivAt (fun u => cubic (x, u)) (-(2 * x ^ 3 * y) / (x ^ 2
    + y ^ 2) ^ 2) y := by
  intro x y h
  change HasDerivAt (fun u => x ^ 3 / (x ^ 2 + u ^ 2)) _ y
  have h1 : HasDerivAt (fun _ : ℝ => x ^ 3) 0 y := hasDerivAt_const y _
  have h2 : HasDerivAt (fun u : ℝ => x ^ 2 + u ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)
  convert h1.div h2 h using 1
  ring

/-- The page's bound `|f_x| ≤ 5`, for the expression `3x²/r² − 2x⁴/r⁴` with `r² = x² + y²`.
It holds for all real `x, y` (at the origin the expression is `0` by the convention `a / 0 = 0`).
With `a = x²/r² ∈ [0, 1]` the expression is `3a − 2a²`. -/
theorem abs_partial_fst_le :
    ∀ x y : ℝ, |3 * x ^ 2 / (x ^ 2 + y ^ 2) - 2 * x ^ 4 / (x ^ 2 + y ^ 2) ^ 2| ≤ 5 := by
  intro x y
  have e : 3 * x ^ 2 / (x ^ 2 + y ^ 2) - 2 * x ^ 4 / (x ^ 2 + y ^ 2) ^ 2
      = 3 * (x ^ 2 / (x ^ 2 + y ^ 2)) - 2 * (x ^ 2 / (x ^ 2 + y ^ 2)) ^ 2 := by
    rw [div_pow]
    ring
  have h0 : 0 ≤ x ^ 2 / (x ^ 2 + y ^ 2) := by positivity
  have h1 : x ^ 2 / (x ^ 2 + y ^ 2) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [sq_nonneg y]) (by positivity)
  rw [e]
  generalize x ^ 2 / (x ^ 2 + y ^ 2) = a at h0 h1 ⊢
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]

/-- The page's bound `|f_y| ≤ 2`, for the expression `−2x³y/r⁴` with `r² = x² + y²`, for all
real `x, y`. Off the origin it follows from `2|x³y| ≤ x²(x² + y²) ≤ r⁴`. -/
theorem abs_partial_snd_le :
    ∀ x y : ℝ, |-(2 * x ^ 3 * y) / (x ^ 2 + y ^ 2) ^ 2| ≤ 2 := by
  intro x y
  rcases eq_or_ne (x ^ 2 + y ^ 2) 0 with h | h
  · rw [h]
    norm_num
  · have hD : 0 < (x ^ 2 + y ^ 2) ^ 2 :=
      pow_pos (lt_of_le_of_ne (by positivity) (Ne.symm h)) 2
    rw [abs_div, abs_of_pos hD, div_le_iff₀ hD, abs_le]
    constructor <;> nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (x - y)),
      mul_nonneg (sq_nonneg x) (sq_nonneg (x + y)),
      mul_nonneg (sq_nonneg y) (add_nonneg (sq_nonneg x) (sq_nonneg y)), sq_nonneg x,
      sq_nonneg y]

/-- The moving-base quotient of section `#move`: for `t ≠ 0` and every `s`,
`(f (t, s t) − f (t, 0)) / t = 1 / (1 + s²) − 1`, independent of `t`. Here
`f (t, s t) = t / (1 + s²)` and `f (t, 0) = t`. -/
theorem movingBase_quotient :
    ∀ t s : ℝ, t ≠ 0 → (cubic (t, s * t) - cubic (t, 0)) / t = 1 / (1 + s ^ 2) - 1 := by
  intro t s ht
  have ht2 : 0 < t ^ 2 := lt_of_le_of_ne (sq_nonneg t) (Ne.symm (pow_ne_zero 2 ht))
  have hs : (0 : ℝ) < 1 + s ^ 2 := by positivity
  have e1 : cubic (t, s * t) = t / (1 + s ^ 2) := by
    simp only [cubic]
    rw [div_eq_div_iff (by positivity) hs.ne']
    ring
  have e2 : cubic (t, 0) = t := by
    simp only [cubic]
    rw [div_eq_iff (by simp [ht])]
    ring
  rw [e1, e2]
  field_simp

/-- At `s = 1` the moving-base quotient is `−1/2` for every `t ≠ 0`: it does not tend to the
value `0` obtained from the origin. -/
theorem movingBase_quotient_one :
    ∀ t : ℝ, t ≠ 0 → (cubic (t, t) - cubic (t, 0)) / t = -1 / 2 := by
  intro t ht
  have h := movingBase_quotient t 1 ht
  rw [one_mul] at h
  rw [h]
  norm_num

/-- The vertical quotient based at the origin vanishes: `f (0, y) = 0` for every `y`. This holds
for every `t` (for `t = 0` by the convention `a / 0 = 0`). -/
theorem originBase_quotient :
    ∀ t s : ℝ, (cubic (0, s * t) - cubic (0, 0)) / t = 0 := by
  intro t s
  simp [cubic]

/-- For the smooth comparison `g (x, y) = x + x y`, the moving-base quotient is `s t` for
`t ≠ 0`. -/
theorem smoothCompare_movingBase_quotient :
    ∀ t s : ℝ, t ≠ 0 → (smoothCompare (t, s * t) - smoothCompare (t, 0)) / t = s * t := by
  intro t s ht
  simp only [smoothCompare]
  rw [div_eq_iff ht]
  ring

/-- For the smooth comparison `g (x, y) = x + x y`, the moving-base quotient tends to `0` as
`t → 0` with `t ≠ 0`, unlike the constant `1/(1 + s²) − 1` of `movingBase_quotient`. -/
theorem tendsto_smoothCompare_movingBase :
    ∀ s : ℝ, Filter.Tendsto (fun t => (smoothCompare (t, s * t) - smoothCompare (t, 0)) / t)
    (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  intro s
  have h : Tendsto (fun t : ℝ => s * t) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous fun t : ℝ => s * t := continuous_const.mul continuous_id
    have := (hc.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    simpa using this
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (smoothCompare_movingBase_quotient t s ht).symm

/-- The translate of the unit square by `t • (1/2, 1/4)` is the box
`[t/2, 1 + t/2] × [t/4, 1 + t/4]`. -/
theorem translate_unitSquare :
    ∀ t : ℝ, (fun p => p + boxShift t) '' unitSquare = Set.Icc (t / 2) (1 + t / 2) ×ˢ Set.Icc (t
    / 4) (1 + t / 4) := by
  intro t
  ext ⟨a, b⟩
  simp only [Set.mem_image, unitSquare, boxShift, Set.mem_prod, Set.mem_Icc, Prod.exists,
    Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨x, y, ⟨⟨hx0, hx1⟩, hy0, hy1⟩, rfl, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨ha0, ha1⟩, hb0, hb1⟩
    exact ⟨a - t * (1 / 2), b - t * (1 / 4),
      ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by ring, by ring⟩

/-- The overlap of the moving box (`#error`): for `0 ≤ t ≤ 2` the unit square and its translate
by `t • (1/2, 1/4)` meet in `[t/2, 1] × [t/4, 1]`, of area `(1 − t/2)(1 − t/4)`. The page uses
`0 ≤ t ≤ 1`; at `t = 1` the area is `0.375`. -/
theorem volume_unitSquare_inter_translate :
    ∀ t : ℝ, 0 ≤ t → t ≤ 2 → MeasureTheory.volume (unitSquare ∩ (fun p => p + boxShift t) ''
    unitSquare) = ENNReal.ofReal ((1 - t / 2) * (1 - t / 4)) := by
  intro t ht0 ht2
  rw [translate_unitSquare, unitSquare, Set.prod_inter_prod, Set.Icc_inter_Icc,
    Set.Icc_inter_Icc, sup_of_le_right (by linarith : (0 : ℝ) ≤ t / 2),
    inf_of_le_left (by linarith : (1 : ℝ) ≤ 1 + t / 2),
    sup_of_le_right (by linarith : (0 : ℝ) ≤ t / 4),
    inf_of_le_left (by linarith : (1 : ℝ) ≤ 1 + t / 4),
    MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Icc,
    Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]

/-- The two strips of `#error`: for `0 ≤ t ≤ 2` the symmetric difference of the unit square and
its translate by `t • (1/2, 1/4)` has area `2 (1 − (1 − t/2)(1 − t/4))`, since each square has
area one and the overlap is `volume_unitSquare_inter_translate`. At `t = 1` this is `1.25`. -/
theorem volume_unitSquare_symmDiff_translate :
    ∀ t : ℝ, 0 ≤ t → t ≤ 2 → MeasureTheory.volume (symmDiff unitSquare ((fun p => p + boxShift t)
    '' unitSquare)) = ENNReal.ofReal (2 * (1 - (1 - t / 2) * (1 - t / 4))) := by
  intro t ht0 ht2
  have hI := volume_unitSquare_inter_translate t ht0 ht2
  rw [translate_unitSquare] at hI ⊢
  have hBm : MeasurableSet (Set.Icc (t / 2) (1 + t / 2) ×ˢ Set.Icc (t / 4) (1 + t / 4)) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hAm : MeasurableSet unitSquare := measurableSet_Icc.prod measurableSet_Icc
  have hA : MeasureTheory.volume unitSquare = 1 := by
    rw [unitSquare, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      Real.volume_Icc]
    norm_num
  have hB : MeasureTheory.volume (Set.Icc (t / 2) (1 + t / 2) ×ˢ Set.Icc (t / 4) (1 + t / 4))
      = 1 := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Icc,
      Real.volume_Icc]
    norm_num
  have hc : ENNReal.ofReal ((1 - t / 2) * (1 - t / 4)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1 := MeasureTheory.measure_sdiff_add_inter (μ := MeasureTheory.volume) unitSquare hBm
  rw [hI, hA] at h1
  have h2 := MeasureTheory.measure_sdiff_add_inter (μ := MeasureTheory.volume)
    (Set.Icc (t / 2) (1 + t / 2) ×ˢ Set.Icc (t / 4) (1 + t / 4)) hAm
  rw [Set.inter_comm, hI, hB] at h2
  have hov : 0 ≤ 1 - (1 - t / 2) * (1 - t / 4) := by nlinarith
  rw [MeasureTheory.measure_symmDiff_eq hAm.nullMeasurableSet hBm.nullMeasurableSet,
    ENNReal.eq_sub_of_add_eq hc h1, ENNReal.eq_sub_of_add_eq hc h2, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (by nlinarith), ← ENNReal.ofReal_add hov hov, ← two_mul]

/-- The strip area `2 (1 − (1 − t/2)(1 − t/4))` tends to `0` as `t → 0`. -/
theorem tendsto_strip_area :
    Filter.Tendsto (fun t : ℝ => 2 * (1 - (1 - t / 2) * (1 - t / 4))) (nhds 0) (nhds 0) := by
  have hc : Continuous (fun t : ℝ => 2 * (1 - (1 - t / 2) * (1 - t / 4))) := by fun_prop
  convert hc.tendsto 0 using 2
  norm_num

/-- The volume ratio of `#zero`: for `r ≠ 0` and every constant `ω` (the page's `ω_m`, the
volume of the unit ball), `ω (√m r)^m / (2r)^m = ω m^{m/2} / 2^m`, which does not depend on
`r`. Here `m^{m/2}` is the real power `Real.rpow`. -/
theorem cube_ball_ratio :
    ∀ (m : ℕ) (ω r : ℝ), r ≠ 0 → ω * (Real.sqrt m * r) ^ m / (2 * r) ^ m = ω * (m : ℝ) ^ ((m :
    ℝ) / 2) / 2 ^ m := by
  intro m ω r hr
  have hs : Real.sqrt m ^ m = (m : ℝ) ^ ((m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
    congr 1
    ring
  rw [mul_pow, mul_pow, hs, ← mul_assoc, mul_div_mul_right _ _ (pow_ne_zero m hr)]

end RicciFlow.Analysis.ConeCubicObstacle
