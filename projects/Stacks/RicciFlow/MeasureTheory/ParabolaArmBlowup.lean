/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Blowing up the parabola `y = x²` at its vertex

This file checks the explicit calculation shared by two pages of Geometric Measure Theory:
"Tangent varifolds and cones" (`/geometric-measure-theory/tangent-cones.html`, Chapter 10, §6:
the section `#bend`, the figure `#bent-arm` and the fold-out `#arc`) and the fold-out `#ratios`
with the figure `#two-directions` of `/geometric-measure-theory/whole-tangent.html`.

**Magnification.** Magnifying the parabola `y = x²` by the factor `1/r` about the origin
(`X = x/r`, `Y = y/r`) gives the curve `Y = r X²`. The point `(X, r X²)` lies in the closed unit
disk exactly when `|X| ≤ a(r)`, where `a(r) = √(2 / (1 + √(1 + 4r²)))` (`endpoint`, `inside_iff`).
So `a(r)` is the abscissa of the right endpoint on the unit circle: `a² + r² a⁴ = 1`
(`endpoint_on_circle`), `0 < a(r) ≤ 1` (`endpoint_pos_le_one`) and `a(r) → 1` as `r ↓ 0`
(`tendsto_endpoint`). The page "Tangent varifolds and cones" calls this abscissa `a`; the page
"A full tangent plane at every support point" (`whole-tangent.html`) calls it `b`.

**Length of the arm.** The page's arc length of `Y = r X²` over `0 ≤ X ≤ a(r)` is the integral
`L(r) = ∫₀^{a(r)} √(1 + 4r²X²) dX` (`armLength`) of the speed `√(1 + Y'²)` with `Y' = 2rX`; this
file takes the integral as the definition and does not prove that it is the arc length.
* For `r ≠ 0` the function `X/2 · √(1 + 4r²X²) + arsinh(2rX)/(4r)` (`armPrimitive`) has derivative
  `√(1 + 4r²X²)` (`hasDerivAt_armPrimitive`), so
  `L(r) = a/2 · √(1 + 4r²a²) + arsinh(2ra)/(4r)` with `a = a(r)` (`armLength_eq`).
* For every `r`, `a(r) ≤ L(r) ≤ a(r) √(1 + 4r² a(r)²)`, since the integrand lies between `1` and
  its value at the right end (`endpoint_le_armLength`). Both bounds tend to `1`, so `L(r) → 1` as
  `r ↓ 0` (`tendsto_armLength`).

**Mass ratios.** In the junction of `#bend` the two left arms are straight unit segments inside the
magnified unit disk and the right arm is the parabola, so the page takes the length in the
magnified unit disk divided by its diameter `2` to be `(2 + L(r))/2`. This file proves only that
the expression `(2 + L(r))/2` tends to `3/2` (`tendsto_junctionRatio`). On
`whole-tangent.html#ratios` the whole parabola inside the unit disk is the graph over
`[-a(r), a(r)]`, whose length is `2 L(r)` by symmetry (`wholeLength_eq`); the ratios of the whole
curve and of its right branch alone tend to `1` and `1/2` (`tendsto_whole_branch_ratios`).

**Widget values at `r = 1`.** `a(1)² = 2/(1 + √5) = (√5 - 1)/2`, which lies in `(0.618, 0.6181)`
(`endpoint_one_sq`); at `r = 1` this is also the height `r a²` of the endpoint, the maximum height
of the arm in the disk. The readings `L(1) ≈ 1.04100`, `(2 + L(1))/2 ≈ 1.52050` and
`2 L(1) ≈ 2.082` of the two figures were checked by quadrature outside Lean; their decimal values
are not proved here (`armLength_eq` gives the exact closed form at `r = 1`).

**Balance and curvature.** If `(1, 0)`, `v` and `w` are unit vectors in the plane with sum zero,
then `v` and `w` are `(-1/2, ±√3/2)` in some order, and `v · w = -1/2` (`balanced_junction`);
together with `(1, 0) · v = (1, 0) · w = -1/2` this says the three unit vectors make pairwise
angles of `120°`. The page `#bend` states only that the outgoing unit vectors balance; the angle is
derived here from the zero sum. The outgoing unit tangent of the parabola at `0` is `(1, 0)`
(the derivative of `x ↦ (x, x²)` at `0`); this is not restated in Lean. Finally the curvature
`2/(1 + 4x²)^{3/2}` of `y = x²` is at most `2`, and the curvature `2r/(1 + 4r²X²)^{3/2}` of the
magnified arm is at most `2r` (`curvature_le`). That these expressions are the curvatures, by the
graph formula `|y''|/(1 + y'²)^{3/2}`, is not proved here.

Not proved here: the varifold statements of either page (convergence of the magnified varifolds
to the stationary junction or to the whole line, the tangent theorem `tangent-cones.html#theorem`,
and the first-variation computation with the endpoint term `-T(0)` on `whole-tangent.html#ratios`).
-/

namespace RicciFlow.MeasureTheory.ParabolaArmBlowup

open Filter Topology

/-- The abscissa `a(r) = √(2 / (1 + √(1 + 4r²)))` of the right endpoint of the magnified arm
`Y = r X²` on the unit circle: the positive root `a²` of the quadratic `a² + r² (a²)² = 1`
(`endpoint_on_circle`), after multiplying numerator and denominator by `1 + √(1 + 4r²)`.
It is defined for every real `r`, depends only on `r²`, and equals `1` at `r = 0`. -/
noncomputable def endpoint (r : ℝ) : ℝ := √(2 / (1 + √(1 + 4 * r ^ 2)))

/-- The length `L(r) = ∫₀^{a(r)} √(1 + 4r²X²) dX` of the magnified right arm `Y = r X²`,
`0 ≤ X ≤ a(r)`, inside the closed unit disk: the integrand is the speed `√(1 + Y'²)` with
`Y' = 2rX`. -/
noncomputable def armLength (r : ℝ) : ℝ := ∫ X in (0 : ℝ)..endpoint r, √(1 + 4 * r ^ 2 * X ^ 2)

/-- The antiderivative `X/2 · √(1 + 4r²X²) + arsinh(2rX)/(4r)` of the arc-length integrand
`√(1 + 4r²X²)`, valid for `r ≠ 0` (`hasDerivAt_armPrimitive`). It vanishes at `X = 0`. -/
noncomputable def armPrimitive (r X : ℝ) : ℝ :=
  X / 2 * √(1 + 4 * r ^ 2 * X ^ 2) + Real.arsinh (2 * r * X) / (4 * r)

/-- `a(r)² = 2 / (1 + √(1 + 4r²))`. -/
theorem endpoint_sq (r : ℝ) : endpoint r ^ 2 = 2 / (1 + √(1 + 4 * r ^ 2)) := by
  unfold endpoint
  exact Real.sq_sqrt (by positivity)

/-- The endpoint lies on the unit circle: `a² + r² a⁴ = 1`, i.e. the point `(a, r a²)` of the
magnified arm has norm one. Write `q = √(1 + 4r²)` and `s = a² = 2/(1 + q)`; then `s (1 + q) = 2`
and `q² = 1 + 4r²` give `4r²s² = (sq)² - s² = (2 - s)² - s² = 4 - 4s`. -/
theorem endpoint_on_circle (r : ℝ) : endpoint r ^ 2 + r ^ 2 * endpoint r ^ 4 = 1 := by
  have h4 : endpoint r ^ 4 = (endpoint r ^ 2) ^ 2 := by ring
  have hq : √(1 + 4 * r ^ 2) ^ 2 = 1 + 4 * r ^ 2 := Real.sq_sqrt (by positivity)
  have hd : 1 + √(1 + 4 * r ^ 2) ≠ 0 := by positivity
  have hs : 2 / (1 + √(1 + 4 * r ^ 2)) * (1 + √(1 + 4 * r ^ 2)) = 2 := div_mul_cancel₀ 2 hd
  rw [h4, endpoint_sq]
  generalize √(1 + 4 * r ^ 2) = q at hq hd hs ⊢
  generalize 2 / (1 + q) = s at hs ⊢
  linear_combination (-(s ^ 2) / 4) * hq + ((s * q + 2 - s) / 4) * hs

/-- `0 < a(r) ≤ 1`: the denominator `1 + √(1 + 4r²)` is at least `2`. -/
theorem endpoint_pos_le_one (r : ℝ) : 0 < endpoint r ∧ endpoint r ≤ 1 := by
  have hq1 : 1 ≤ √(1 + 4 * r ^ 2) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + 4 * r ^ 2 by nlinarith [sq_nonneg r])
    rwa [Real.sqrt_one] at this
  refine ⟨Real.sqrt_pos.mpr (by positivity), ?_⟩
  have hle : 2 / (1 + √(1 + 4 * r ^ 2)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have := Real.sqrt_le_sqrt hle
  rwa [Real.sqrt_one] at this

/-- The magnified arm inside the closed unit disk: for every `r` and `X`, the point `(X, r X²)`
satisfies `X² + (r X²)² ≤ 1` exactly when `|X| ≤ a(r)`. The map `t ↦ t + r² t²` is increasing on
`t ≥ 0` and takes the value `1` at `t = a(r)²` (`endpoint_on_circle`). -/
theorem inside_iff (r X : ℝ) : X ^ 2 + (r * X ^ 2) ^ 2 ≤ 1 ↔ |X| ≤ endpoint r := by
  have hc := endpoint_on_circle r
  have ha := (endpoint_pos_le_one r).1
  rw [← sq_le_sq₀ (abs_nonneg X) ha.le, sq_abs]
  have ht : 0 ≤ X ^ 2 := sq_nonneg X
  have hs : 0 ≤ endpoint r ^ 2 := sq_nonneg _
  constructor
  · intro h
    by_contra hlt
    have hlt' : endpoint r ^ 2 < X ^ 2 := lt_of_not_ge hlt
    have : r ^ 2 * (endpoint r ^ 2) ^ 2 ≤ r ^ 2 * (X ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hlt'.le 2) (sq_nonneg r)
    nlinarith
  · intro h
    have : r ^ 2 * (X ^ 2) ^ 2 ≤ r ^ 2 * (endpoint r ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht h 2) (sq_nonneg r)
    nlinarith

/-- `a(0) = 1`. -/
theorem endpoint_zero : endpoint 0 = 1 := by
  norm_num [endpoint]

/-- `a` is continuous on `ℝ`. -/
theorem continuous_endpoint : Continuous endpoint := by
  have h : ∀ r : ℝ, 1 + √(1 + 4 * r ^ 2) ≠ 0 := fun r => by positivity
  unfold endpoint
  exact (continuous_const.div (continuous_const.add
    (continuous_const.add (continuous_const.mul (continuous_pow 2))).sqrt) h).sqrt

/-- `a(r) → 1` as `r → 0`. -/
theorem tendsto_endpoint_nhds : Tendsto endpoint (𝓝 0) (𝓝 1) := by
  have := continuous_endpoint.tendsto 0
  rwa [endpoint_zero] at this

/-- The endpoint tends to `(1, 0)`: `a(r) → 1` as `r ↓ 0`. -/
theorem tendsto_endpoint : Tendsto endpoint (𝓝[>] 0) (𝓝 1) :=
  tendsto_endpoint_nhds.mono_left nhdsWithin_le_nhds

/-- The arc-length integrand `X ↦ √(1 + 4r²X²)` is continuous. -/
theorem continuous_integrand (r : ℝ) : Continuous fun X : ℝ => √(1 + 4 * r ^ 2 * X ^ 2) :=
  (continuous_const.add (continuous_const.mul (continuous_pow 2))).sqrt

/-- The closed-form antiderivative: for `r ≠ 0`,
`d/dX [X/2 · √(1 + 4r²X²) + arsinh(2rX)/(4r)] = √(1 + 4r²X²)`. With `s = √(1 + 4r²X²)`, the
product rule gives `s/2 + 2r²X²/s` and the arsinh term gives `(2r/s)/(4r) = 1/(2s)`; their sum is
`s/2 + (1 + 4r²X²)/(2s) = s/2 + s/2 = s`. The hypothesis `r ≠ 0` is used to cancel `2r/(4r)`. -/
theorem hasDerivAt_armPrimitive {r : ℝ} (hr : r ≠ 0) (X : ℝ) :
    HasDerivAt (armPrimitive r) (√(1 + 4 * r ^ 2 * X ^ 2)) X := by
  have hpos : 0 < 1 + 4 * r ^ 2 * X ^ 2 := by positivity
  have hs : 0 < √(1 + 4 * r ^ 2 * X ^ 2) := Real.sqrt_pos.mpr hpos
  have hs0 : √(1 + 4 * r ^ 2 * X ^ 2) ≠ 0 := hs.ne'
  have hsq : √(1 + 4 * r ^ 2 * X ^ 2) ^ 2 = 1 + 4 * r ^ 2 * X ^ 2 := Real.sq_sqrt hpos.le
  have h1 : HasDerivAt (fun x : ℝ => 1 + 4 * r ^ 2 * x ^ 2) (4 * r ^ 2 * (2 * X)) X := by
    simpa using ((hasDerivAt_pow 2 X).const_mul (4 * r ^ 2)).const_add 1
  have h2 := ((hasDerivAt_id X).div_const 2).mul (h1.sqrt hpos.ne')
  have h3 : HasDerivAt (fun x : ℝ => 2 * r * x) (2 * r) X := by
    simpa using (hasDerivAt_id X).const_mul (2 * r)
  have h4 := h3.arsinh.div_const (4 * r)
  have e : 1 + (2 * r * X) ^ 2 = 1 + 4 * r ^ 2 * X ^ 2 := by ring
  have hhalf : (1 + 4 * r ^ 2 * X ^ 2) / (2 * √(1 + 4 * r ^ 2 * X ^ 2))
      = √(1 + 4 * r ^ 2 * X ^ 2) / 2 := by
    rw [div_eq_iff (by positivity)]
    nlinarith [hsq]
  refine (h2.add h4).congr_deriv ?_
  simp only [id_eq, smul_eq_mul, e]
  calc _ = √(1 + 4 * r ^ 2 * X ^ 2) / 2
        + (1 + 4 * r ^ 2 * X ^ 2) / (2 * √(1 + 4 * r ^ 2 * X ^ 2)) := by
          field_simp
          ring
    _ = √(1 + 4 * r ^ 2 * X ^ 2) := by rw [hhalf]; ring

/-- Closed form of the arm length (`whole-tangent.html#ratios`): for `r ≠ 0`,
`L(r) = a/2 · √(1 + 4r²a²) + arsinh(2ra)/(4r)` with `a = a(r)`. This is the fundamental theorem of
calculus applied to `armPrimitive` (which vanishes at `0`); `r ≠ 0` is needed for the
antiderivative. -/
theorem armLength_eq {r : ℝ} (hr : r ≠ 0) :
    armLength r = endpoint r / 2 * √(1 + 4 * r ^ 2 * endpoint r ^ 2)
      + Real.arsinh (2 * r * endpoint r) / (4 * r) := by
  unfold armLength
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun X _ => hasDerivAt_armPrimitive hr X)
    ((continuous_integrand r).intervalIntegrable _ _)]
  simp [armPrimitive]

/-- The sandwich `a(r) ≤ L(r) ≤ a(r) √(1 + 4r² a(r)²)`, for every `r`. On `[0, a(r)]` the
integrand `√(1 + 4r²X²)` is at least `1` and at most its value at `X = a(r)`; integrate over an
interval of length `a(r) > 0`. -/
theorem endpoint_le_armLength (r : ℝ) :
    endpoint r ≤ armLength r ∧ armLength r ≤ endpoint r * √(1 + 4 * r ^ 2 * endpoint r ^ 2) := by
  have ha := (endpoint_pos_le_one r).1
  have hi : IntervalIntegrable (fun X : ℝ => √(1 + 4 * r ^ 2 * X ^ 2))
      _root_.MeasureTheory.MeasureSpace.volume 0 (endpoint r) :=
    (continuous_integrand r).intervalIntegrable 0 (endpoint r)
  constructor
  · have h := intervalIntegral.integral_mono_on ha.le
      (intervalIntegrable_const (μ := _root_.MeasureTheory.MeasureSpace.volume)) hi
      (fun X _ => (calc (1 : ℝ) = √1 := Real.sqrt_one.symm
        _ ≤ √(1 + 4 * r ^ 2 * X ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))))
    have h1 : (∫ _ in (0 : ℝ)..endpoint r, (1 : ℝ)) = endpoint r := by simp
    rw [h1] at h
    exact h
  · have h := intervalIntegral.integral_mono_on ha.le hi
      (intervalIntegrable_const (μ := _root_.MeasureTheory.MeasureSpace.volume))
      (fun X hX => Real.sqrt_le_sqrt (show 1 + 4 * r ^ 2 * X ^ 2 ≤ 1 + 4 * r ^ 2 * endpoint r ^ 2
        from by
          have := pow_le_pow_left₀ hX.1 hX.2 2
          nlinarith [sq_nonneg r]))
    have h1 : (∫ _ in (0 : ℝ)..endpoint r, √(1 + 4 * r ^ 2 * endpoint r ^ 2))
        = endpoint r * √(1 + 4 * r ^ 2 * endpoint r ^ 2) := by simp
    rw [h1] at h
    exact h

/-- `L(r) → 1` as `r → 0` (two-sided), by squeezing between the two sides of
`endpoint_le_armLength`, both continuous with value `1` at `r = 0`. -/
theorem tendsto_armLength_nhds : Tendsto armLength (𝓝 0) (𝓝 1) := by
  have hc : Continuous fun r => endpoint r * √(1 + 4 * r ^ 2 * endpoint r ^ 2) :=
    continuous_endpoint.mul ((continuous_const.add ((continuous_const.mul
      (continuous_pow 2)).mul (continuous_endpoint.pow 2))).sqrt)
  have hup : Tendsto (fun r => endpoint r * √(1 + 4 * r ^ 2 * endpoint r ^ 2)) (𝓝 0) (𝓝 1) := by
    have := hc.tendsto 0
    simpa [endpoint_zero] using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_endpoint_nhds hup
    (fun r => (endpoint_le_armLength r).1) (fun r => (endpoint_le_armLength r).2)

/-- The length of the magnified arm in the unit disk tends to one: `L(r) → 1` as `r ↓ 0`. -/
theorem tendsto_armLength : Tendsto armLength (𝓝[>] 0) (𝓝 1) :=
  tendsto_armLength_nhds.mono_left nhdsWithin_le_nhds

/-- The bent junction (`tangent-cones.html#arc`): two straight unit arms and the magnified
parabola arm of length `L(r)` in the magnified unit disk, divided by the diameter `2`, give the
mass ratio `(2 + L(r))/2`, which tends to `3/2` as `r ↓ 0`, the ratio of the straight junction. -/
theorem tendsto_junctionRatio :
    Tendsto (fun r => (2 + armLength r) / 2) (𝓝[>] 0) (𝓝 (3 / 2)) := by
  convert (tendsto_armLength.const_add 2).div_const 2 using 2
  norm_num

/-- The whole magnified parabola in the unit disk, the graph over `[-a(r), a(r)]`
(`inside_iff`), has length `2 L(r)`: the integrand is even, so the left branch has the same length
as the right branch (`intervalIntegral.integral_comp_neg`). -/
theorem wholeLength_eq (r : ℝ) :
    (∫ X in -endpoint r..endpoint r, √(1 + 4 * r ^ 2 * X ^ 2)) = 2 * armLength r := by
  have hi := continuous_integrand r
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable (-endpoint r) 0) (hi.intervalIntegrable 0 (endpoint r))]
  have hneg : (∫ X in -endpoint r..0, √(1 + 4 * r ^ 2 * X ^ 2))
      = ∫ X in (0 : ℝ)..endpoint r, √(1 + 4 * r ^ 2 * X ^ 2) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := endpoint r)
      (f := fun X : ℝ => √(1 + 4 * r ^ 2 * X ^ 2))
    simp only [neg_zero, neg_sq] at this
    exact this.symm
  rw [hneg]
  unfold armLength
  ring

/-- The two ratios of `whole-tangent.html#ratios`: the length of the whole magnified parabola in
the unit disk divided by the diameter `2` tends to `1`, and the length of its right branch alone
divided by `2` tends to `1/2`, as `r ↓ 0`. -/
theorem tendsto_whole_branch_ratios :
    Tendsto (fun r => (∫ X in -endpoint r..endpoint r, √(1 + 4 * r ^ 2 * X ^ 2)) / 2)
        (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun r => armLength r / 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  constructor
  · have h : (fun r => (∫ X in -endpoint r..endpoint r, √(1 + 4 * r ^ 2 * X ^ 2)) / 2)
        = armLength := by
      funext r
      rw [wholeLength_eq]
      ring
    rw [h]
    exact tendsto_armLength
  · exact tendsto_armLength.div_const 2

/-- The widget at `r = 1` (`tangent-cones.html#bent-arm`): `a(1)² = 2/(1 + √5) = (√5 - 1)/2`,
with `0.618 < a(1)² < 0.6181`. At `r = 1` this is the height `r a²` of the endpoint, the maximum
height `0.6180` of the arm in the unit disk. -/
theorem endpoint_one_sq :
    endpoint 1 ^ 2 = (√5 - 1) / 2 ∧ 0.618 < endpoint 1 ^ 2 ∧ endpoint 1 ^ 2 < 0.6181 := by
  have h5 : endpoint 1 ^ 2 = (√5 - 1) / 2 := by
    rw [endpoint_sq]
    have hs : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hpos : 0 < 1 + √(5 : ℝ) := by positivity
    rw [show (1 : ℝ) + 4 * 1 ^ 2 = 5 by norm_num, div_eq_div_iff hpos.ne' (by norm_num)]
    nlinarith [hs]
  have hlo : (2.236 : ℝ) < √5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi : √(5 : ℝ) < 2.2362 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨h5, ?_, ?_⟩ <;> rw [h5] <;> linarith

/-- The balanced junction (`tangent-cones.html#bend`): if `u = (1, 0)`, `v = (v₁, v₂)` and
`w = (w₁, w₂)` are unit vectors in `ℝ²` with `u + v + w = 0`, then `v₁ = w₁ = -1/2`,
`{v, w} = {(-1/2, √3/2), (-1/2, -√3/2)}`, and `v · w = -1/2`. Since also `u · v = v₁` and
`u · w = w₁` equal `-1/2`, the three unit vectors meet at pairwise angles of `120°`; the page
states only the zero sum, and the angle is derived here from it. From `w = -(u + v)`,
`1 = |w|² = 2 + 2v₁`. -/
theorem balanced_junction (v₁ v₂ w₁ w₂ : ℝ) (hv : v₁ ^ 2 + v₂ ^ 2 = 1)
    (hw : w₁ ^ 2 + w₂ ^ 2 = 1) (h₁ : 1 + v₁ + w₁ = 0) (h₂ : v₂ + w₂ = 0) :
    v₁ = -1 / 2 ∧ w₁ = -1 / 2 ∧
      (v₂ = √3 / 2 ∧ w₂ = -(√3 / 2) ∨ v₂ = -(√3 / 2) ∧ w₂ = √3 / 2) ∧
      v₁ * w₁ + v₂ * w₂ = -1 / 2 := by
  have e1 : w₁ = -1 - v₁ := by linarith
  have e2 : w₂ = -v₂ := by linarith
  subst e1 e2
  have hv1 : v₁ = -1 / 2 := by linear_combination (1 / 2) * hw - (1 / 2) * hv
  subst hv1
  have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hprod : (v₂ - √3 / 2) * (v₂ + √3 / 2) = 0 := by
    linear_combination hv - (1 / 4) * h3
  refine ⟨rfl, by norm_num, ?_, by linear_combination -hv⟩
  rcases mul_eq_zero.mp hprod with h | h
  · left
    constructor <;> linarith
  · right
    constructor <;> linarith

/-- Curvature bounds (`tangent-cones.html#arc`): for every `x`, `2/(1 + 4x²)^{3/2} ≤ 2` (the
curvature of `y = x²`), and for `r ≥ 0` and every `X`, `2r/(1 + 4r²X²)^{3/2} ≤ 2r` (the curvature
of the magnified arm `Y = r X²`). The denominators are at least `1`; `r ≥ 0` makes the numerator
nonnegative. -/
theorem curvature_le :
    (∀ x : ℝ, 2 / (1 + 4 * x ^ 2) ^ ((3 : ℝ) / 2) ≤ 2) ∧
      ∀ r X : ℝ, 0 ≤ r → 2 * r / (1 + 4 * r ^ 2 * X ^ 2) ^ ((3 : ℝ) / 2) ≤ 2 * r := by
  have key : ∀ c : ℝ, 0 ≤ c → ∀ t : ℝ, 0 ≤ t → c / (1 + t) ^ ((3 : ℝ) / 2) ≤ c := by
    intro c hc t ht
    exact div_le_self hc (Real.one_le_rpow (by linarith) (by norm_num))
  refine ⟨fun x => key 2 (by norm_num) _ (by positivity), fun r X hr => ?_⟩
  exact key (2 * r) (by positivity) _ (by positivity)

end RicciFlow.MeasureTheory.ParabolaArmBlowup
