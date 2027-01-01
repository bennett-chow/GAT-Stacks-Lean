/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Area ratios of a magnified paraboloid and sphere

Source: Geometric Measure Theory, Chapter 2 §3, "Density one at a smooth point", page
`/geometric-measure-theory/tangent-plane.html`. The page proves that the area ratio
`D_μ(p, r) = μ(B_r(p)) / (π r²)` of a `C¹` surface tends to one, and checks it on explicit
surfaces. This file proves the real-variable calculations behind those examples and the
slope bounds. Nothing here is about Hausdorff measure or surfaces: the area of a graph over a
disk is written directly as the one-variable polar integral that the page uses.

**The paraboloid** `z = x² + y²` (fold-out `#paraboloid`, inside section `#examples`). After
magnification by `1/r` the graph is `Z = r s²` over the radial distance `s`. Its rim on the
unit sphere has projected radius `b` with `b² + r² b⁴ = 1`; `rimSq r = 2/(1 + √(1 + 4r²))` is
`b²`. The area factor at the rim is `w = rimFactor r = √(1 + 4 r² b²)`, and
`areaRatio r = (w³ - 1)/(6r²)` is the area ratio.
* `rim_eq`: `b² + r² b⁴ = 1`, `0 < b² ≤ 1` and `b² (w² + 3) = 4`, for every real `r`;
  `rimSq_one`: `b² = (√5 - 1)/2` at `r = 1` (the rim height `r b² ≈ 0.618` of the
  `#smooth-zoom` figure).
* `two_mul_integral_eq`: for `r > 0`, `2 ∫₀^b s √(1 + 4r²s²) ds = (w³ - 1)/(6r²)`.
* `areaRatio_eq`: for `r ≠ 0`, `(w³ - 1)/(6r²) = 2b²(w² + w + 1)/(3(w + 1))`.
* `one_sub_areaRatio`, `areaRatio_lt_one`: for `r > 0`, `w > 1` and
  `1 - D = (w - 1)²(3w + 1)/(3(w + 1)(w² + 3)) > 0`; `tendsto_areaRatio`: `D → 1` as `r ↓ 0`.

**The unit sphere** through the origin, centre `(0, 0, 1)` (fold-out `#sphere` and its
paragraph `#sphere-all-radii`).
* `sphere_rim_identity`: `1 - r²(1 - r²/4) = (1 - r²/2)²`, i.e. `1 - r²b² = (1 - r²/2)²` for
  the rim `b² = 1 - r²/4`.
* `hasDerivAt_sphereHeight`: the magnified lower sheet `Z(s) = (1 - √(1 - r²s²))/r` has
  `Z'(s) = rs/√(1 - r²s²)` and area factor `√(1 + Z'²) = 1/√(1 - r²s²)` where `r²s² < 1`.
* `sphere_two_mul_integral`: for `0 < r ≤ 1` (one graph sheet), `Z(b) = r/2` and
  `2 ∫₀^b s/√(1 - r²s²) ds = 1`: the ratio is exactly one.
* `sphere_cap`, `sphere_cap_ratio_of_le`, `sphere_cap_ratio_of_lt` (the height argument):
  a point of the sphere `x² + y² + (z - 1)² = 1` has `0 ≤ z ≤ 2` and lies in the closed ball
  of radius `r` about the origin iff `z ≤ r²/2`; so the heights in the ball form `[0, r²/2]`
  for `0 < r ≤ 2` and `[0, 2]` for `r > 2`. With Archimedes' rule "area `2π` per unit height"
  (not proved here) the ratio is `2π(r²/2)/(πr²) = 1` for `0 < r ≤ 2` and
  `4π/(πr²) = 4/r²` for `r > 2`; only these two arithmetic identities are proved.

**Slope bounds** (section `#projection`; boxed item `#bounds` in section `#area`).
* `sq_add_sq_le_one`: if `|f| ≤ m‖v‖` and `‖v‖ ≤ 1/√(1 + m²)` then `‖v‖² + f² ≤ 1`: the disk of
  radius `1/√(1 + m²)` lies in the projection `E_r`.
* `area_bounds`: `π/(1 + m²) ≤ A ≤ π√(1 + m²)` gives `1/(1 + m²) ≤ A/π ≤ √(1 + m²)`;
  `slope_bounds`: `1/(1 + m²) ≤ 1 ≤ √(1 + m²)`; `tendsto_of_slope_bounds`: if the maximal slope
  tends to `0` and `D` lies between the two bounds then `D → 1` (the last step of `#bounds`).
* `slope_bounds_one`: at slope `m = 1` the bounds are `1/2` and `√2`, with
  `1.4142 < √2 < 1.41425`.
* `hasFDerivAt_rescale`: `f_r(v) = f(rv)/r` has `Df_r(v) = Df(rv)` (section `#graph`).

Remark: the `#slope-bounds` figure shows "Upper bound 1.4143" at slope `1.00`, also in its
text "between 0.5000 and 1.4143". The displayed interval is rounded outward to preserve the
bounds: by `slope_bounds_one`, `1.4142 < √2`, so `1.4142` would be too small to bound the exact
upper endpoint. The statements here use `√(1 + m²)`.

Not proved here: the density theorem `#theorem` itself, the polar-coordinate area formula, the
graph representation near an interior point, and the quartic example `#quartic`.
-/

namespace RicciFlow.MeasureTheory.ParaboloidZoomRatio

open Real Filter Topology

/-- **The squared rim radius** of the magnified paraboloid `Z = r s²` (fold-out `#paraboloid`):
`b² = 2/(1 + √(1 + 4r²))`, the positive root `u` of `u + r²u² = 1`. Here `b` is the radius of the
projection of the rim, where the graph meets the unit sphere `s² + Z² = 1`. -/
noncomputable def rimSq (r : ℝ) : ℝ := 2 / (1 + √(1 + 4 * r ^ 2))

/-- **The area factor at the rim** `w = √(1 + 4r²b²)`: the graph `Z = r s²` has slope `2rs`, so
its area factor `√(1 + (2rs)²)` equals `w` at `s = b`. -/
noncomputable def rimFactor (r : ℝ) : ℝ := √(1 + 4 * r ^ 2 * rimSq r)

/-- **The area ratio** `D_μ(0, r) = (w³ - 1)/(6r²)` of the paraboloid `z = x² + y²` at its
vertex (fold-out `#paraboloid`). At `r = 0` Lean's division gives the junk value `0`. -/
noncomputable def areaRatio (r : ℝ) : ℝ := (rimFactor r ^ 3 - 1) / (6 * r ^ 2)

/-- **The magnified lower sheet of the sphere** `x² + y² + z² = 2z` (fold-out `#sphere`):
`Z(s) = (1 - √(1 - r²s²))/r` over radial distance `s`, defined where `r²s² ≤ 1`. -/
noncomputable def sphereHeight (r s : ℝ) : ℝ := (1 - √(1 - r ^ 2 * s ^ 2)) / r

private lemma sqrt_one_add_ge_one (r : ℝ) : 1 ≤ √(1 + 4 * r ^ 2) :=
  Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg r])

/-- The squared rim radius is positive: `√(1 + 4r²) ≥ 1 > -1`. -/
lemma rimSq_pos (r : ℝ) : 0 < rimSq r := by
  have := sqrt_one_add_ge_one r
  unfold rimSq
  exact div_pos two_pos (by linarith)

/-- The squared rim radius is at most one, since `1 + √(1 + 4r²) ≥ 2`. -/
lemma rimSq_le_one (r : ℝ) : rimSq r ≤ 1 := by
  have := sqrt_one_add_ge_one r
  unfold rimSq
  rw [div_le_one (by linarith)]
  linarith

/-- The rim lies on the unit sphere: `b² + r²b⁴ = 1` for `b² = rimSq r`. -/
lemma rimSq_add (r : ℝ) : rimSq r + r ^ 2 * rimSq r ^ 2 = 1 := by
  have h1 := sqrt_one_add_ge_one r
  have hS : √(1 + 4 * r ^ 2) ^ 2 = 1 + 4 * r ^ 2 := Real.sq_sqrt (by positivity)
  have hpos : 0 < 1 + √(1 + 4 * r ^ 2) := by linarith
  unfold rimSq
  field_simp
  nlinarith [hS]

/-- The rim area factor `w` is a square root, hence nonnegative. -/
lemma rimFactor_nonneg (r : ℝ) : 0 ≤ rimFactor r := Real.sqrt_nonneg _

/-- `w² = 1 + 4r²b²`, since `1 + 4r²b² ≥ 0`. -/
lemma rimFactor_sq (r : ℝ) : rimFactor r ^ 2 = 1 + 4 * r ^ 2 * rimSq r := by
  have := rimSq_pos r
  exact Real.sq_sqrt (by positivity)

/-- **The rim equation** (fold-out `#paraboloid`). For every real `r`, `b² = rimSq r` solves
`b² + r²b⁴ = 1`, lies in `(0, 1]`, and satisfies `b²(w² + 3) = 4` with `w² = 1 + 4r²b²`. The last
identity is `4 = 4b² + 4r²b⁴ = b²(4 + w² - 1)`. -/
theorem rim_eq (r : ℝ) :
    rimSq r + r ^ 2 * rimSq r ^ 2 = 1 ∧ 0 < rimSq r ∧ rimSq r ≤ 1 ∧
      rimSq r * (rimFactor r ^ 2 + 3) = 4 := by
  refine ⟨rimSq_add r, rimSq_pos r, rimSq_le_one r, ?_⟩
  rw [rimFactor_sq]
  linear_combination 4 * rimSq_add r

/-- **The widget value at `r = 1`**: `b² = 2/(1 + √5) = (√5 - 1)/2`, so the rim height `r b²`
is `0.618…` (figure `#smooth-zoom`, "Rim height 0.618"). -/
theorem rimSq_one : rimSq 1 = (√5 - 1) / 2 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < 1 + √5 := by positivity
  unfold rimSq
  norm_num
  field_simp
  nlinarith [h5]

private lemma hasDerivAt_parabAnti {r : ℝ} (hr : r ≠ 0) (s : ℝ) :
    HasDerivAt (fun s => (1 + 4 * r ^ 2 * s ^ 2) * √(1 + 4 * r ^ 2 * s ^ 2) / (12 * r ^ 2))
      (s * √(1 + 4 * r ^ 2 * s ^ 2)) s := by
  have hgpos : 0 < 1 + 4 * r ^ 2 * s ^ 2 := by positivity
  have hg : HasDerivAt (fun s => 1 + 4 * r ^ 2 * s ^ 2) (4 * r ^ 2 * (2 * s)) s := by
    have := HasDerivAt.const_add 1 (HasDerivAt.const_mul (4 * r ^ 2) (hasDerivAt_pow 2 s))
    convert this using 1
    norm_num
  have hq := HasDerivAt.div_const (HasDerivAt.mul hg (HasDerivAt.sqrt hg hgpos.ne')) (12 * r ^ 2)
  have ht2 : √(1 + 4 * r ^ 2 * s ^ 2) ^ 2 = 1 + 4 * r ^ 2 * s ^ 2 := Real.sq_sqrt hgpos.le
  have ht : 0 < √(1 + 4 * r ^ 2 * s ^ 2) := Real.sqrt_pos.mpr hgpos
  convert hq using 1
  set t := √(1 + 4 * r ^ 2 * s ^ 2)
  rw [← ht2]
  field_simp
  ring

/-- **The paraboloid area integral** (fold-out `#paraboloid`). For `r > 0`, the polar area
integral `2 ∫₀^b s √(1 + 4r²s²) ds` of the magnified graph `Z = r s²` over its projected disk of
radius `b = √(rimSq r)` equals `(w³ - 1)/(6r²)`. The antiderivative is
`(1 + 4r²s²)^{3/2}/(12r²)`; at `s = b` it is `w³/(12r²)` because `b² = rimSq r ≥ 0`. -/
theorem two_mul_integral_eq {r : ℝ} (hr : 0 < r) :
    2 * (∫ s in (0 : ℝ)..√(rimSq r), s * √(1 + 4 * r ^ 2 * s ^ 2)) = areaRatio r := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hasDerivAt_parabAnti hr.ne' s)
    ((by fun_prop : Continuous fun s : ℝ => s * √(1 + 4 * r ^ 2 * s ^ 2)).intervalIntegrable _ _)]
  simp only [Real.sq_sqrt (rimSq_pos r).le]
  have hW2 := rimFactor_sq r
  unfold areaRatio rimFactor at *
  generalize √(1 + 4 * r ^ 2 * rimSq r) = w at hW2 ⊢
  rw [← hW2]
  norm_num
  field_simp
  ring

/-- **The cancelled form of the ratio** (fold-out `#paraboloid`): for `r ≠ 0`,
`(w³ - 1)/(6r²) = 2b²(w² + w + 1)/(3(w + 1))`, using `(w - 1)(w + 1) = 4r²b²`. -/
theorem areaRatio_eq {r : ℝ} (hr : r ≠ 0) :
    areaRatio r =
      2 * rimSq r * (rimFactor r ^ 2 + rimFactor r + 1) / (3 * (rimFactor r + 1)) := by
  have hW := rimFactor_nonneg r
  have hW2 := rimFactor_sq r
  unfold areaRatio
  rw [div_eq_div_iff (by positivity) (ne_of_gt (by linarith))]
  linear_combination 3 * (rimFactor r ^ 2 + rimFactor r + 1) * hW2

/-- **The exact deficit** (fold-out `#paraboloid`). For `r > 0`, `w > 1` and
`1 - D = (w - 1)²(3w + 1)/(3(w + 1)(w² + 3))`. It follows from `areaRatio_eq` after substituting
`b² = 4/(w² + 3)` from `rim_eq`. -/
theorem one_sub_areaRatio {r : ℝ} (hr : 0 < r) :
    1 < rimFactor r ∧
      1 - areaRatio r = (rimFactor r - 1) ^ 2 * (3 * rimFactor r + 1) /
        (3 * (rimFactor r + 1) * (rimFactor r ^ 2 + 3)) := by
  have hW := rimFactor_nonneg r
  have hW2 := rimFactor_sq r
  have hB := rimSq_pos r
  have hW1 : 1 < rimFactor r := by
    have : 0 < 4 * r ^ 2 * rimSq r := by positivity
    nlinarith
  refine ⟨hW1, ?_⟩
  have hB4 : rimSq r = 4 / (rimFactor r ^ 2 + 3) := by
    rw [eq_div_iff (by positivity)]
    exact (rim_eq r).2.2.2
  rw [areaRatio_eq hr.ne', hB4]
  field_simp
  ring

/-- **The paraboloid ratio is below one** (fold-out `#paraboloid`): for `r > 0`,
`D_μ(0, r) < 1`, since the deficit in `one_sub_areaRatio` is positive when `w > 1`. -/
theorem areaRatio_lt_one {r : ℝ} (hr : 0 < r) : areaRatio r < 1 := by
  obtain ⟨h1, h2⟩ := one_sub_areaRatio hr
  have : 0 < 1 - areaRatio r := by
    rw [h2]
    apply div_pos
    · exact mul_pos (pow_pos (by linarith) 2) (by linarith)
    · exact mul_pos (mul_pos (by norm_num) (by linarith)) (by positivity)
  linarith

/-- `r ↦ b² = 2/(1 + √(1 + 4r²))` is continuous; the denominator is at least `2`. -/
lemma continuous_rimSq : Continuous rimSq := by
  change Continuous fun r : ℝ => 2 / (1 + √(1 + 4 * r ^ 2))
  exact continuous_const.div (by fun_prop) (fun r => by positivity)

/-- `r ↦ w = √(1 + 4r²b²)` is continuous. -/
lemma continuous_rimFactor : Continuous rimFactor := by
  change Continuous fun r : ℝ => √(1 + 4 * r ^ 2 * rimSq r)
  have := continuous_rimSq
  fun_prop

/-- **The paraboloid ratio tends to one** (fold-out `#paraboloid`): `D_μ(0, r) → 1` as
`r ↓ 0`. On `r > 0` the ratio equals the cancelled form of `areaRatio_eq`, which is continuous
in `r` and equals `2 · 1 · 3/(3 · 2) = 1` at `r = 0`, where `b = w = 1`. -/
theorem tendsto_areaRatio : Tendsto areaRatio (𝓝[>] 0) (𝓝 1) := by
  have hc1 := continuous_rimSq
  have hc2 := continuous_rimFactor
  have hg : Continuous fun r => 2 * rimSq r * (rimFactor r ^ 2 + rimFactor r + 1) /
      (3 * (rimFactor r + 1)) :=
    Continuous.div (by fun_prop) (by fun_prop)
      (fun r => ne_of_gt (by linarith [rimFactor_nonneg r]))
  have h0 : rimSq 0 = 1 := by norm_num [rimSq]
  have h0' : rimFactor 0 = 1 := by norm_num [rimFactor]
  have ht := (hg.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [h0, h0'] at ht
  norm_num at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (areaRatio_eq (ne_of_gt hr)).symm

/-- **The sphere's rim identity** (fold-out `#sphere`): with `b² = 1 - r²/4`,
`1 - r²b² = (1 - r²/2)²`. -/
theorem sphere_rim_identity (r : ℝ) : 1 - r ^ 2 * (1 - r ^ 2 / 4) = (1 - r ^ 2 / 2) ^ 2 := by
  ring

/-- **Slope and area factor of the magnified sphere** (fold-out `#sphere`). Where `r²s² < 1`,
the sheet `Z(s) = (1 - √(1 - r²s²))/r` has derivative `rs/√(1 - r²s²)`, and the area factor
`√(1 + Z'(s)²)` equals `1/√(1 - r²s²)`. (At `r = 0` both sides of the derivative are `0`.) -/
theorem hasDerivAt_sphereHeight {r s : ℝ} (hs : r ^ 2 * s ^ 2 < 1) :
    HasDerivAt (sphereHeight r) (r * s / √(1 - r ^ 2 * s ^ 2)) s ∧
      √(1 + (r * s / √(1 - r ^ 2 * s ^ 2)) ^ 2) = 1 / √(1 - r ^ 2 * s ^ 2) := by
  have hg : 0 < 1 - r ^ 2 * s ^ 2 := by linarith
  have hsq : 0 < √(1 - r ^ 2 * s ^ 2) := Real.sqrt_pos.mpr hg
  constructor
  · have hd : HasDerivAt (fun s => 1 - r ^ 2 * s ^ 2) (-(r ^ 2 * (2 * s))) s := by
      have := HasDerivAt.const_sub 1 (HasDerivAt.const_mul (r ^ 2) (hasDerivAt_pow 2 s))
      convert this using 1
      norm_num
    have hq := HasDerivAt.div_const (HasDerivAt.const_sub 1 (HasDerivAt.sqrt hd hg.ne')) r
    unfold sphereHeight
    convert hq using 1
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · field_simp
  · rw [div_pow, Real.sq_sqrt hg.le]
    have : 1 + (r * s) ^ 2 / (1 - r ^ 2 * s ^ 2) = (1 - r ^ 2 * s ^ 2)⁻¹ := by
      field_simp
      ring
    rw [this, Real.sqrt_inv, one_div]

private lemma sphere_inner {r s : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hs : s ∈ Set.uIcc 0 (√(1 - r ^ 2 / 4))) : r ^ 2 * s ^ 2 < 1 := by
  have h0 : 0 ≤ 1 - r ^ 2 / 4 := by nlinarith
  rw [Set.uIcc_of_le (Real.sqrt_nonneg _)] at hs
  have hb2 : √(1 - r ^ 2 / 4) ^ 2 = 1 - r ^ 2 / 4 := Real.sq_sqrt h0
  have hss : s ^ 2 ≤ 1 - r ^ 2 / 4 := by
    have := mul_le_mul hs.2 hs.2 hs.1 (Real.sqrt_nonneg _)
    nlinarith
  have := mul_le_mul_of_nonneg_left hss (sq_nonneg r)
  have hpos : 0 < (1 - r ^ 2 / 2) ^ 2 := pow_pos (by nlinarith) 2
  nlinarith [sphere_rim_identity r]

/-- **The sphere's ratio is exactly one** (fold-out `#sphere`). For `0 < r ≤ 1` only the lower
graph sheet lies in the ball; its rim has `b = √(1 - r²/4)` and height `Z(b) = r/2`, and the
polar area integral `2 ∫₀^b s/√(1 - r²s²) ds` equals `(2/r²)(1 - √(1 - r²b²)) = 1`, because
`1 - r²b² = (1 - r²/2)²` with `1 - r²/2 > 0`. The antiderivative is `-√(1 - r²s²)/r²`; the
hypothesis `r ≤ 1` keeps `r²s² < 1` on `[0, b]`. -/
theorem sphere_two_mul_integral {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    sphereHeight r (√(1 - r ^ 2 / 4)) = r / 2 ∧
      2 * (∫ s in (0 : ℝ)..√(1 - r ^ 2 / 4), s / √(1 - r ^ 2 * s ^ 2)) = 1 := by
  have h0 : 0 ≤ 1 - r ^ 2 / 4 := by nlinarith
  have hb2 : √(1 - r ^ 2 / 4) ^ 2 = 1 - r ^ 2 / 4 := Real.sq_sqrt h0
  have hh : 0 ≤ 1 - r ^ 2 / 2 := by nlinarith
  have hrim : √(1 - r ^ 2 * √(1 - r ^ 2 / 4) ^ 2) = 1 - r ^ 2 / 2 := by
    rw [hb2, sphere_rim_identity, Real.sqrt_sq hh]
  constructor
  · unfold sphereHeight
    rw [hrim]
    field_simp
    ring
  have hderiv : ∀ s ∈ Set.uIcc 0 (√(1 - r ^ 2 / 4)),
      HasDerivAt (fun s => (1 - √(1 - r ^ 2 * s ^ 2)) / r ^ 2) (s / √(1 - r ^ 2 * s ^ 2)) s := by
    intro s hs
    have hg : 0 < 1 - r ^ 2 * s ^ 2 := by linarith [sphere_inner hr hr1 hs]
    have hsq : 0 < √(1 - r ^ 2 * s ^ 2) := Real.sqrt_pos.mpr hg
    have hd : HasDerivAt (fun s => 1 - r ^ 2 * s ^ 2) (-(r ^ 2 * (2 * s))) s := by
      have := HasDerivAt.const_sub 1 (HasDerivAt.const_mul (r ^ 2) (hasDerivAt_pow 2 s))
      convert this using 1
      norm_num
    have hq := HasDerivAt.div_const (HasDerivAt.const_sub 1 (HasDerivAt.sqrt hd hg.ne')) (r ^ 2)
    convert hq using 1
    field_simp
  have hcont : ContinuousOn (fun s => s / √(1 - r ^ 2 * s ^ 2))
      (Set.uIcc 0 (√(1 - r ^ 2 / 4))) := by
    apply ContinuousOn.div continuousOn_id (by fun_prop)
    intro s hs
    exact (Real.sqrt_pos.mpr (by linarith [sphere_inner hr hr1 hs])).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable, hrim]
  norm_num
  field_simp

/-- **Heights on the sphere** (paragraph `#sphere-all-radii`). A point `(x, y, z)` of the unit
sphere `x² + y² + (z - 1)² = 1` has `0 ≤ z ≤ 2`, and it lies in the closed ball of radius `r`
about the origin iff `z ≤ r²/2`, because `x² + y² + z² = 2z` on the sphere. -/
theorem sphere_cap {x y z r : ℝ} (h : x ^ 2 + y ^ 2 + (z - 1) ^ 2 = 1) :
    0 ≤ z ∧ z ≤ 2 ∧ (x ^ 2 + y ^ 2 + z ^ 2 ≤ r ^ 2 ↔ z ≤ r ^ 2 / 2) := by
  have heq : x ^ 2 + y ^ 2 + z ^ 2 = 2 * z := by linear_combination h
  have hz0 : 0 ≤ z := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  refine ⟨hz0, by nlinarith [sq_nonneg x, sq_nonneg y], ?_⟩
  constructor <;> intro hh <;> linarith

/-- **The cap for `0 < r ≤ 2`** (paragraph `#sphere-all-radii`). The heights `z ∈ [0, 2]` with
`z ≤ r²/2` form `[0, r²/2]` (this uses `r²/2 ≤ 2`), and `2π · (r²/2)/(πr²) = 1`. The page's
rule that the sphere has area `2π` per unit height is not proved here. -/
theorem sphere_cap_ratio_of_le {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) :
    Set.Icc (0 : ℝ) 2 ∩ Set.Iic (r ^ 2 / 2) = Set.Icc 0 (r ^ 2 / 2) ∧
      2 * π * (r ^ 2 / 2) / (π * r ^ 2) = 1 := by
  have h4 : r ^ 2 / 2 ≤ 2 := by nlinarith
  constructor
  · ext z
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
    constructor
    · rintro ⟨⟨h0, -⟩, h⟩
      exact ⟨h0, h⟩
    · rintro ⟨h0, h⟩
      exact ⟨⟨h0, by linarith⟩, h⟩
  · have := Real.pi_pos
    field_simp

/-- **The whole sphere for `r > 2`** (paragraph `#sphere-all-radii`). Every height `z ∈ [0, 2]`
satisfies `z ≤ r²/2`, and `2π · 2/(πr²) = 4/r²`. The area `4π` of the sphere is not proved
here. -/
theorem sphere_cap_ratio_of_lt {r : ℝ} (hr2 : 2 < r) :
    Set.Icc (0 : ℝ) 2 ∩ Set.Iic (r ^ 2 / 2) = Set.Icc 0 2 ∧
      2 * π * 2 / (π * r ^ 2) = 4 / r ^ 2 := by
  have h4 : 2 < r ^ 2 / 2 := by nlinarith
  constructor
  · ext z
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
    constructor
    · rintro ⟨h, -⟩
      exact h
    · rintro ⟨h0, h⟩
      exact ⟨⟨h0, h⟩, by linarith⟩
  · have := Real.pi_pos
    have : r ≠ 0 := by positivity
    field_simp
    ring

/-- **The guaranteed disk** (section `#projection`). If a height `f` over the point `v` obeys
the slope estimate `|f| ≤ m‖v‖` and `‖v‖ ≤ 1/√(1 + m²)`, then `‖v‖² + f² ≤ 1`, i.e. the graph
point lies in the closed unit ball. -/
theorem sq_add_sq_le_one {E : Type*} [SeminormedAddCommGroup E] {m f : ℝ} {v : E}
    (hf : |f| ≤ m * ‖v‖) (hv : ‖v‖ ≤ 1 / √(1 + m ^ 2)) : ‖v‖ ^ 2 + f ^ 2 ≤ 1 := by
  have h1m : 0 < 1 + m ^ 2 := by positivity
  have hv2 := pow_le_pow_left₀ (norm_nonneg v) hv 2
  rw [div_pow, one_pow, Real.sq_sqrt h1m.le] at hv2
  have hf2 := pow_le_pow_left₀ (abs_nonneg f) hf 2
  rw [sq_abs, mul_pow] at hf2
  have := mul_le_mul_of_nonneg_left hv2 h1m.le
  rw [mul_one_div_cancel h1m.ne'] at this
  nlinarith

/-- **The two area bounds divided by `π`** (section `#area`, boxed item `#bounds`): if
`π/(1 + m²) ≤ A ≤ π√(1 + m²)` then `1/(1 + m²) ≤ A/π ≤ √(1 + m²)`. -/
theorem area_bounds {m A : ℝ} (h1 : π / (1 + m ^ 2) ≤ A) (h2 : A ≤ π * √(1 + m ^ 2)) :
    1 / (1 + m ^ 2) ≤ A / π ∧ A / π ≤ √(1 + m ^ 2) := by
  constructor
  · rw [le_div_iff₀ Real.pi_pos]
    calc 1 / (1 + m ^ 2) * π = π / (1 + m ^ 2) := by ring
      _ ≤ A := h1
  · rw [div_le_iff₀ Real.pi_pos]
    linarith

/-- **The bounds bracket one** (boxed item `#bounds`): `1/(1 + m²) ≤ 1 ≤ √(1 + m²)`. -/
theorem slope_bounds (m : ℝ) : 1 / (1 + m ^ 2) ≤ 1 ∧ 1 ≤ √(1 + m ^ 2) := by
  constructor
  · rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg m]
  · exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg m])

/-- **Squeeze to density one** (boxed item `#bounds`). Along any filter, if the maximal slope
`m` tends to `0` and eventually `1/(1 + m²) ≤ D ≤ √(1 + m²)`, then `D → 1`. -/
theorem tendsto_of_slope_bounds {α : Type*} {l : Filter α} {m D : α → ℝ}
    (hm : Tendsto m l (𝓝 0)) (hlo : ∀ᶠ a in l, 1 / (1 + m a ^ 2) ≤ D a)
    (hhi : ∀ᶠ a in l, D a ≤ √(1 + m a ^ 2)) : Tendsto D l (𝓝 1) := by
  have h1 : Tendsto (fun a => 1 + m a ^ 2) l (𝓝 1) := by
    simpa using (hm.pow 2).const_add 1
  have hlo' : Tendsto (fun a => 1 / (1 + m a ^ 2)) l (𝓝 1) := by
    simpa using h1.inv₀ one_ne_zero
  have hhi' : Tendsto (fun a => √(1 + m a ^ 2)) l (𝓝 1) := by
    simpa using h1.sqrt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo' hhi' hlo hhi

/-- **The bounds at slope one** (figure `#slope-bounds`, readout at "Slope bound 1.00"): the
lower bound is `1/2` and the upper bound is `√2`, with `1.4142 < √2 < 1.41425`. The figure's
readout "1.4143" is correct: the displayed interval is rounded outward to preserve the
bounds. -/
theorem slope_bounds_one :
    1 / (1 + (1 : ℝ) ^ 2) = 1 / 2 ∧ √(1 + (1 : ℝ) ^ 2) = √2 ∧
      (1.4142 : ℝ) < √2 ∧ √2 < (1.41425 : ℝ) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- **Magnification keeps the slope** (section `#graph`): for `r ≠ 0`, if `f` has derivative
`L` at `rv`, then `f_r(w) = f(rw)/r` has the same derivative `L` at `v`. The factor `r` from the
chain rule cancels the division by `r`. -/
theorem hasFDerivAt_rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {L : E →L[ℝ] ℝ} {r : ℝ} {v : E} (hr : r ≠ 0) (hf : HasFDerivAt f L (r • v)) :
    HasFDerivAt (fun w => f (r • w) / r) L v := by
  have h1 : HasFDerivAt (fun w : E => r • w) (r • ContinuousLinearMap.id ℝ E) v :=
    (hasFDerivAt_id v).const_smul r
  have h2 := (hf.comp v h1).const_smul r⁻¹
  convert h2 using 1
  · funext w
    simp [div_eq_inv_mul]
  · ext w
    simp [hr]

end RicciFlow.MeasureTheory.ParaboloidZoomRatio
