/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Projecting a cone over the round wire into the unit ball

Source: *A least-mass filling* (Geometric Measure Theory, Chapter 7 §9),
page `/geometric-measure-theory/fillings.html`, fold-out `#compute`
("Compute the two areas"), with the figure `#cone-ball` and the section `#cone`.

Fix the unit circle in the horizontal plane of `ℝ³` and join its points by straight
segments to the vertex `(0, 0, h)`. In cylindrical coordinates `(r, z)` the side of this
cone has profile `z = h (1 - r)` for `0 ≤ r ≤ 1`. A ring at radius `r` has circumference
`2πr`, and moving out by `dr` moves a distance `√(1 + h²) dr` along a generator, so the
area density is `2πr √(1 + h²)`.

This file checks the explicit calculations of the fold-out.

* `cone_area`: `∫₀¹ 2πr √(1 + h²) dr = π √(1 + h²)`.
* `cone_sphere_factor`: `r² + h²(1 - r)² - 1 = (r - 1)((1 + h²) r + 1 - h²)`. The left side
  is `|x|² - 1` at the profile point `x = (r, h(1 - r))`.
* `exitRadius h = (h² - 1)/(h² + 1)` and `exitHeight h = 2h/(h² + 1)` are the page's
  `r₀` and `z₀`. `exitPoint_on_cone_and_sphere`: the point `(r₀, z₀)` lies on the
  extended line `z = h(1 - r)` and on the unit sphere. The page takes `h ≥ 0`. The second
  intersection of the line with the unit sphere lies on the cone exactly when `|h| ≥ 1`. It
  is the vertex for `|h| = 1` and lies strictly between vertex and rim for `|h| > 1`; for
  `h > 1` the cone leaves the ball there. For `|h| < 1` the root `r₀` is negative and lies
  outside the profile. The formulas are stated for all real `h`; for example `h = -2` gives
  `r₀ = 3/5` and `z₀ = -4/5`.
* `one_lt_iff_lt_exitRadius` and `lt_one_iff_exitRadius_lt`: for `r < 1` the profile point
  `x` satisfies `|x|² > 1` exactly when `r < r₀`, and `|x|² < 1`
  exactly when `r₀ < r`. No condition on `h` is needed; for `|h| ≤ 1` one has `r₀ ≤ 0`, so
  no profile point with `0 ≤ r < 1` lies outside the closed ball.
* `cone_le_one_of_le_one`: for `0 ≤ h ≤ 1` the whole profile stays in the closed ball.
* `ray_strictMonoOn`: for `h > 0` the ratio `r / (h(1 - r))` (the tangent of the angle
  between the ray through the profile point and the vertical axis) is strictly
  increasing on `[0, 1)`. So distinct profile points lie on distinct rays from the origin,
  and the outside part meets each ray at most once. That its image is the whole cap
  `z ≥ z₀` is not proved here.
* `cap_area`: in spherical coordinates the cap of polar angle at most `arccos z` has area
  `∫₀^{arccos z} 2π sin θ dθ = 2π(1 - z)` for `-1 ≤ z ≤ 1`. That this integral is the
  area of the cap (the area element of the unit sphere is `sin θ dθ dφ`) is not proved here.
* `frustum_area`: `∫_{r₀}^1 2πr √(1 + h²) dr = π(1 - r₀²) √(1 + h²)`.
* `projectedAreaOverPi h = 2(1 - z₀) + (1 - r₀²) √(1 + h²)` is the page's projected area
  divided by `π` for `h ≥ 1`; `projectedArea_eq` writes `π` times it as the cap term plus
  the frustum integral. For `0 ≤ h ≤ 1` projection fixes the cone, so the area divided by
  `π` is `√(1 + h²)`. At `h = 1` the cap formula gives the same answer. For `0 ≤ h < 1` the
  lower limit of the integral is negative, so the cap and frustum construction does not
  apply. For example, `P(0) = 2` while the disk gives `1`.
* `projectedArea_two`: at `h = 2`, `r₀ = 3/5`, `z₀ = 4/5` and the projected area over `π`
  is `2/5 + (16/25)√5 ≈ 1.831`, against `√5 ≈ 2.236` for the cone (the figure's readouts).
* `projectedArea_lt_cone` and `one_lt_projectedArea`: for `h > 1`,
  `1 < projectedAreaOverPi h < √(1 + h²)`. Projection into the unit ball lowers the area
  of the cone, but the result stays above the flat disk, whose area over `π` is `1`.

The identity used for the upper bound is
`√(1 + h²) - P = (h - 1)² (√(1 + h²)(h + 1)² - 2(h² + 1)) / (h² + 1)²`, and the last factor
is positive because `2√(1 + h²) < (h + 1)²` for `h > 1`. The lower bound uses
`1 - r₀² = z₀²`, which gives `P - 1 = (1 - z₀)² + z₀² (√(1 + h²) - 1)`.

The geometric statements of the page (that radial projection onto a closed ball is
`1`-Lipschitz, that the projected cone is a filling, that its area is the cap area plus the
frustum area, and the existence and convex hull theorems of `#statement` and `#hull`) are
not proved here. This file proves only the real-variable calculations listed above.
-/

namespace RicciFlow.MeasureTheory.ConeBallProjection

open Real

/-- The radius `r₀ = (h² - 1)/(h² + 1)` at which the profile `z = h(1 - r)` of the cone with
vertex height `h` meets the unit sphere a second time. It lies in `(0, 1)` when `h > 1` and
is `≤ 0` when `|h| ≤ 1`. The second intersection of the line with the unit sphere lies on
the cone exactly when `|h| ≥ 1`. It is the vertex for `|h| = 1` and lies strictly between
vertex and rim for `|h| > 1`; for `|h| < 1` it lies on the extended line, outside the
profile. -/
noncomputable def exitRadius (h : ℝ) : ℝ := (h ^ 2 - 1) / (h ^ 2 + 1)

/-- The height `z₀ = 2h/(h² + 1)` of the second intersection of the line `z = h(1 - r)`
with the unit sphere. For `h > 1` the cap `z ≥ z₀` of the unit sphere receives the part
of the cone outside the ball; at `h = 1` this cap is the vertex `(0, 1)` alone, of zero
area. For `|h| < 1` no part of the cone lies outside the closed ball, and `z₀` has no such
meaning. -/
noncomputable def exitHeight (h : ℝ) : ℝ := 2 * h / (h ^ 2 + 1)

/-- The page's projected area divided by `π`: `2(1 - z₀) + (1 - r₀²)√(1 + h²)`.
The first term is the cap `z ≥ z₀` (area `2π(1 - z₀)`), the second the frustum
`r₀ ≤ r ≤ 1` of the cone that already lies in the ball. It has this meaning for `h ≥ 1`;
at `h = 1` the cap is the vertex and `P(1) = √2`, the cone area over `π`. For `0 ≤ h < 1` the
lower limit `r₀` is negative and the construction does not apply (`P(0) = 2`, while the
fixed flat disk gives `1`). -/
noncomputable def projectedAreaOverPi (h : ℝ) : ℝ :=
  2 * (1 - exitHeight h) + (1 - exitRadius h ^ 2) * √(1 + h ^ 2)

/-- The integral of the ring density `2πr s` from radius `a` to `1` is `π(1 - a²)s`. -/
theorem integral_ring_density (a s : ℝ) :
    (∫ r in a..1, 2 * π * r * s) = π * (1 - a ^ 2) * s := by
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_id]
  ring

/-- **Area of the cone.** The cone over the unit circle with vertex at height `h` has area
`∫₀¹ 2πr √(1 + h²) dr = π √(1 + h²)`: the ring at radius `r` has circumference `2πr`, and
`√(1 + h²)` is the slant factor of the profile `z = h(1 - r)`. -/
theorem cone_area (h : ℝ) :
    (∫ r in (0 : ℝ)..1, 2 * π * r * √(1 + h ^ 2)) = π * √(1 + h ^ 2) := by
  rw [integral_ring_density]
  ring

/-- **Area of the frustum kept by the projection.** For `h ≥ 1` the part `r₀ ≤ r ≤ 1` of
the cone has area `∫_{r₀}^1 2πr √(1 + h²) dr = π(1 - r₀²)√(1 + h²)`. The integral identity
holds for every real `h`; for `0 ≤ h < 1`, where `r₀ < 0`, the interval `[r₀, 1]` leaves the
profile and the integral is not a frustum area. -/
theorem frustum_area (h : ℝ) :
    (∫ r in exitRadius h..1, 2 * π * r * √(1 + h ^ 2)) =
      π * (1 - exitRadius h ^ 2) * √(1 + h ^ 2) :=
  integral_ring_density _ _

/-- **Intersection with the unit sphere.** At the profile point `x = (r, h(1 - r))`,
`|x|² - 1 = (r - 1)((1 + h²) r + 1 - h²)`. The root `r = 1` is the wire, and the second
root is `r₀ = (h² - 1)/(h² + 1)`. -/
theorem cone_sphere_factor (h r : ℝ) :
    r ^ 2 + h ^ 2 * (1 - r) ^ 2 - 1 = (r - 1) * ((1 + h ^ 2) * r + 1 - h ^ 2) := by
  ring

/-- The point `(r₀, z₀)` lies on the line `z = h(1 - r)`, `z₀ = h(1 - r₀)`, and on the unit
sphere, `r₀² + z₀² = 1`. This second intersection of the line with the unit sphere lies on
the cone exactly when `|h| ≥ 1`. It is the vertex for `|h| = 1` and lies strictly between
vertex and rim for `|h| > 1`. -/
theorem exitPoint_on_cone_and_sphere (h : ℝ) :
    exitHeight h = h * (1 - exitRadius h) ∧ exitRadius h ^ 2 + exitHeight h ^ 2 = 1 := by
  have hu : h ^ 2 + 1 ≠ 0 := by positivity
  constructor
  · rw [exitHeight, exitRadius]
    field_simp
    ring
  · rw [exitHeight, exitRadius]
    field_simp
    ring

/-- **The cone leaves the ball exactly below `r₀`.** For `r < 1` the profile point
`(r, h(1 - r))` has squared norm `> 1` if and only if `r < r₀`. The factor `r - 1` of
`cone_sphere_factor` is negative, which is where `r < 1` is used. -/
theorem one_lt_iff_lt_exitRadius {h r : ℝ} (hr : r < 1) :
    1 < r ^ 2 + h ^ 2 * (1 - r) ^ 2 ↔ r < exitRadius h := by
  have hp : 0 < h ^ 2 + 1 := by positivity
  have hf := cone_sphere_factor h r
  have h1 : 0 < 1 - r := by linarith
  rw [exitRadius, lt_div_iff₀ hp]
  constructor
  · intro H
    by_contra H'
    have H'' := not_lt.mp H'
    nlinarith [mul_nonneg h1.le (sub_nonneg.mpr H'')]
  · intro H
    nlinarith [mul_pos h1 (sub_pos.mpr H)]

/-- **The cone is inside the open ball exactly above `r₀`.** For `r < 1` the profile
point `(r, h(1 - r))` has squared norm `< 1` if and only if `r₀ < r`. -/
theorem lt_one_iff_exitRadius_lt {h r : ℝ} (hr : r < 1) :
    r ^ 2 + h ^ 2 * (1 - r) ^ 2 < 1 ↔ exitRadius h < r := by
  have hp : 0 < h ^ 2 + 1 := by positivity
  have hf := cone_sphere_factor h r
  have h1 : 0 < 1 - r := by linarith
  rw [exitRadius, div_lt_iff₀ hp]
  constructor
  · intro H
    by_contra H'
    have H'' := not_lt.mp H'
    nlinarith [mul_nonneg h1.le (sub_nonneg.mpr H'')]
  · intro H
    nlinarith [mul_pos h1 (sub_pos.mpr H)]

/-- **Low cones stay in the ball.** For `0 ≤ h ≤ 1` every profile point `(r, h(1 - r))`
with `0 ≤ r ≤ 1` has squared norm at most `1`: by `cone_sphere_factor` the value minus one
is `(r - 1)((1 + h²)r + 1 - h²)`, a product of a nonpositive factor (`r ≤ 1`) and a
nonnegative one (`0 ≤ r` and `h² ≤ 1`). So projection into the unit ball changes nothing. -/
theorem cone_le_one_of_le_one {h r : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (r0 : 0 ≤ r) (r1 : r ≤ 1) :
    r ^ 2 + h ^ 2 * (1 - r) ^ 2 ≤ 1 := by
  have hh : h ^ 2 ≤ 1 := by nlinarith
  have hL : 0 ≤ (1 + h ^ 2) * r + 1 - h ^ 2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr r1) hL, cone_sphere_factor h r]

/-- **The ray turns monotonically.** For `h > 0` the ratio `r / (h(1 - r))`, the tangent of
the angle from the vertical axis to the ray through the profile point `(r, h(1 - r))`, is
strictly increasing on `[0, 1)`. Distinct profile points lie on distinct rays, so the
radial projection is injective on the outside part. -/
theorem ray_strictMonoOn {h : ℝ} (hh : 0 < h) :
    StrictMonoOn (fun r : ℝ => r / (h * (1 - r))) (Set.Ico 0 1) := by
  intro a ha b hb hab
  have hda : 0 < h * (1 - a) := mul_pos hh (by linarith [ha.2])
  have hdb : 0 < h * (1 - b) := mul_pos hh (by linarith [hb.2])
  change a / (h * (1 - a)) < b / (h * (1 - b))
  rw [div_lt_div_iff₀ hda hdb]
  nlinarith [mul_pos hh (sub_pos.mpr hab)]

/-- **Cap integral.** For `-1 ≤ z ≤ 1`, `∫₀^{arccos z} 2π sin θ dθ = 2π(1 - z)`. With the
area element `sin θ dθ dφ` of the unit sphere this is the area of the cap of height
coordinate at least `z` (that reading is not proved here). The hypotheses give
`cos (arccos z) = z`. -/
theorem cap_area {z : ℝ} (hz₀ : -1 ≤ z) (hz₁ : z ≤ 1) :
    (∫ θ in (0 : ℝ)..arccos z, 2 * π * sin θ) = 2 * π * (1 - z) := by
  rw [intervalIntegral.integral_const_mul, integral_sin, cos_zero, cos_arccos hz₀ hz₁]

/-- **The projected area.** `π` times `projectedAreaOverPi h` is the cap term `2π(1 - z₀)`
plus the frustum integral `∫_{r₀}^1 2πr √(1 + h²) dr`. -/
theorem projectedArea_eq (h : ℝ) :
    π * projectedAreaOverPi h =
      2 * π * (1 - exitHeight h) + (∫ r in exitRadius h..1, 2 * π * r * √(1 + h ^ 2)) := by
  rw [frustum_area, projectedAreaOverPi]
  ring

/-- **The figure's values at height `2`.** `r₀ = 3/5`, `z₀ = 4/5` and the projected area
over `π` is `2/5 + (16/25)√5 ≈ 1.831`; the cone has `√5 ≈ 2.236`. -/
theorem projectedArea_two :
    exitRadius 2 = 3 / 5 ∧ exitHeight 2 = 4 / 5 ∧
      projectedAreaOverPi 2 = 2 / 5 + 16 / 25 * √5 := by
  have hr : exitRadius 2 = 3 / 5 := by norm_num [exitRadius]
  have hz : exitHeight 2 = 4 / 5 := by norm_num [exitHeight]
  refine ⟨hr, hz, ?_⟩
  rw [projectedAreaOverPi, hr, hz]
  norm_num

/-- For `h > 1`, `2√(1 + h²) < (h + 1)²`: square both sides, `4(1 + h²) < (h + 1)⁴`. -/
theorem two_sqrt_lt_sq {h : ℝ} (hh : 1 < h) : 2 * √(1 + h ^ 2) < (h + 1) ^ 2 := by
  have h4 : √(1 + h ^ 2) < (h + 1) ^ 2 / 2 := by
    rw [sqrt_lt' (by positivity)]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < h - 1) (by positivity : (0 : ℝ) < h ^ 3),
      mul_pos (by linarith : (0 : ℝ) < h - 1) (by positivity : (0 : ℝ) < h)]
  linarith

/-- **Projection lowers the area.** For `h > 1`, `projectedAreaOverPi h < √(1 + h²)`.
Writing `s = √(1 + h²)`, one has
`s - P = (h - 1)²(s(h + 1)² - 2(h² + 1))/(h² + 1)²`; here `h ≠ 1` makes `(h - 1)² > 0`, and
`s(h + 1)² - 2(h² + 1) = s((h + 1)² - 2s) > 0` by `two_sqrt_lt_sq`. -/
theorem projectedArea_lt_cone {h : ℝ} (hh : 1 < h) :
    projectedAreaOverPi h < √(1 + h ^ 2) := by
  set s := √(1 + h ^ 2) with hs_def
  have hs2 : s ^ 2 = 1 + h ^ 2 := sq_sqrt (by positivity)
  have hs0 : 0 < s := sqrt_pos.mpr (by positivity)
  have hu : 0 < h ^ 2 + 1 := by positivity
  have hkey : s - projectedAreaOverPi h =
      (h - 1) ^ 2 * (s * (h + 1) ^ 2 - 2 * (h ^ 2 + 1)) / (h ^ 2 + 1) ^ 2 := by
    rw [projectedAreaOverPi, exitHeight, exitRadius, ← hs_def]
    field_simp
    ring
  have hlt : 2 * s < (h + 1) ^ 2 := two_sqrt_lt_sq hh
  have hnum : 0 < s * (h + 1) ^ 2 - 2 * (h ^ 2 + 1) := by
    nlinarith [mul_lt_mul_of_pos_left hlt hs0]
  have hpos : 0 < s - projectedAreaOverPi h := by
    rw [hkey]
    exact div_pos (mul_pos (pow_pos (by linarith) 2) hnum) (by positivity)
  linarith

/-- **The projected cone still exceeds the flat disk.** For `h > 1`,
`1 < projectedAreaOverPi h`. Using `1 - r₀² = z₀²` (`exitPoint_on_cone_and_sphere`),
`P - 1 = (1 - z₀)² + z₀²(√(1 + h²) - 1)`, and `z₀ > 0`, `√(1 + h²) > 1` since `h > 1`. -/
theorem one_lt_projectedArea {h : ℝ} (hh : 1 < h) :
    1 < projectedAreaOverPi h := by
  obtain ⟨-, hsph⟩ := exitPoint_on_cone_and_sphere h
  have hz : 0 < exitHeight h := div_pos (by linarith) (by positivity)
  have hs : 1 < √(1 + h ^ 2) := by
    rw [lt_sqrt zero_le_one]
    nlinarith
  have hkey : projectedAreaOverPi h =
      1 + (1 - exitHeight h) ^ 2 + exitHeight h ^ 2 * (√(1 + h ^ 2) - 1) := by
    rw [projectedAreaOverPi, show 1 - exitRadius h ^ 2 = exitHeight h ^ 2 by linarith]
    ring
  rw [hkey]
  nlinarith [sq_nonneg (1 - exitHeight h), mul_pos (pow_pos hz 2) (sub_pos.mpr hs)]

end RicciFlow.MeasureTheory.ConeBallProjection
