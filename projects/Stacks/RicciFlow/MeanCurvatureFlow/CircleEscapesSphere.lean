/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Real.Sqrt

/-! # A shrinking circle escapes a shrinking sphere in `ℝ³`

Source: Differential Geometry Stacks Project, Mean Curvature Flow, heat balls (#inside).

Mean curvature flow is `∂ₜF = H`, where `H` is the trace of the second fundamental form (no
factor `1/m`). With this normalization, for `m ≥ 1` and `r₀ > 0`, a round `m`-sphere of initial
radius `r₀` moves by `r(t)² = r₀² - 2 m t` and becomes extinct at `t = r₀² / (2m)` (for the
derivative of this radius law in codimension one, see the sphere calculation
`RicciFlow.MeanCurvatureFlow.CylinderShrinker.hasDerivAt_shrinkingSphere`, which this file
does not import). A round circle in a plane of `ℝ³` has its mean curvature vector in that
plane, pointing to the centre with length `1/r`, so it shrinks by the curve law `m = 1`.
Both objects below have `m ≥ 1` and positive initial radius.

In `ℝ³` take

* the round **circle** (a curve, `m = 1`, codimension two) of initial radius `a`, centred at
  the origin in the plane `span{e₀, e₁}`: its squared radius is `a² - 2t`, extinct at `a² / 2`;
* the round **sphere** (a surface, `m = 2`, codimension one) of initial radius `R`, centred at
  the origin: its squared radius is `R² - 4t`, extinct at `R² / 4`.

Suppose `R / √2 < a < R`. At `t = 0` the circle lies strictly inside the ball bounded by the
sphere. The two squared radii are equal when `a² - 2t = R² - 4t`, that is at the contact time
`t* = (R² - a²) / 2`, and the common squared radius there is
`a² - (R² - a²) = 2a² - R²`. Then:

* `t* > 0` because `a < R`;
* `2a² - R² > 0`, so both flows are still alive at `t*`, because `a > R / √2`;
* `t* < R² / 4` (the sphere's extinction time), again because `2a² > R²`;
* `R² / 4 ≤ a² / 2` (the sphere dies no later than the circle), again because `2a² > R²`;
* for `t* < t < R² / 4`, the circle's squared radius `a² - 2t` exceeds the sphere's
  `R² - 4t > 0`: the circle has left the ball.

The two objects have different dimensions (a curve and a surface). So the avoidance principle
for hypersurfaces does not extend to this pair: an initially enclosed curve crosses the sphere.
The hypothesis `a > R / √2` is sharp. For `0 < a < R`, there is a time `t > 0` with
`0 < R² - 4t < a² - 2t` if and only if `R / √2 < a`: the two strict inequalities force
`t* < t < R² / 4`, hence `R² < 2a²`. At equality `R² = 2a²` the contact time and both
extinction times coincide, `t* = R² / 4 = a² / 2`, and the common radius there is zero. For
`a = R / 2` the contact time is `3R² / 8`, later than the circle's extinction time `R² / 8`, so
the circle vanishes inside.
(Plain-text extraction of the page drops the square root and shows "`R/2 < a < R`"; the
source has `R/√2`.)

Scope. This file proves only the scalar statement `circle_escapes_sphere` about the two
squared-radius functions `a² - 2t` and `R² - 4t`. The radius laws are assumed in its
interpretation; it does not prove the circle flow in `ℝ³`. The sphere law is the calculation
`hasDerivAt_shrinkingSphere` with `m = 2`. The circle law in codimension two (`m = 1` inside
`ℝ³`) is not formalized here; this file imports only Mathlib.
-/

namespace RicciFlow.MeanCurvatureFlow.CircleEscapesSphere

/-- From `R / √2 < a < R` we get `a > 0` and `R² < 2 a²`. The first hypothesis gives
`R < √2 a`; with `a < R` this forces `(√2 - 1) a > 0`, so `a > 0`; then `0 < R < √2 a` and
squaring uses `√2² = 2`. -/
theorem pos_and_sq_lt_of_div_sqrt_two_lt {R a : ℝ} (ha : R / Real.sqrt 2 < a) (haR : a < R) :
    0 < a ∧ R ^ 2 < 2 * a ^ 2 := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hs1 : 1 < Real.sqrt 2 := Real.one_lt_sqrt_two
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h1 : R < a * Real.sqrt 2 := (div_lt_iff₀ hs).mp ha
  have ha0 : 0 < a := by nlinarith
  refine ⟨ha0, ?_⟩
  have hR : 0 < R := ha0.trans haR
  calc R ^ 2 < (a * Real.sqrt 2) ^ 2 := by gcongr
    _ = 2 * a ^ 2 := by rw [mul_pow, hs2]; ring

/-- **A shrinking circle escapes a shrinking sphere.** Let `R / √2 < a < R`. Under mean
curvature flow `∂ₜF = H` in `ℝ³`, the circle of initial radius `a` has squared radius `a² - 2t`
and the sphere of initial radius `R` has squared radius `R² - 4t`; these radius laws are the
interpretation and are not proved here. The statement concerns only these two functions. Put
`t* = (R² - a²) / 2`. Then

* `0 < t*` (uses `a < R`), `t* < R² / 4` and `R² / 4 ≤ a² / 2` (use `a > R / √2`);
* at `t*` both squared radii equal `2a² - R²`, which is positive (uses `a > R / √2`);
* before `t*` the circle is strictly inside the sphere: `a² - 2t < R² - 4t`;
* for `t* < t < R² / 4` the sphere is still alive, `R² - 4t > 0`, and the circle is strictly
  outside it: `R² - 4t < a² - 2t`. -/
theorem circle_escapes_sphere {R a : ℝ} (ha : R / Real.sqrt 2 < a) (haR : a < R) :
    0 < (R ^ 2 - a ^ 2) / 2 ∧ (R ^ 2 - a ^ 2) / 2 < R ^ 2 / 4 ∧ R ^ 2 / 4 ≤ a ^ 2 / 2 ∧
    a ^ 2 - 2 * ((R ^ 2 - a ^ 2) / 2) = 2 * a ^ 2 - R ^ 2 ∧
    R ^ 2 - 4 * ((R ^ 2 - a ^ 2) / 2) = 2 * a ^ 2 - R ^ 2 ∧ 0 < 2 * a ^ 2 - R ^ 2 ∧
    (∀ t : ℝ, t < (R ^ 2 - a ^ 2) / 2 → a ^ 2 - 2 * t < R ^ 2 - 4 * t) ∧
    ∀ t : ℝ, (R ^ 2 - a ^ 2) / 2 < t → t < R ^ 2 / 4 →
      0 < R ^ 2 - 4 * t ∧ R ^ 2 - 4 * t < a ^ 2 - 2 * t := by
  obtain ⟨ha0, hsq⟩ := pos_and_sq_lt_of_div_sqrt_two_lt ha haR
  have hlt : a ^ 2 < R ^ 2 := by gcongr
  refine ⟨by linarith, by linarith, by linarith, by ring, by ring, by linarith,
    fun t ht => by linarith, fun t ht1 ht2 => ⟨by linarith, by linarith⟩⟩

end RicciFlow.MeanCurvatureFlow.CircleEscapesSphere
