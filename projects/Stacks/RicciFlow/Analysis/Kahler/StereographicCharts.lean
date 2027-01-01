/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Basic

/-! # Two stereographic charts of the round unit sphere

Source: Differential Geometry Stacks Project, *Foundations · Kähler–Ricci flow*,
"Two charts on a shrinking sphere" (`foundations/kahler-ricci-flow/projective-line.html`,
anchors `#infinity`, `#same-point`, `#projected-speed`, `#inverse-jacobian`, `#area`,
`#opposite-cap`, `#cap-in-time`, `#radius-versus-time`).

Write `z = x + i y` and `D = 1 + x² + y²`. Projection from the south pole `S = (0, 0, -1)`
identifies the plane with the unit sphere minus `S` through
`P(x, y) = (2x / D, 2y / D, (1 - x² - y²) / D)`. We check:

* `P(x, y)` lies on the unit sphere, and `z = (X + iY) / (1 + H)` inverts `P` off `S`;
* the north-pole chart `w = (X - iY) / (1 - H)` satisfies `z w = 1` off both poles, so the
  chart change `z = 1 / w` is holomorphic; in that chart `P = (2u, -2v, |w|² - 1) / (1 + |w|²)`;
* along a chart line with velocity `V = (v₁, v₂)` the spherical velocity is
  `(2V / D - 4 b p / D², -4 b / D²)` with `b = p · V`, of squared length `4 |V|² / D²`;
  hence the round metric is `g = 4 / D² (dx² + dy²)`;
* the coefficient `4 / (1 + |z|²)²` times `|dz/dw|² = |w|⁻⁴` equals `4 / (1 + |w|²)²`,
  the same formula in the second chart;
* for a radius `R ≥ 0` the disk `|z| ≤ R` has round area `A(R) = 4π R² / (1 + R²)`, and for
  `R > 0` the opposite caps give `A(R) + A(1/R) = 4π`;
* under Ricci flow `g(t) = (1 - 2t) g`, `t < 1/2` (so that `g(t)` is a Riemannian metric), the
  same coordinate disk has area `(1 - 2t) A(R)`, so it keeps the fraction `R² / (1 + R²)` of the
  total area `4π (1 - 2t)`.

In Lean, `capArea R` and `flowCapArea t R` are oriented interval integrals `∫ r in 0..R`.
The formula for `capArea R` holds for every real `R`; the reciprocal identity requires `R ≠ 0`;
the scaling identity `flowCapArea t R = (1 - 2t) capArea R` holds for every real `t` and `R`;
the area fraction is stated for `t < 1/2`, when the sphere has positive area (at `t = 1/2` both
areas vanish and the ratio is undefined). The integrals are disk areas only
for a radius `R ≥ 0`: at `R = -1` the oriented integral is `2π`, while the set `|z| ≤ -1` is
empty.

The site also offers an unlinked file `RoundProjectiveLine.lean` with real-coordinate versions
of several of these identities; this module states them with the complex charts, the
derivative of the parametrization and the full area integral.
-/

namespace RicciFlow.Analysis.StereographicCharts

/-- The denominator `D = 1 + x² + y² = 1 + |z|²` of inverse stereographic projection.
It is at least `1`, so every division by it below is harmless. -/
noncomputable def denom (x y : ℝ) : ℝ := 1 + x ^ 2 + y ^ 2

/-- Inverse stereographic projection from the south pole `S = (0, 0, -1)`:
`P(x, y) = (2x / D, 2y / D, (1 - x² - y²) / D)`. The point `z = 0` goes to the north pole
`(0, 0, 1)` and the unit circle `|z| = 1` to the equator `H = 0`. -/
noncomputable def inverseProjection (x y : ℝ) : ℝ × ℝ × ℝ :=
  (2 * x / denom x y, 2 * y / denom x y, (1 - x ^ 2 - y ^ 2) / denom x y)

/-- The first chart `z = (X + iY) / (1 + H)`: the line from `S` through `(X, Y, H)` meets the
equatorial plane at `z`. It is meaningful for `H ≠ -1` (Lean returns `0` at `S`). -/
noncomputable def southChart (X Y H : ℝ) : ℂ := (X + Y * Complex.I) / (1 + H)

/-- The second chart `w = (X - iY) / (1 - H)`, projection from the north pole followed by the
reflection `v ↦ -v`. The sign makes the chart change holomorphic. It is meaningful for `H ≠ 1`. -/
noncomputable def northChart (X Y H : ℝ) : ℂ := (X - Y * Complex.I) / (1 - H)

/-- The velocity of `t ↦ P(p + tV)` at `t = 0`, for `p = (x, y)` and `V = (v₁, v₂)`. With
`b = p · V = x v₁ + y v₂`, so that `D` has derivative `2b`, it is
`(2V / D - 4 b p / D², -4 b / D²)`. -/
noncomputable def projectedVelocity (x y v₁ v₂ : ℝ) : ℝ × ℝ × ℝ :=
  (2 * v₁ / denom x y - 4 * (x * v₁ + y * v₂) * x / denom x y ^ 2,
    2 * v₂ / denom x y - 4 * (x * v₁ + y * v₂) * y / denom x y ^ 2,
    -4 * (x * v₁ + y * v₂) / denom x y ^ 2)

/-- The coefficient `4 / (1 + |z|²)²` of the round metric `g = 4 / D² (dx² + dy²)` of the
unit sphere in a stereographic chart. The factor `4` gives total area `4π`. -/
noncomputable def roundDensity (z : ℂ) : ℝ := 4 / (1 + ‖z‖ ^ 2) ^ 2

/-- The round area `A(R)` of the cap over the disk `|z| ≤ R`, for a radius `R ≥ 0`: in polar
coordinates the Euclidean element `r dr dθ` times the density `4 / (1 + r²)²`, integrated over
`θ` (factor `2π`) and over `0 ≤ r ≤ R`. For `R < 0` this is the oriented integral `∫ r in 0..R`,
a signed integration limit, not the area of a disk. -/
noncomputable def capArea (R : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..R, 2 * Real.pi * r * (4 / (1 + r ^ 2) ^ 2)

/-- The area of the same coordinate cap for the metric `(1 - 2t) g` at time `t` of Ricci flow
`∂g/∂t = -2 Ric` started at the unit sphere: the density is multiplied by `1 - 2t`. It is an
area for `R ≥ 0` and `t < 1/2`; for other values it is the same oriented integral. -/
noncomputable def flowCapArea (t R : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..R, 2 * Real.pi * r * ((1 - 2 * t) * (4 / (1 + r ^ 2) ^ 2))

/-- The denominator `1 + x² + y²` is positive. -/
theorem denom_pos (x y : ℝ) : 0 < denom x y := by
  unfold denom; positivity

/-- The real part of the first chart is `X / (1 + H)`. -/
theorem southChart_re (X Y H : ℝ) : (southChart X Y H).re = X / (1 + H) := by
  have h : (1 + (H : ℂ)) = ((1 + H : ℝ) : ℂ) := by push_cast; ring
  rw [southChart, h, Complex.div_ofReal_re]
  simp

/-- The imaginary part of the first chart is `Y / (1 + H)`. -/
theorem southChart_im (X Y H : ℝ) : (southChart X Y H).im = Y / (1 + H) := by
  have h : (1 + (H : ℂ)) = ((1 + H : ℝ) : ℂ) := by push_cast; ring
  rw [southChart, h, Complex.div_ofReal_im]
  simp

/-- Every point `P(x, y)` lies on the unit sphere:
`(2x)² + (2y)² + (1 - x² - y²)² = (1 + x² + y²)²`. No hypothesis is needed. -/
theorem inverseProjection_mem_sphere (x y : ℝ) :
    (inverseProjection x y).1 ^ 2 + (inverseProjection x y).2.1 ^ 2 +
      (inverseProjection x y).2.2 ^ 2 = 1 := by
  have hD := denom_pos x y
  simp only [inverseProjection]
  unfold denom at *
  field_simp
  ring

/-- The first chart inverts `P` away from the south pole. The sphere equation `hS` gives
`x² + y² = (1 - H) / (1 + H)`, hence `D = 2 / (1 + H)`; `hH` makes the chart defined. -/
theorem inverseProjection_southChart {X Y H : ℝ} (hS : X ^ 2 + Y ^ 2 + H ^ 2 = 1)
    (hH : H ≠ -1) :
    inverseProjection (southChart X Y H).re (southChart X Y H).im = (X, Y, H) := by
  have ha : 1 + H ≠ 0 := fun h => hH (by linarith)
  have hD : denom (X / (1 + H)) (Y / (1 + H)) = 2 / (1 + H) := by
    unfold denom
    field_simp
    linear_combination hS
  rw [southChart_re, southChart_im]
  simp only [inverseProjection, hD, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · field_simp
  · field_simp
  · field_simp
    linear_combination (-1) * hS

/-- Off both poles the two charts satisfy `z w = 1`: the product is
`(X² + Y²) / (1 - H²)`, which is `1` by the sphere equation `hS`. `hN` and `hSo` keep both
denominators nonzero. Thus the chart change `z = 1 / w` is holomorphic. -/
theorem southChart_mul_northChart {X Y H : ℝ} (hS : X ^ 2 + Y ^ 2 + H ^ 2 = 1)
    (hN : H ≠ 1) (hSo : H ≠ -1) : southChart X Y H * northChart X Y H = 1 := by
  have h1 : (1 + (H : ℂ)) ≠ 0 := by
    norm_cast
    intro h
    exact hSo (by linarith)
  have h2 : (1 - (H : ℂ)) ≠ 0 := by
    norm_cast
    intro h
    exact hN (by linarith)
  have hC : (X : ℂ) ^ 2 + (Y : ℂ) ^ 2 = 1 - (H : ℂ) ^ 2 := by
    exact_mod_cast (by linarith : X ^ 2 + Y ^ 2 = 1 - H ^ 2)
  rw [southChart, northChart, div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero h1 h2)]
  linear_combination hC - (Y : ℂ) ^ 2 * Complex.I_sq

/-- The point with first coordinate `z = 1 / w` is
`P = (2u, -2v, |w|² - 1) / (1 + |w|²)` with `w = u + iv`: the north-chart formula. As `w → 0`
this tends to the south pole, the point missing from the first chart. `hw : w ≠ 0` is needed. -/
theorem inverseProjection_inv {w : ℂ} (hw : w ≠ 0) :
    inverseProjection w⁻¹.re w⁻¹.im =
      (2 * w.re / (1 + ‖w‖ ^ 2), -2 * w.im / (1 + ‖w‖ ^ 2),
        (‖w‖ ^ 2 - 1) / (1 + ‖w‖ ^ 2)) := by
  have hn : 0 < w.re * w.re + w.im * w.im := by
    rw [← Complex.normSq_apply]
    exact Complex.normSq_pos.mpr hw
  rw [Complex.inv_re, Complex.inv_im, Complex.sq_norm, Complex.normSq_apply]
  generalize w.re = a at *
  generalize w.im = b at *
  have e : a * a + b * b = a ^ 2 + b ^ 2 := by ring
  rw [e] at hn ⊢
  have hn' : a ^ 2 + b ^ 2 ≠ 0 := hn.ne'
  have hD : denom (a / (a ^ 2 + b ^ 2)) (-b / (a ^ 2 + b ^ 2)) =
      (a ^ 2 + b ^ 2 + 1) / (a ^ 2 + b ^ 2) := by
    unfold denom
    rw [div_pow, div_pow, neg_sq, eq_div_iff hn']
    field_simp
    ring
  have hD1 : a ^ 2 + b ^ 2 + 1 ≠ 0 := by positivity
  simp only [inverseProjection, hD, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Along the chart line `t ↦ (x + t v₁, y + t v₂)` the point `P` has velocity
`projectedVelocity x y v₁ v₂` at `t = 0` (quotient rule with `D' = 2b`). -/
theorem hasDerivAt_inverseProjection (x y v₁ v₂ : ℝ) :
    HasDerivAt (fun t : ℝ => inverseProjection (x + t * v₁) (y + t * v₂))
      (projectedVelocity x y v₁ v₂) 0 := by
  have hx : HasDerivAt (fun t : ℝ => x + t * v₁) v₁ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v₁).const_add x
  have hy : HasDerivAt (fun t : ℝ => y + t * v₂) v₂ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v₂).const_add y
  have hD : HasDerivAt (fun t : ℝ => denom (x + t * v₁) (y + t * v₂))
      (2 * (x * v₁ + y * v₂)) 0 := by
    have h := (((hasDerivAt_pow 2 (x + 0 * v₁)).comp 0 hx).const_add 1).add
      ((hasDerivAt_pow 2 (y + 0 * v₂)).comp 0 hy)
    exact h.congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_mul, add_zero]; ring)
  have hD0 : denom (x + 0 * v₁) (y + 0 * v₂) ≠ 0 := (denom_pos _ _).ne'
  have h0 : denom (x + 0 * v₁) (y + 0 * v₂) = denom x y := by simp
  have hpos := denom_pos x y
  refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ ?_)
  · convert (hx.const_mul 2).fun_div hD hD0 using 1
    rw [h0]
    simp only [zero_mul, add_zero]
    field_simp
    ring
  · convert (hy.const_mul 2).fun_div hD hD0 using 1
    rw [h0]
    simp only [zero_mul, add_zero]
    field_simp
    ring
  · have hN : HasDerivAt (fun t : ℝ => 1 - (x + t * v₁) ^ 2 - (y + t * v₂) ^ 2)
        (-(2 * (x * v₁ + y * v₂))) 0 := by
      have h := (((hasDerivAt_pow 2 (x + 0 * v₁)).comp 0 hx).const_sub 1).sub
        ((hasDerivAt_pow 2 (y + 0 * v₂)).comp 0 hy)
      exact h.congr_deriv
        (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_mul, add_zero]; ring)
    convert hN.fun_div hD hD0 using 1
    rw [h0]
    simp only [zero_mul, add_zero]
    unfold denom at *
    field_simp
    ring

/-- The squared length of the spherical velocity is `4 (v₁² + v₂²) / D²`. The cross terms give
`-16 b² / D³`, cancelled by `16 b² (x² + y² + 1) / D⁴`. So the round metric in the chart is
`4 / D² (dx² + dy²)`. -/
theorem projectedVelocity_sq (x y v₁ v₂ : ℝ) :
    (projectedVelocity x y v₁ v₂).1 ^ 2 + (projectedVelocity x y v₁ v₂).2.1 ^ 2 +
        (projectedVelocity x y v₁ v₂).2.2 ^ 2 =
      4 * (v₁ ^ 2 + v₂ ^ 2) / denom x y ^ 2 := by
  have hD := denom_pos x y
  simp only [projectedVelocity]
  unfold denom at *
  field_simp
  ring

/-- The density at `z = x + iy` is `4 / D²`, the coefficient found by `projectedVelocity_sq`. -/
theorem roundDensity_eq (x y : ℝ) :
    roundDensity (x + y * Complex.I) = 4 / denom x y ^ 2 := by
  rw [roundDensity, Complex.sq_norm, Complex.normSq_add_mul_I, denom]
  ring

/-- Chart change for the metric. The map `w ↦ z = 1 / w` has derivative `-w⁻²`, so
`|dz|² = |w|⁻⁴ |dw|²`, and the pulled-back coefficient `4 / (1 + |w|⁻²)² · |w|⁻⁴` equals
`4 / (1 + |w|²)²`: the same formula in the second chart, smooth at `w = 0`. `hw` is needed for
the derivative and for `|w|⁻¹`. -/
theorem roundDensity_inv_mul {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt (fun u : ℂ => u⁻¹) (-(w ^ 2)⁻¹) w ∧
      roundDensity w⁻¹ * ‖-(w ^ 2)⁻¹‖ ^ 2 = roundDensity w := by
  refine ⟨hasDerivAt_inv hw, ?_⟩
  have hr : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [roundDensity, roundDensity]
  simp only [norm_neg, norm_inv, norm_pow]
  field_simp
  ring

/-- The cap over `|z| ≤ R` has area `4π R² / (1 + R²)`, a fraction `R² / (1 + R²)` of `4π`.
The primitive of `2π r · 4 / (1 + r²)²` is `-4π / (1 + r²)`. -/
theorem capArea_eq (R : ℝ) : capArea R = 4 * Real.pi * R ^ 2 / (1 + R ^ 2) := by
  have hd (r : ℝ) : 0 < 1 + r ^ 2 := by positivity
  have hF (r : ℝ) : HasDerivAt (fun s : ℝ => -(4 * Real.pi) / (1 + s ^ 2))
      (2 * Real.pi * r * (4 / (1 + r ^ 2) ^ 2)) r := by
    have h := (hasDerivAt_pow 2 r).const_add 1
    exact ((hasDerivAt_const r (-(4 * Real.pi))).fun_div h (hd r).ne').congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_mul]; field_simp; ring)
  have hc : Continuous (fun r : ℝ => 2 * Real.pi * r * (4 / (1 + r ^ 2) ^ 2)) :=
    (by fun_prop : Continuous (fun r : ℝ => 2 * Real.pi * r)).mul
      (continuous_const.div (by fun_prop) (fun r => (pow_pos (hd r) 2).ne'))
  rw [capArea, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hF r)
    (hc.intervalIntegrable _ _)]
  have := hd R
  field_simp
  ring

/-- For `R > 0` the opposite caps `|z| ≤ R` and `|w| ≤ 1 / R` share a latitude and fill the
sphere: `A(R) + A(1/R) = 4π`. The algebraic identity holds for every `R ≠ 0`; the hypothesis
`R ≠ 0` is used to clear `R⁻¹`. -/
theorem capArea_add_capArea_inv {R : ℝ} (hR : R ≠ 0) :
    capArea R + capArea R⁻¹ = 4 * Real.pi := by
  rw [capArea_eq, capArea_eq]
  have h1 : 0 < 1 + R ^ 2 := by positivity
  have h2 : 0 < 1 + R⁻¹ ^ 2 := by positivity
  field_simp
  ring

/-- Scaling the metric by `1 - 2t` scales the area of every coordinate cap by `1 - 2t`. -/
theorem flowCapArea_eq (t R : ℝ) : flowCapArea t R = (1 - 2 * t) * capArea R := by
  rw [flowCapArea, capArea, ← intervalIntegral.integral_const_mul]
  congr 1
  ext r
  ring

/-- For `t < 1/2` the cap `|z| ≤ R` keeps the fraction `R² / (1 + R²)` of the total area
`4π (1 - 2t)` of the shrinking sphere. The hypothesis `t < 1/2` makes `1 - 2t` positive. -/
theorem flowCapArea_div {t : ℝ} (ht : t < 1 / 2) (R : ℝ) :
    flowCapArea t R / (4 * Real.pi * (1 - 2 * t)) = R ^ 2 / (1 + R ^ 2) := by
  have hc : 0 < 1 - 2 * t := by linarith
  have hd : 0 < 1 + R ^ 2 := by positivity
  rw [flowCapArea_eq, capArea_eq]
  field_simp

end RicciFlow.Analysis.StereographicCharts
