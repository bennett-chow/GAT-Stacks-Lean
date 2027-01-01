/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # A disk cut by a line: the chord and the arc as rates of change of area

Source: Differential Geometry Stacks Project, Geometric Measure Theory, Chapter 5 §6,
"Cutting by a ball", page `/geometric-measure-theory/ball-cut.html`: the section `#chord`,
its figure `#chord-arc`, the boxed item `#rates`, the fold-out `#formula`
("Calculate the two lengths and the area") and the fold-out `#exceptional`
("What can fail at a single radius?").

Fix a radius `r > 0` and a position `-r < b < r` of a vertical line, which then meets the
circle in two points; the formulas below also hold at tangency, `b = ±r`. Let `A(b, r)` be the
area of the part of the disk `{x² + y² < r²}` to the left of the line, `{x < b}`. Put
`α = arccos (-b / r)`: for `-r ≤ b ≤ r` this is the angle at the center, measured from the
negative horizontal axis, to the upper intersection point `(b, √(r² - b²))`, so
`cos α = -b / r` and `sin α = √(r² - b²) / r`, and the retained area is
`r² α + b √(r² - b²)`. On the page, the boundary of
the region inside the disk consists of the chord, of length `2 r sin α`, and the circular arc, of
length `2 r α`. Here `A`, `α` and the lengths `2 r sin α` and `2 r α` are the page's formulas: that
`A` is the Lebesgue measure of the region, that its boundary is the chord and the arc, and that
these are their lengths are not proved here. We define `A` by the sector-minus-triangle formula
`A(b, r) = r² (α - sin α cos α)` (`cutArea`) and prove:

* the closed form `A = r² α + b √(r² - b²)` and the chord length `2 r sin α = 2 √(r² - b²)`
  for `-r ≤ b ≤ r` (`cutArea_eq_closedForm`, `chord_eq`, `cos_halfAngle`);
* slicing: `x ↦ x √(r² - x²) + r² arcsin (x / r)` has derivative `2 √(r² - x²)` (the length of
  the vertical slice) for `|x| < r`, and `∫_{-r}^{b} 2 √(r² - x²) dx = A(b, r)` for
  `-r ≤ b ≤ r` (`hasDerivAt_sliceAntideriv`, `integral_slice_eq_cutArea`); so the formula for
  `A` agrees with the integral of the slice lengths (that this integral is the Lebesgue measure
  of the planar region is Cavalieri's principle, not proved here);
* the rates of the boxed item `#rates`: for `-r < b < r`, `∂_b A = 2 √(r² - b²)` (the chord)
  and `∂_r A = 2 r α` (the arc) (`hasDerivAt_cutArea_line`, `hasDerivAt_cutArea_radius`);
* the reflected (right) part: `A(-b, r) = π r² - A(b, r)`, `π - α` is the half-angle of the
  complementary arc, and the right part has rates `-2 √(r² - b²)` and `2 r (π - α)`
  (`cutArea_neg`, `pi_sub_halfAngle`, `hasDerivAt_rightArea_line`,
  `hasDerivAt_rightArea_radius`).

So, in the page's reading, moving the line changes the area at the rate of the chord, while
enlarging the disk changes it at the rate of the arc: the new boundary created by cutting with
the circle is the arc.

The figure `#chord-arc` draws the unit disk cut by the line at `b = -0.32 = -8/25` (read from the
figure's title and its drawn line; the parameter is not printed on the page). There
`α = arccos (8/25) ≈ 1.2451`, and `widget_values` proves the exact values
`2 sin α = 2 √561 / 25 ∈ (1.894, 1.896)` (consistent with the readout "Chord 1.895") and
`A = arccos (8/25) - 8 √561 / 625`. The numerical readouts "Arc 2.490" and "Area 0.942" need
numerical bounds for `arccos (8/25)`; they are not proved here.

The fold-out `#exceptional` takes `E = B_R(p)`, so that `v(s) = |E ∩ B_s| = ω min (s, R)ⁿ`. We prove
that at `s = R` the left derivative is `n ω Rⁿ⁻¹` and the right derivative is `0`
(`hasDerivWithinAt_ballVolume_Iic`, `hasDerivWithinAt_ballVolume_Ici`), so `v` is not differentiable
at `R` when `ω > 0`, `R > 0`, `n ≥ 1` (`not_differentiableAt_ballVolume`). This is the scalar half
of `#exceptional`: `v'(R)` does not exist, so `v' = a` cannot hold at every radius. The other half
is not proved here: for the open representative `a(R) = 0` and `μ(B_R) = 0` while
`P(E ∩ B_R) = n ω Rⁿ⁻¹`, so the page's cutting formula `P(E ∩ B_r) = μ(B_r) + a(r)` fails at
`r = R`; likewise the closed-representative remark and the claim that the perimeter measure is
carried by `∂B_R`. The measure-theoretic statements of the boxed item `#cut` (absolute continuity of
`v`, `v' = a` almost everywhere, the perimeter of `E ∩ B_r`, the flux balance) are not proved here.
-/

namespace RicciFlow.MeasureTheory.ChordArcRates

open Real Filter Topology

/-- The half-angle `α = arccos (-b / r)` of the retained arc for the part of the disk of radius `r`
about the origin lying to the left of the vertical line `x = b`. It is the angle at the center from
the negative horizontal axis to the upper intersection point; for `-r ≤ b ≤ r` and `r > 0` it lies
in `[0, π]`, the page's arc length is `2 r α` and its chord length is `2 r sin α`. -/
noncomputable def halfAngle (b r : ℝ) : ℝ := Real.arccos (-b / r)

/-- The area `A(b, r) = r² (α - sin α cos α)`, `α = halfAngle b r`, of the part of the disk of
radius `r` about the origin to the left of the line `x = b`: the sector of angle `2α` minus the
triangle of base `2 r sin α` and height `r cos α` (added when `cos α < 0`).
`integral_slice_eq_cutArea` shows that it equals the integral of the vertical slice lengths. -/
noncomputable def cutArea (b r : ℝ) : ℝ :=
  r ^ 2 * (halfAngle b r - Real.sin (halfAngle b r) * Real.cos (halfAngle b r))

/-- For `r > 0`, `r √(1 - (b / r)²) = √(r² - b²)` (both sides are `0` when `|b| ≥ r`). -/
theorem mul_sqrt_one_sub_div_sq {r : ℝ} (b : ℝ) (hr : 0 < r) :
    r * √(1 - (b / r) ^ 2) = √(r ^ 2 - b ^ 2) := by
  have h : r ^ 2 - b ^ 2 = r ^ 2 * (1 - (b / r) ^ 2) := by
    field_simp
  rw [h, Real.sqrt_mul (by positivity), Real.sqrt_sq hr.le]

/-- The angle identity `arccos (-b / r) = π / 2 + arcsin (b / r)`, valid for all real `b, r`. -/
theorem arccos_neg_div (b r : ℝ) : Real.arccos (-b / r) = π / 2 + Real.arcsin (b / r) := by
  rw [Real.arccos_eq_pi_div_two_sub_arcsin, neg_div, Real.arcsin_neg]
  ring

/-- The cosine of the half-angle: `cos α = -b / r` when `r > 0` and `-r ≤ b ≤ r` (these
hypotheses put `-b / r` in `[-1, 1]`, the range where `cos ∘ arccos` is the identity). -/
theorem cos_halfAngle {b r : ℝ} (hr : 0 < r) (hb₁ : -r ≤ b) (hb₂ : b ≤ r) :
    Real.cos (halfAngle b r) = -b / r := by
  rw [halfAngle, Real.cos_arccos]
  · rw [le_div_iff₀ hr]
    linarith
  · rw [div_le_iff₀ hr]
    linarith

/-- The chord: for `r > 0` and every real `b`, `2 r sin α = 2 √(r² - b²)`, with
`α = arccos (-b / r)`. For `-r ≤ b ≤ r` this is the chord length, twice the height of the
upper intersection point `(b, √(r² - b²))`. For `|b| > r` the line misses the circle and
there is no chord: both sides are `0` (`Real.sqrt` of a negative number is `0`), but `α` is
no longer an angle with `cos α = -b / r`; at `r = 1`, `b = 2` one has `cos α = -1 ≠ -2`. -/
theorem chord_eq {r : ℝ} (b : ℝ) (hr : 0 < r) :
    2 * r * Real.sin (halfAngle b r) = 2 * √(r ^ 2 - b ^ 2) := by
  rw [halfAngle, Real.sin_arccos, neg_div, neg_sq, mul_assoc, mul_sqrt_one_sub_div_sq b hr]

/-- The closed form of the cut area: for `r > 0` and `-r ≤ b ≤ r`,
`A(b, r) = r² α + b √(r² - b²)`. It follows from `sin α = √(r² - b²) / r` and
`cos α = -b / r` (`cos_halfAngle`, which uses `-r ≤ b ≤ r`). -/
theorem cutArea_eq_closedForm {b r : ℝ} (hr : 0 < r) (hb₁ : -r ≤ b) (hb₂ : b ≤ r) :
    cutArea b r = r ^ 2 * halfAngle b r + b * √(r ^ 2 - b ^ 2) := by
  have hs : r * Real.sin (halfAngle b r) = √(r ^ 2 - b ^ 2) := by
    rw [halfAngle, Real.sin_arccos, neg_div, neg_sq, mul_sqrt_one_sub_div_sq b hr]
  rw [cutArea, cos_halfAngle hr hb₁ hb₂, ← hs]
  field_simp
  ring

/-- Slicing: for `|x| < r`, the function `x ↦ x √(r² - x²) + r² arcsin (x / r)` has derivative
`2 √(r² - x²)`, the length of the vertical slice of the disk at `x`. The hypothesis `|x| < r`
gives `r > 0`, `r² - x² > 0` (so the square root is differentiable) and `x / r ≠ ±1` (so
`arcsin` is differentiable). -/
theorem hasDerivAt_sliceAntideriv {r x : ℝ} (hx : |x| < r) :
    HasDerivAt (fun x => x * √(r ^ 2 - x ^ 2) + r ^ 2 * Real.arcsin (x / r))
      (2 * √(r ^ 2 - x ^ 2)) x := by
  obtain ⟨hx₁, hx₂⟩ := abs_lt.mp hx
  have hr : 0 < r := by linarith
  have hpos : 0 < r ^ 2 - x ^ 2 := by nlinarith
  have hS : 0 < √(r ^ 2 - x ^ 2) := Real.sqrt_pos.mpr hpos
  have hS2 : √(r ^ 2 - x ^ 2) ^ 2 = r ^ 2 - x ^ 2 := Real.sq_sqrt hpos.le
  have h₁ : x / r ≠ -1 := by
    rw [ne_eq, div_eq_iff hr.ne']
    intro h
    linarith
  have h₂ : x / r ≠ 1 := by
    rw [ne_eq, div_eq_iff hr.ne']
    intro h
    linarith
  have hq : √(1 - (x / r) ^ 2) = √(r ^ 2 - x ^ 2) / r := by
    rw [← mul_sqrt_one_sub_div_sq x hr]
    field_simp
  have hA := (hasDerivAt_id x).mul (((hasDerivAt_pow 2 x).const_sub (r ^ 2)).sqrt hpos.ne')
  have hB := ((Real.hasDerivAt_arcsin h₁ h₂).comp x ((hasDerivAt_id x).div_const r)).const_mul
    (r ^ 2)
  refine (hA.add hB).congr_deriv ?_
  rw [hq]
  simp only [id, Nat.cast_ofNat]
  field_simp
  linear_combination -hS2

/-- Slicing the disk vertically: for `r > 0` and `-r ≤ b ≤ r`,
`∫_{-r}^{b} 2 √(r² - x²) dx = A(b, r)`. This is the fundamental theorem of calculus applied to
`hasDerivAt_sliceAntideriv` on `(-r, b)`, with `arcsin (-1) = -π/2` at the left end and
`arccos (-b / r) = π/2 + arcsin (b / r)`. -/
theorem integral_slice_eq_cutArea {b r : ℝ} (hr : 0 < r) (hb₁ : -r ≤ b) (hb₂ : b ≤ r) :
    (∫ x in -r..b, 2 * √(r ^ 2 - x ^ 2)) = cutArea b r := by
  have hcont : Continuous fun x : ℝ => x * √(r ^ 2 - x ^ 2) + r ^ 2 * Real.arcsin (x / r) :=
    (continuous_id.mul (continuous_const.sub (continuous_pow 2)).sqrt).add
      (continuous_const.mul (Real.continuous_arcsin.comp (continuous_id.div_const r)))
  have hint : Continuous fun x : ℝ => 2 * √(r ^ 2 - x ^ 2) :=
    continuous_const.mul (continuous_const.sub (continuous_pow 2)).sqrt
  have hderiv : ∀ x ∈ Set.Ioo (-r) b, HasDerivAt
      (fun x => x * √(r ^ 2 - x ^ 2) + r ^ 2 * Real.arcsin (x / r))
      (2 * √(r ^ 2 - x ^ 2)) x := fun x hx =>
    hasDerivAt_sliceAntideriv (abs_lt.mpr ⟨hx.1, by linarith [hx.2]⟩)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun x => x * √(r ^ 2 - x ^ 2) + r ^ 2 * Real.arcsin (x / r))
    (f' := fun x => 2 * √(r ^ 2 - x ^ 2)) hb₁ hcont.continuousOn hderiv
    (hint.intervalIntegrable _ _)]
  have h1 : -r * √(r ^ 2 - (-r) ^ 2) + r ^ 2 * Real.arcsin (-r / r) = -(r ^ 2 * (π / 2)) := by
    rw [neg_sq, sub_self, Real.sqrt_zero, neg_div, div_self hr.ne', Real.arcsin_neg_one]
    ring
  rw [h1, cutArea_eq_closedForm hr hb₁ hb₂, halfAngle, arccos_neg_div]
  ring

/-- Moving the line (boxed item `#rates`, first line): for `-r < b < r`,
`∂_b A(b, r) = 2 √(r² - b²)`, the chord length. Near `b` the area equals the slice
antiderivative plus the constant `r² π / 2`, so this is `hasDerivAt_sliceAntideriv`. -/
theorem hasDerivAt_cutArea_line {b r : ℝ} (hb₁ : -r < b) (hb₂ : b < r) :
    HasDerivAt (fun b => cutArea b r) (2 * √(r ^ 2 - b ^ 2)) b := by
  have hr : 0 < r := by linarith
  have hev : (fun y => cutArea y r) =ᶠ[𝓝 b]
      fun y => (y * √(r ^ 2 - y ^ 2) + r ^ 2 * Real.arcsin (y / r)) + r ^ 2 * (π / 2) := by
    filter_upwards [Ioo_mem_nhds hb₁ hb₂] with y hy
    rw [cutArea_eq_closedForm hr hy.1.le hy.2.le, halfAngle, arccos_neg_div]
    ring
  exact ((hasDerivAt_sliceAntideriv (abs_lt.mpr ⟨hb₁, hb₂⟩)).add_const _).congr_of_eventuallyEq
    hev

/-- Enlarging the disk (boxed item `#rates`, second line): for `-r < b < r`,
`∂_r A(b, r) = 2 r α`, the arc length. Near `r` the area is `s² arccos (-b / s) + b √(s² - b²)`;
the term `s² ∂_s arccos (-b / s) = -b s / √(s² - b²)` cancels the derivative of
`b √(s² - b²)`, which is `b s / √(s² - b²)`. The hypotheses give `r > |b|`, so `-b / r ≠ ±1`
and `r² - b² > 0`. -/
theorem hasDerivAt_cutArea_radius {b r : ℝ} (hb₁ : -r < b) (hb₂ : b < r) :
    HasDerivAt (fun r => cutArea b r) (2 * r * halfAngle b r) r := by
  have hr : 0 < r := by linarith
  have hbr : |b| < r := abs_lt.mpr ⟨hb₁, hb₂⟩
  have hpos : 0 < r ^ 2 - b ^ 2 := by nlinarith
  have hS : 0 < √(r ^ 2 - b ^ 2) := Real.sqrt_pos.mpr hpos
  have h₁ : -b * r⁻¹ ≠ -1 := by
    rw [← div_eq_mul_inv, ne_eq, div_eq_iff hr.ne']
    intro h
    linarith
  have h₂ : -b * r⁻¹ ≠ 1 := by
    rw [← div_eq_mul_inv, ne_eq, div_eq_iff hr.ne']
    intro h
    linarith
  have hq : √(1 - (-b * r⁻¹) ^ 2) = √(r ^ 2 - b ^ 2) / r := by
    rw [← mul_sqrt_one_sub_div_sq b hr, ← div_eq_mul_inv, neg_div, neg_sq]
    field_simp
  have hev : (fun s => cutArea b s) =ᶠ[𝓝 r]
      fun s => s ^ 2 * Real.arccos (-b * s⁻¹) + b * √(s ^ 2 - b ^ 2) := by
    filter_upwards [Ioi_mem_nhds hbr] with s hs
    have hs' : |b| < s := hs
    obtain ⟨hs₁, hs₂⟩ := abs_lt.mp hs'
    rw [cutArea_eq_closedForm (by linarith) hs₁.le hs₂.le, halfAngle, div_eq_mul_inv]
  have hA := (hasDerivAt_pow 2 r).mul
    ((Real.hasDerivAt_arccos h₁ h₂).comp r ((hasDerivAt_inv hr.ne').const_mul (-b)))
  have hB := (((hasDerivAt_pow 2 r).sub_const (b ^ 2)).sqrt hpos.ne').const_mul b
  refine ((hA.add hB).congr_deriv ?_).congr_of_eventuallyEq hev
  rw [hq, halfAngle, div_eq_mul_inv]
  simp only [Function.comp_apply, Nat.cast_ofNat]
  field_simp
  ring

/-- Reflection: `π - α` is the half-angle for the line `x = -b`, i.e. the half-angle of the
complementary arc. This holds for all real `b, r` (`arccos (-x) = π - arccos x`). -/
theorem pi_sub_halfAngle (b r : ℝ) : π - halfAngle b r = halfAngle (-b) r := by
  rw [halfAngle, halfAngle, neg_neg, neg_div, Real.arccos_neg, sub_sub_cancel]

/-- Reflection: the part to the left of `x = -b` is the mirror image of the part to the right
of `x = b`, so `A(-b, r) = π r² - A(b, r)`. This holds for all real `b, r` as an identity of the
formula `cutArea` (`sin (π - α) = sin α`, `cos (π - α) = -cos α`); for `r > 0` and
`-r ≤ b ≤ r` it says that the right part has area `π r² - A(b, r)`, with `A(b, r)` read as the
slice integral of `integral_slice_eq_cutArea`. -/
theorem cutArea_neg (b r : ℝ) : cutArea (-b) r = π * r ^ 2 - cutArea b r := by
  rw [cutArea, cutArea, ← pi_sub_halfAngle, Real.sin_pi_sub, Real.cos_pi_sub]
  ring

/-- The right part under moving the line: for `-r < b < r`, the area `π r² - A(b, r)` to the
right of `x = b` has `∂_b = -2 √(r² - b²)`: moving the line to the right increases the left
area and decreases the right area at equal rates. -/
theorem hasDerivAt_rightArea_line {b r : ℝ} (hb₁ : -r < b) (hb₂ : b < r) :
    HasDerivAt (fun b => π * r ^ 2 - cutArea b r) (-(2 * √(r ^ 2 - b ^ 2))) b :=
  (hasDerivAt_cutArea_line hb₁ hb₂).const_sub (π * r ^ 2)

/-- The right part under enlarging the disk: for `-r < b < r`, the area `π r² - A(b, r)` to the
right of `x = b` has `∂_r = 2 r (π - α) = 2 r · halfAngle (-b) r`, the length of the
complementary arc (`pi_sub_halfAngle`). -/
theorem hasDerivAt_rightArea_radius {b r : ℝ} (hb₁ : -r < b) (hb₂ : b < r) :
    HasDerivAt (fun r => π * r ^ 2 - cutArea b r) (2 * r * halfAngle (-b) r) r := by
  refine (((hasDerivAt_pow 2 r).const_mul π).sub (hasDerivAt_cutArea_radius hb₁ hb₂)).congr_deriv
    ?_
  rw [← pi_sub_halfAngle]
  simp only [Nat.cast_ofNat]
  ring

/-- The figure `#chord-arc`: the unit disk cut by the line `x = -8/25 = -0.32`. The half-angle is
`α = arccos (8/25)` (about `1.2451`), the chord `2 sin α = 2 √561 / 25` lies in `(1.894, 1.896)`
(consistent with the readout "Chord 1.895"), and the area is `α - 8 √561 / 625`. The arc `2α` and
the numerical area readouts are not bounded here. -/
theorem widget_values :
    halfAngle (-(8 / 25)) 1 = Real.arccos (8 / 25) ∧
      2 * Real.sin (halfAngle (-(8 / 25)) 1) = 2 * √561 / 25 ∧
      cutArea (-(8 / 25)) 1 = Real.arccos (8 / 25) - 8 * √561 / 625 ∧
      1.894 < 2 * √561 / 25 ∧ 2 * √561 / 25 < 1.896 := by
  have hα : halfAngle (-(8 / 25)) 1 = Real.arccos (8 / 25) := by
    rw [halfAngle, neg_neg, div_one]
  have hsq : √(1 - (8 / 25 : ℝ) ^ 2) = √561 / 25 := by
    rw [show (1 : ℝ) - (8 / 25) ^ 2 = 561 / 25 ^ 2 by norm_num,
      Real.sqrt_div' _ (by norm_num), Real.sqrt_sq (by norm_num)]
  have hlo : (23.675 : ℝ) < √561 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi : √561 < (23.7 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨hα, ?_, ?_, ?_, ?_⟩
  · rw [hα, Real.sin_arccos, hsq]
    ring
  · rw [cutArea_eq_closedForm one_pos (by norm_num) (by norm_num), hα, neg_sq,
      show (1 : ℝ) ^ 2 - (8 / 25) ^ 2 = 1 - (8 / 25) ^ 2 by norm_num, hsq]
    ring
  · norm_num
    linarith
  · norm_num
    linarith

/-- The fold-out `#exceptional`, left side: for `v(s) = ω min (s, R)ⁿ` (the volume of
`B_R(p) ∩ B_s(p)`, with `ω` the volume of the unit ball), the derivative of `v` from the left at
`s = R` is `n ω Rⁿ⁻¹`, the area of the sphere `∂B_R` (these identifications are the page's; they
are not proved here). Here `v(s) = ω sⁿ` for `s ≤ R`; no
hypothesis on `ω`, `R` or `n` is needed. -/
theorem hasDerivWithinAt_ballVolume_Iic (ω R : ℝ) (n : ℕ) :
    HasDerivWithinAt (fun s => ω * min s R ^ n) ((n : ℝ) * ω * R ^ (n - 1)) (Set.Iic R) R := by
  refine ((((hasDerivAt_pow n R).const_mul ω).hasDerivWithinAt).congr ?_ ?_).congr_deriv ?_
  · intro s hs
    rw [min_eq_left hs]
  · rw [min_self]
  · ring

/-- The fold-out `#exceptional`, right side: `v(s) = ω min (s, R)ⁿ` is constant for `s ≥ R`,
so its derivative from the right at `s = R` is `0`. -/
theorem hasDerivWithinAt_ballVolume_Ici (ω R : ℝ) (n : ℕ) :
    HasDerivWithinAt (fun s => ω * min s R ^ n) 0 (Set.Ici R) R := by
  refine (hasDerivWithinAt_const (x := R) (s := Set.Ici R) (c := ω * R ^ n)).congr ?_ ?_
  · intro s hs
    rw [min_eq_right hs]
  · rw [min_self]

/-- The exceptional radius: for `ω > 0`, `R > 0` and `n ≥ 1`, the volume function
`v(s) = ω min (s, R)ⁿ` is not differentiable at `s = R`, because its one-sided derivatives
`n ω Rⁿ⁻¹ > 0` and `0` differ (uniqueness of one-sided derivatives on `Iic R` and `Ici R`).
So `v' = a` can only be asked for almost every radius. -/
theorem not_differentiableAt_ballVolume {ω R : ℝ} {n : ℕ} (hω : 0 < ω) (hR : 0 < R)
    (hn : 1 ≤ n) : ¬ DifferentiableAt ℝ (fun s => ω * min s R ^ n) R := by
  intro h
  have hd := h.hasDerivAt
  have h₁ := (uniqueDiffWithinAt_Iic R).eq_deriv _ hd.hasDerivWithinAt
    (hasDerivWithinAt_ballVolume_Iic ω R n)
  have h₂ := (uniqueDiffWithinAt_Ici R).eq_deriv _ hd.hasDerivWithinAt
    (hasDerivWithinAt_ballVolume_Ici ω R n)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpos : 0 < (n : ℝ) * ω * R ^ (n - 1) := by positivity
  linarith

end RicciFlow.MeasureTheory.ChordArcRates
