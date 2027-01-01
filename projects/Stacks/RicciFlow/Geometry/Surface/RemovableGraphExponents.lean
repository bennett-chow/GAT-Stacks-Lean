/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Exponent arithmetic for the removable singularity of a branched graph

Source page: `minimal-submanifolds/meeks-yau/height.html`, the section `#removable`, its
fold-out `#bootstrap`, and the item `#powers` (an `h3` heading inside the section
`#difference`).

On that page the projection is `P = w^m` with an integer `m ≥ 2`: `m` counts the sheets and the
branch order is `m - 1` (at a simple branch `m = 2`, the gradient bound has exponent `1/2` and
the squared Hessian bound is proportional to `|p|^{-1}`). Here `v` is a graph over the punctured
horizontal disk with `v(p) = O(|p|^{1+1/m})`, `Dv(p) = O(|p|^{1/m})` and `|D²v| ≤ C|p|^{1/m-1}`.
The page then argues that `v` extends across the origin, first as a `C^1` and `C^{1,1/m}` graph
and then smoothly. This file proves only the real-variable facts about exponents that the
argument uses. The graph `v`, its derivatives, the weak equation and the elliptic regularity are
not formalized here, and the conclusions "`v` is `C^{1,1/m}`" and "`v` is smooth" are not proved
here.

What is proved, for a real parameter `m` (the hypotheses on `m` are stated in each theorem):

* `radial_integral_eq` (fold-out `#bootstrap`): for `m > 0` the exponent `2/m - 1` exceeds `-1`,
  and `∫₀¹ r^{2/m-1} dr = m/2`. Since `(r^{1/m-1})² · r = r^{2/m-1}` for `r > 0`, this is the
  radial integral of the square of the bound `r^{1/m-1}` in polar coordinates. (At `r = 0` the
  two sides can differ, e.g. `0` and `1` for `m = 2`; a single point does not change the
  integral.)
* `integrableOn_sq_bound` (fold-out `#bootstrap`): for `m > 0` the square
  `‖p‖^{2(1/m-1)}` of that bound is integrable on every ball about `0` in the plane
  `EuclideanSpace ℝ (Fin 2)` with Lebesgue measure.
* `segment_case_split`, `far_oscillation_le`, `near_oscillation_le` (section `#removable`):
  the two cases of the Hölder estimate for the gradient along a segment of length `d`.
* `tendsto_difference_quotient` (section `#removable`): `r^{1+1/m}/r → 0` as `r → 0⁺`
  for `m > 0`, the exponent fact behind "the zero extension is `C^1` with horizontal tangent".
* `worst_power_eq_one` (item `#powers`): `r^{2m-2} r^{1-m} r^{1-m} = 1` for `r > 0`.
-/

namespace RicciFlow.Geometry.Surface.RemovableGraphExponents

open Filter Topology

/-- **Radial integral of the squared second-derivative bound.** For a real `m > 0`, the
exponent `2/m - 1` is greater than `-1`, and
`∫₀¹ r^{2/m-1} dr = m/2`.

For `r > 0` the integrand equals `(r^{1/m-1})² · r`: the square of the bound
`|D²v| ≤ C|p|^{1/m-1}` at radius `r = |p|`, times the polar area factor `r`. The positivity
`m > 0` gives `2/m > 0`, hence the exponent bound, and also `0^{2/m} = 0` at the lower endpoint. -/
theorem radial_integral_eq :
    ∀ (m : ℝ), 0 < m → -1 < 2 / m - 1 ∧ ∫ r in (0 : ℝ)..1, r ^ (2 / m - 1) = m / 2 := by
  intro m hm
  have h2m : 0 < 2 / m := by positivity
  have h1 : -1 < 2 / m - 1 := by linarith
  refine ⟨h1, ?_⟩
  rw [integral_rpow (Or.inl h1)]
  have he : 2 / m - 1 + 1 = 2 / m := by ring
  rw [he, Real.one_rpow, Real.zero_rpow h2m.ne', sub_zero]
  field_simp

/-- **The squared bound is integrable near the origin in the plane.** For a real `m > 0` and
any radius `R`, the function `p ↦ ‖p‖^{2(1/m-1)}` on the Euclidean plane is integrable, for
Lebesgue measure, on the open ball of radius `R` about `0`.

This is the square of the bound `C|p|^{1/m-1}` for `|D²v|` (with `C = 1`). The exponent is
`-(2 - 2/m)`, and `m > 0` gives `2 - 2/m < 2`, the dimension of the plane; this is the
hypothesis of Mathlib's `MeasureTheory.integrableOn_ball_of_norm_le_rpow`. -/
theorem integrableOn_sq_bound :
    ∀ (m R : ℝ), 0 < m → MeasureTheory.IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin 2) => ‖p‖ ^ (2 * (1 / m - 1))) (Metric.ball 0 R) := by
  intro m R hm
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  refine MeasureTheory.integrableOn_ball_of_norm_le_rpow (α := 2 - 2 / m) (C := 1)
    (by rw [hfin]; norm_num) ?_ ?_ ?_
  · rw [hfin]
    have : 0 < 2 / m := by positivity
    push_cast
    linarith
  · refine Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg p) _), one_mul]
    have he : 2 * (1 / m - 1) = -(2 - 2 / m) := by ring
    rw [he]
  · exact (continuous_norm.measurable.pow_const _).aestronglyMeasurable

/-- **The case split for a segment.** Let a segment of length `d ≥ 0` have endpoints at
distances `a` and `b` from the origin, with `b ≤ a + d` (true for the farther endpoint, by the
triangle inequality, when `a` is the distance of the nearer one). Then either the nearer
endpoint has distance at least `2d` from the origin, or both endpoints lie within `3d` of it.
The hypothesis `d ≥ 0` is used only for `a < 2d ≤ 3d`. -/
theorem segment_case_split :
    ∀ (a b d : ℝ), 0 ≤ d → b ≤ a + d → 2 * d ≤ a ∨ (a ≤ 3 * d ∧ b ≤ 3 * d) := by
  intro a b d hd hb
  by_cases h : 2 * d ≤ a
  · exact Or.inl h
  · have h' := not_le.mp h
    exact Or.inr ⟨by linarith, by linarith⟩

/-- **Far case of the Hölder estimate.** Let `m ≥ 1`, `C ≥ 0`, `d > 0`, and let `ρ ≥ 2d` be
the distance from the origin of the nearer endpoint of a segment of length `d`. Every point of
the segment then has distance at least `ρ - d ≥ d` from the origin. With the bound
`|D²v| ≤ C|p|^{1/m-1}`, the length `d` times the bound at distance `ρ - d` satisfies
`d · C · (ρ - d)^{1/m-1} ≤ C · d^{1/m}`.

`m ≥ 1` makes the exponent `1/m - 1` nonpositive, so `t ↦ t^{1/m-1}` is antitone on `t > 0`
and `(ρ - d)^{1/m-1} ≤ d^{1/m-1}`; then `d · d^{1/m-1} = d^{1/m}` uses `d > 0`. The integration
along the segment and the bound on `|D²v|` themselves are not formalized here. -/
theorem far_oscillation_le :
    ∀ (m C d ρ : ℝ), 1 ≤ m → 0 ≤ C → 0 < d → 2 * d ≤ ρ →
      d * C * (ρ - d) ^ (1 / m - 1) ≤ C * d ^ (1 / m) := by
  intro m C d ρ hm hC hd hρ
  have he : 1 / m - 1 ≤ 0 := by
    have : 1 / m ≤ 1 := by rw [div_le_one (by linarith)]; exact hm
    linarith
  have h1 : (ρ - d) ^ (1 / m - 1) ≤ d ^ (1 / m - 1) :=
    Real.rpow_le_rpow_of_nonpos hd (by linarith) he
  have h2 : d * d ^ (1 / m - 1) = d ^ (1 / m) := by
    rw [Real.rpow_sub_one hd.ne']
    field_simp
  have hdC : 0 ≤ d * C := by positivity
  calc d * C * (ρ - d) ^ (1 / m - 1) ≤ d * C * d ^ (1 / m - 1) := by gcongr
    _ = C * d ^ (1 / m) := by rw [← h2]; ring

/-- **Near case of the Hölder estimate.** Let `m > 0` and `C ≥ 0`. If both endpoints of a
segment lie within `3d` of the origin, at distances `a, b ∈ [0, 3d]`, then the slope bounds
`|Dv| ≤ C|p|^{1/m}` at the two endpoints add up to at most `2C(3d)^{1/m}`:
`C a^{1/m} + C b^{1/m} ≤ 2C (3d)^{1/m}`.

`m > 0` makes the exponent `1/m` nonnegative, so `t ↦ t^{1/m}` is monotone on `t ≥ 0`. -/
theorem near_oscillation_le :
    ∀ (m C d a b : ℝ), 0 < m → 0 ≤ C → 0 ≤ a → a ≤ 3 * d → 0 ≤ b → b ≤ 3 * d →
      C * a ^ (1 / m) + C * b ^ (1 / m) ≤ 2 * C * (3 * d) ^ (1 / m) := by
  intro m C d a b hm hC ha0 ha hb0 hb
  have h0 : 0 ≤ 1 / m := by positivity
  have h1 : C * a ^ (1 / m) ≤ C * (3 * d) ^ (1 / m) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha0 ha h0) hC
  have h2 : C * b ^ (1 / m) ≤ C * (3 * d) ^ (1 / m) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb0 hb h0) hC
  linarith

/-- **Difference quotient at the origin.** For a real `m > 0`,
`r^{1+1/m}/r → 0` as `r → 0` with `r > 0`.

With `r = |p|`, the quotient `|v(p) - 0|/|p| ≤ C|p|^{1+1/m}/|p|` controls the difference
quotient of the zero extension of `v` at the origin; this limit is the exponent fact behind
"the graph is `C^1` there with horizontal tangent" (the statement about `v` is not proved
here). For `r > 0` the quotient equals `r^{1/m}`, and `m > 0` gives `1/m > 0`, so
`r^{1/m} → 0^{1/m} = 0` by continuity of `t ↦ t^{1/m}` at `0`. -/
theorem tendsto_difference_quotient :
    ∀ (m : ℝ), 0 < m → Filter.Tendsto (fun r : ℝ => r ^ (1 + 1 / m) / r)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  intro m hm
  have hpos : 0 < 1 / m := by positivity
  have h : Tendsto (fun r : ℝ => r ^ (1 / m)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (1 / m) (Or.inr hpos.le)).tendsto
    rw [Real.zero_rpow hpos.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [Real.rpow_add hr, Real.rpow_one]
  field_simp [(Set.mem_Ioi.mp hr).ne']

/-- **The worst power cancels.** For every real `m` and every `r > 0`,
`r^{2m-2} · r^{1-m} · r^{1-m} = 1`, since the exponents add to `(2m-2) + (1-m) + (1-m) = 0`.
On the page this is the power of the radius multiplying `|DH|` in the worst term; `r > 0` is
used to add real exponents. -/
theorem worst_power_eq_one :
    ∀ (m r : ℝ), 0 < r → r ^ (2 * m - 2) * r ^ (1 - m) * r ^ (1 - m) = 1 := by
  intro m r hr
  rw [← Real.rpow_add hr, ← Real.rpow_add hr]
  have he : 2 * m - 2 + (1 - m) + (1 - m) = 0 := by ring
  rw [he, Real.rpow_zero]

end RicciFlow.Geometry.Surface.RemovableGraphExponents
