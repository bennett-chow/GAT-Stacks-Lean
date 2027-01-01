/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The exact rate of loss for a least disk on a shrinking round product

Source: Geometric Measure Theory, Chapter 13, §4, "The exact rate of loss for a least disk"
(`geometric-measure-theory/cap-rate.html`: section `#formula` with its boxed figure `#theorem`,
section `#direct` with its fold-out `#flat`, and section `#rim` with its fold-out `#check`).

The ambient space is the round product `S² × S¹` under Ricci flow with initial sphere radius
one: the sphere factor has squared radius `a = 1 - 2t` and radius `R = √a`. A latitude moving by
curve shortening stays at height `h` in the drawing; in unit sphere coordinates its height is
`q = h / R`. The page computes, by calibration, that the least area of a disk spanning the
latitude is `A = 2π(a - hR) = 2πa(1 - q)`, and that the scalar curvature is `Scal = 2/a`.
**Both facts (the calibration and the Ricci eigenvalues) are taken from the page and are not
proved here**: `leastArea` and `scalarCurvature` below are these explicit formulas.

What this file proves about the formulas, for real `h` and `t`:

* `leastArea_range`: if `0 ≤ h` and `t < (1 - h²)/2`, then `a > 0`, `h < R`, `0 ≤ q < 1`,
  `A = 2πa(1 - q)` and `A > 0`.
* `hasDerivAt_radius`, `hasDerivAt_leastArea`, `least_disk_equality`: if `t < 1/2`, then
  `R' = -1/R` and `A' = -2π(2 - q) = -2π - ½ Scal A`, the equality case of the least disk
  estimate `A' ≤ -2π - ½ (min Scal) A` (the estimate itself is not proved here).
* `metric_rim_split`: the metric part `2πa'(1 - q) = -4π(1 - q)` (`q` held fixed) plus the rim
  part `-2πq` is `-2π(2 - q)`.
* `flat_comparison`, `equator`: for the planar disk of area `A₀ = πr²`, `r² = R² - h²`, if
  `t < (1 - h²)/2` then `r² = a(1 - q²)`, `A₀' = -2π`, `A/A₀ = 2/(1 + q)` and
  `A'/A₀' = 2 - q`; at `h = 0` both ratios are `2`.
* `hasDerivAt_unitHeight`: if `t < 1/2`, then `q' = q/a = h/R³` and `-2πa q' = -2πq`.
* `collapse`: if `h > 0`, then as `t` increases to `(1 - h²)/2`, `q → 1`, `A → 0` and both
  ratios `A/A₀`, `2 - q` tend to `1`.

The page's standing hypotheses `0 ≤ t` and `h < 1` are not used; each theorem lists what it
needs. The planar disk is not a competitor in the product (its interior lies inside the
sphere, as the page notes), so `A/A₀ > 1` says nothing about minimality.
-/

namespace RicciFlow.Geometry.Comparison.LeastDiskCapRate

open Real Filter Topology

/-- The squared radius `a(t) = 1 - 2t` of the sphere factor at time `t`: the round sphere of
initial radius one under Ricci flow `∂g/∂t = -2 Ric`. It is positive exactly for `t < 1/2`. -/
def scale (t : ℝ) : ℝ := 1 - 2 * t

/-- The sphere radius `R(t) = √(a(t)) = √(1 - 2t)` (Mathlib's `√` is `0` for `t ≥ 1/2`). -/
noncomputable def radius (t : ℝ) : ℝ := √(scale t)

/-- The height `q = h/R` of the latitude in unit sphere coordinates (`q = cos θ` for the polar
angle `θ` of the rim), where `h` is its fixed height in the drawing. -/
noncomputable def unitHeight (h t : ℝ) : ℝ := h / radius t

/-- The least filling area `A(t) = 2π(a - hR)` of the latitude at height `h`, as computed by
calibration on the page (the calibration is not proved here; this is the explicit formula). -/
noncomputable def leastArea (h t : ℝ) : ℝ := 2 * π * (scale t - h * radius t)

/-- The scalar curvature `Scal = 2/a` of the round product `S² × S¹`: Ricci has eigenvalue
`1/a` in each sphere direction and `0` on the circle (taken from the page, not proved here). -/
noncomputable def scalarCurvature (t : ℝ) : ℝ := 2 / scale t

/-- The squared Euclidean radius `r² = R² - h²` of the latitude circle in the drawing. -/
noncomputable def rimRadiusSq (h t : ℝ) : ℝ := radius t ^ 2 - h ^ 2

/-- The area `A₀ = πr²` of the planar disk spanning the latitude circle in the drawing. -/
noncomputable def flatArea (h t : ℝ) : ℝ := π * rimRadiusSq h t

/-- The squared radius has derivative `a' = -2` at every time. -/
theorem hasDerivAt_scale (t : ℝ) : HasDerivAt scale (-2) t := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-(2 * 1)) t :=
    HasDerivAt.const_sub 1 (HasDerivAt.const_mul 2 (hasDerivAt_id t))
  rw [show (-2 : ℝ) = -(2 * 1) by ring]
  exact h1

/-- Before `t = 1/2` the squared radius `a = 1 - 2t` is positive. -/
theorem scale_pos {t : ℝ} (ht : t < 1 / 2) : 0 < scale t := by
  unfold scale
  linarith

/-- Before `t = 1/2` the radius `R = √a` is positive. -/
theorem radius_pos {t : ℝ} (ht : t < 1 / 2) : 0 < radius t :=
  Real.sqrt_pos.mpr (scale_pos ht)

/-- Before `t = 1/2`, `R² = a` (this uses `a > 0`; Mathlib's `√` is `0` on negatives). -/
theorem radius_sq {t : ℝ} (ht : t < 1 / 2) : radius t ^ 2 = scale t :=
  Real.sq_sqrt (scale_pos ht).le

/-- `R(t) · R(t)⁻¹ = 1` before `t = 1/2`; used to clear the denominator of `q = h/R`. -/
theorem radius_mul_inv {t : ℝ} (ht : t < 1 / 2) : radius t * (radius t)⁻¹ = 1 :=
  mul_inv_cancel₀ (radius_pos ht).ne'

/-- Range (`#formula`). If `0 ≤ h` and `t < (1 - h²)/2`, then `a > 0`, the latitude lies below
the pole (`h < R`, from `h² < a` and `h ≥ 0`), so `0 ≤ q < 1`; the least area has the second
form `A = 2πa(1 - q)` and is positive. The sign `0 ≤ h` is used only for `h < R` and `0 ≤ q`. -/
theorem leastArea_range {h t : ℝ} (hh : 0 ≤ h) (ht : t < (1 - h ^ 2) / 2) :
    0 < scale t ∧ h < radius t ∧ 0 ≤ unitHeight h t ∧ unitHeight h t < 1 ∧
      leastArea h t = 2 * π * scale t * (1 - unitHeight h t) ∧ 0 < leastArea h t := by
  have hh2 := sq_nonneg h
  have ht' : t < 1 / 2 := by linarith
  have hs : h ^ 2 < scale t := by unfold scale; linarith
  have hR := radius_pos ht'
  have hlt : h < radius t := (Real.lt_sqrt hh).mpr hs
  have hq0 : 0 ≤ unitHeight h t := div_nonneg hh hR.le
  have hq1 : unitHeight h t < 1 := (div_lt_one hR).mpr hlt
  have hinv := radius_mul_inv ht'
  have hA : leastArea h t = 2 * π * scale t * (1 - unitHeight h t) := by
    unfold leastArea unitHeight
    rw [← radius_sq ht']
    linear_combination (2 * π * h * radius t) * hinv
  refine ⟨scale_pos ht', hlt, hq0, hq1, hA, ?_⟩
  rw [hA]
  have h1 : 0 < 1 - unitHeight h t := by linarith
  have h2 : 0 < 2 * π := by positivity
  exact mul_pos (mul_pos h2 (scale_pos ht')) h1

/-- Radius rate (`#direct`). Before `t = 1/2`, `R = √(1 - 2t)` has derivative
`R' = a'/(2R) = -1/R`. -/
theorem hasDerivAt_radius {t : ℝ} (ht : t < 1 / 2) :
    HasDerivAt radius (-1 / radius t) t := by
  have hd := HasDerivAt.sqrt (hasDerivAt_scale t) (scale_pos ht).ne'
  have key : -1 / radius t = -2 / (2 * √(scale t)) := by
    unfold radius
    ring
  rw [key]
  exact hd

/-- Before `t = 1/2`, `(R²)' = 2RR' = -2`. -/
theorem hasDerivAt_radius_sq {t : ℝ} (ht : t < 1 / 2) :
    HasDerivAt (fun s => radius s ^ 2) (-2) t := by
  have hd := HasDerivAt.pow (hasDerivAt_radius ht) 2
  have key : ((2 : ℕ) : ℝ) * radius t ^ (2 - 1) * (-1 / radius t) = -2 := by
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
    push_cast
    linear_combination (-2) * radius_mul_inv ht
  rw [key] at hd
  exact hd

/-- Area rate (`#direct`). Before `t = 1/2`, differentiating `A = 2π(a - hR)` with `a' = -2`
and `R' = -1/R` gives `A' = 2π(-2 + h/R) = -2π(2 - q)`. No sign condition on `h` is needed. -/
theorem hasDerivAt_leastArea {h t : ℝ} (ht : t < 1 / 2) :
    HasDerivAt (leastArea h) (-2 * π * (2 - unitHeight h t)) t := by
  have hd := HasDerivAt.const_mul (2 * π)
    (HasDerivAt.sub (hasDerivAt_scale t) (HasDerivAt.const_mul h (hasDerivAt_radius ht)))
  have key : -2 * π * (2 - unitHeight h t) = 2 * π * (-2 - h * (-1 / radius t)) := by
    unfold unitHeight
    ring
  rw [key]
  exact hd

/-- Equality in the least disk estimate (`#theorem`). Before `t = 1/2`, the least area
`A = 2π(a - hR)` satisfies `A' = -2π - ½ Scal A` with `Scal = 2/a`, and this common value is
`-2π(2 - q)`. The identity uses `a = R² > 0` to cancel `A/a = 2π(1 - q)`. -/
theorem least_disk_equality {h t : ℝ} (ht : t < 1 / 2) :
    HasDerivAt (leastArea h) (-2 * π - 1 / 2 * scalarCurvature t * leastArea h t) t ∧
      -2 * π - 1 / 2 * scalarCurvature t * leastArea h t = -2 * π * (2 - unitHeight h t) := by
  have hid : -2 * π - 1 / 2 * scalarCurvature t * leastArea h t =
      -2 * π * (2 - unitHeight h t) := by
    unfold scalarCurvature leastArea unitHeight
    rw [← radius_sq ht]
    linear_combination
      (-2 * π * (radius t * (radius t)⁻¹ + 1) + 2 * π * h * (radius t)⁻¹) * radius_mul_inv ht
  refine ⟨?_, hid⟩
  rw [hid]
  exact hasDerivAt_leastArea ht

/-- Metric and rim parts (`#metric`, `#rim`, `#check`). Holding `q` fixed at its value at
time `t`, the metric part `2πa(1 - q)` changes at rate `2πa'(1 - q) = -4π(1 - q)`; adding the
rim contribution `-2πq` gives the full rate `-2π(2 - q)`. This holds for every `h` and `t`. -/
theorem metric_rim_split (h t : ℝ) :
    HasDerivAt (fun s => 2 * π * scale s * (1 - unitHeight h t))
        (-4 * π * (1 - unitHeight h t)) t ∧
      -4 * π * (1 - unitHeight h t) + -2 * π * unitHeight h t =
        -2 * π * (2 - unitHeight h t) := by
  have hd :=
    HasDerivAt.mul_const (HasDerivAt.const_mul (2 * π) (hasDerivAt_scale t)) (1 - unitHeight h t)
  refine ⟨?_, by ring⟩
  rw [show -4 * π * (1 - unitHeight h t) = 2 * π * -2 * (1 - unitHeight h t) by ring]
  exact hd

/-- Flat comparison (`#flat`, inside `#direct`). If `t < (1 - h²)/2`, the planar disk of area
`A₀ = πr²` with `r² = R² - h² = a(1 - q²)` has `A₀' = -2π`, and
`A/A₀ = 2/(1 + q)`, `A'/A₀' = -2π(2 - q)/(-2π) = 2 - q`. No sign condition on `h` is needed:
`h² < a` gives `|q| < 1`, so `A₀ > 0` and `1 + q > 0`. -/
theorem flat_comparison {h t : ℝ} (ht : t < (1 - h ^ 2) / 2) :
    rimRadiusSq h t = scale t * (1 - unitHeight h t ^ 2) ∧
      HasDerivAt (flatArea h) (-2 * π) t ∧
      leastArea h t / flatArea h t = 2 / (1 + unitHeight h t) ∧
      -2 * π * (2 - unitHeight h t) / (-2 * π) = 2 - unitHeight h t := by
  have hh2 := sq_nonneg h
  have ht' : t < 1 / 2 := by linarith
  have hs : h ^ 2 < scale t := by unfold scale; linarith
  have hR := radius_pos ht'
  have hsq := radius_sq ht'
  have hinv := radius_mul_inv ht'
  have hneg : -radius t < h := by
    have habs : |h| < radius t := abs_lt_of_sq_lt_sq (by rw [hsq]; exact hs) hR.le
    exact (abs_lt.mp habs).1
  have hpos : (0 : ℝ) < 1 + unitHeight h t := by
    have : -1 < h / radius t := by
      rw [lt_div_iff₀ hR]
      linarith
    unfold unitHeight
    linarith
  have hflat : 0 < flatArea h t := by
    unfold flatArea rimRadiusSq
    rw [hsq]
    exact mul_pos pi_pos (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold rimRadiusSq unitHeight
    rw [← hsq]
    linear_combination (h ^ 2 * (radius t * (radius t)⁻¹ + 1)) * hinv
  · have hd := HasDerivAt.const_mul π (HasDerivAt.sub_const (h ^ 2) (hasDerivAt_radius_sq ht'))
    rw [show -2 * π = π * -2 by ring]
    exact hd
  · rw [div_eq_div_iff hflat.ne' hpos.ne']
    unfold leastArea flatArea rimRadiusSq unitHeight
    rw [← hsq]
    linear_combination (2 * π * h * (radius t - h)) * hinv
  · exact mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) pi_ne_zero)

/-- The equator (`#direct`, `#flat`, `#check`). For `h = 0` and `t < 1/2`, the rim is geodesic:
`q = 0`, so `A' = -4π` and `A/A₀ = 2` (also `A'/A₀' = 2`, by `flat_comparison`). -/
theorem equator {t : ℝ} (ht : t < 1 / 2) :
    unitHeight 0 t = 0 ∧ HasDerivAt (leastArea 0) (-4 * π) t ∧
      leastArea 0 t / flatArea 0 t = 2 := by
  have hq : unitHeight 0 t = 0 := by
    unfold unitHeight
    exact zero_div _
  have ht0 : t < (1 - (0 : ℝ) ^ 2) / 2 := by
    rw [show (1 - (0 : ℝ) ^ 2) / 2 = 1 / 2 by norm_num]
    exact ht
  refine ⟨hq, ?_, ?_⟩
  · rw [show -4 * π = -2 * π * (2 - unitHeight 0 t) by rw [hq]; ring]
    exact hasDerivAt_leastArea ht
  · rw [(flat_comparison ht0).2.2.1, hq]
    norm_num

/-- Rim rate (`#check`). Before `t = 1/2`, `q = h/R` has derivative `q' = -hR'/R² = h/R³ = q/a`,
and the part of `A'` due to `q'`, namely `-2πa q'`, equals `-2πq`. No sign condition on `h`. -/
theorem hasDerivAt_unitHeight {h t : ℝ} (ht : t < 1 / 2) :
    HasDerivAt (unitHeight h) (unitHeight h t / scale t) t ∧
      unitHeight h t / scale t = h / radius t ^ 3 ∧
      -2 * π * scale t * (unitHeight h t / scale t) = -2 * π * unitHeight h t := by
  have hR := radius_pos ht
  have hsq := radius_sq ht
  have hd := HasDerivAt.div (hasDerivAt_const t h) (hasDerivAt_radius ht) hR.ne'
  have sinv : scale t * (scale t)⁻¹ = 1 := mul_inv_cancel₀ (scale_pos ht).ne'
  refine ⟨?_, ?_, ?_⟩
  · have key : unitHeight h t / scale t =
        (0 * radius t - h * (-1 / radius t)) / radius t ^ 2 := by
      rw [← hsq]
      unfold unitHeight
      ring
    rw [key]
    exact hd
  · rw [← hsq]
    unfold unitHeight
    ring
  · linear_combination (-2 * π * unitHeight h t) * sinv

/-- Collapse (`#flat`, `#check`). For `h > 0`, as `t` increases to the collapse time
`(1 - h²)/2` (where `a = h²` and `R = h`), the unit height `q` tends to `1`, the least area
tends to `0`, and both ratios `A/A₀ = 2/(1 + q)` and `A'/A₀' = 2 - q` tend to `1`. -/
theorem collapse {h : ℝ} (hh : 0 < h) :
    Tendsto (unitHeight h) (𝓝[<] ((1 - h ^ 2) / 2)) (𝓝 1) ∧
      Tendsto (leastArea h) (𝓝[<] ((1 - h ^ 2) / 2)) (𝓝 0) ∧
      Tendsto (fun t => leastArea h t / flatArea h t) (𝓝[<] ((1 - h ^ 2) / 2)) (𝓝 1) ∧
      Tendsto (fun t => 2 - unitHeight h t) (𝓝[<] ((1 - h ^ 2) / 2)) (𝓝 1) := by
  set T := (1 - h ^ 2) / 2 with hT
  have hsc : Continuous scale := by
    change Continuous fun s : ℝ => 1 - 2 * s
    fun_prop
  have hrc : Continuous radius := hsc.sqrt
  have hsT : scale T = h ^ 2 := by
    rw [hT]
    unfold scale
    ring
  have hRT : radius T = h := by
    unfold radius
    rw [hsT]
    exact Real.sqrt_sq hh.le
  have hq : Tendsto (unitHeight h) (𝓝 T) (𝓝 1) := by
    have hc := (continuousAt_const (y := h) (x := T)).div hrc.continuousAt
      (by rw [hRT]; exact hh.ne')
    have h1 : Tendsto (unitHeight h) (𝓝 T) (𝓝 (h / radius T)) := hc.tendsto
    rw [hRT, div_self hh.ne'] at h1
    exact h1
  have hq' : Tendsto (unitHeight h) (𝓝[<] T) (𝓝 1) := hq.mono_left nhdsWithin_le_nhds
  have hA : Tendsto (leastArea h) (𝓝 T) (𝓝 0) := by
    have hc : Continuous (leastArea h) := by
      change Continuous fun s => 2 * π * (scale s - h * radius s)
      exact continuous_const.mul (hsc.sub (continuous_const.mul hrc))
    have h1 := hc.tendsto T
    have h0 : leastArea h T = 0 := by
      unfold leastArea
      rw [hsT, hRT]
      ring
    rw [h0] at h1
    exact h1
  have h2 : Tendsto (fun _ : ℝ => (2 : ℝ)) (𝓝[<] T) (𝓝 2) := tendsto_const_nhds
  have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[<] T) (𝓝 1) := tendsto_const_nhds
  refine ⟨hq', hA.mono_left nhdsWithin_le_nhds, ?_, ?_⟩
  · have hr : Tendsto (fun t => 2 / (1 + unitHeight h t)) (𝓝[<] T) (𝓝 (2 / (1 + 1))) :=
      h2.div (h1.add hq') (by norm_num)
    rw [show (2 : ℝ) / (1 + 1) = 1 by norm_num] at hr
    refine hr.congr' (eventually_nhdsWithin_of_forall fun t htT => ?_)
    exact (flat_comparison (Set.mem_Iio.mp htT)).2.2.1.symm
  · have hr : Tendsto (fun t => 2 - unitHeight h t) (𝓝[<] T) (𝓝 (2 - 1)) := h2.sub hq'
    rw [show (2 : ℝ) - 1 = 1 by norm_num] at hr
    exact hr

end RicciFlow.Geometry.Comparison.LeastDiskCapRate
