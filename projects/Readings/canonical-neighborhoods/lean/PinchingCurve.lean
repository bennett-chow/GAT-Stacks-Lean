/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # Reading the Hamilton–Ivey curve in units of a = exp(3) K

The equation y log y = level u determines the unique y ≥ 1 pictured in
Chapter 9. The book constructs y using the increasing inverse. These lemmas
apply to any points on that branch satisfying the displayed equations.
-/

namespace RicciFlow.HamiltonIveyCurve

/-- The smooth upper bound for the positive part of normalized scalar curvature. -/
noncomputable def level (u : ℝ) : ℝ := (u + Real.sqrt (u ^ 2 + 1)) / 2

private theorem curve_strictMono : StrictMonoOn (fun x : ℝ => x * Real.log x) (Set.Ici 1) := by
  intro x hx y _ hxy
  change 1 ≤ x at hx
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  calc
    x * Real.log x < x * Real.log y :=
      mul_lt_mul_of_pos_left (Real.log_lt_log hxpos hxy) hxpos
    _ ≤ y * Real.log y :=
      mul_le_mul_of_nonneg_right hxy.le (Real.log_nonneg (hx.trans hxy.le))

private theorem scalar_lt_level (u : ℝ) : u < level u := by
  have hs := Real.sq_sqrt (show 0 ≤ u ^ 2 + 1 by positivity)
  have hn := Real.sqrt_nonneg (u ^ 2 + 1)
  have h : u < Real.sqrt (u ^ 2 + 1) := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ u + Real.sqrt (u ^ 2 + 1) by linarith)]
  unfold level
  linarith

/-- Reading the graph backwards bounds the magnitude of negative sectional curvature. -/
theorem bound_of_curve_height {X u y : ℝ} (hy : 1 ≤ y)
    (hheight : y * Real.log y = level u) (hpinch : X * Real.log X ≤ u) :
    X / 2 ≤ y / 2 := by
  by_contra! h
  have hyX : y < X := by linarith
  have hcurve := curve_strictMono hy (hy.trans hyX.le) hyX
  change y * Real.log y < X * Real.log X at hcurve
  linarith [scalar_lt_level u]

private theorem level_ratio_lt {u t : ℝ} (hu : 0 < u) (hut : u < t) :
    level t / t < level u / u := by
  have ht := hu.trans hut
  have su := Real.sq_sqrt (show 0 ≤ u ^ 2 + 1 by positivity)
  have st := Real.sq_sqrt (show 0 ≤ t ^ 2 + 1 by positivity)
  have hsq : (Real.sqrt (t ^ 2 + 1) * u) ^ 2 < (Real.sqrt (u ^ 2 + 1) * t) ^ 2 := by
    rw [mul_pow, mul_pow, su, st]
    nlinarith [mul_pos (sub_pos.mpr hut) (add_pos ht hu)]
  have hcross := (sq_lt_sq₀ (by positivity) (by positivity)).mp hsq
  apply (div_lt_div_iff₀ ht hu).mpr
  unfold level
  linarith only [hcross]

/-- If the scalar height increases, the secant of the smooth pinching function flattens.
Its ordinate is y/2 and its abscissa is the scalar value itself. -/
theorem secant_strictly_decreases {u t y z : ℝ} (hu : 0 < u) (hut : u < t)
    (hy : 1 ≤ y) (hz : 1 ≤ z) (hyu : y * Real.log y = level u)
    (hzt : z * Real.log z = level t) :
    (z / 2) / t < (y / 2) / u := by
  have ht := hu.trans hut
  have hlevels : level u < level t := by
    unfold level
    have h := Real.sqrt_le_sqrt (show u ^ 2 + 1 ≤ t ^ 2 + 1 by
      nlinarith [mul_pos (sub_pos.mpr hut) (add_pos ht hu)])
    linarith
  have hyz : y < z := by
    by_contra! h
    have hc := curve_strictMono.monotoneOn hz hy h
    change z * Real.log z ≤ y * Real.log y at hc
    linarith
  have hlog : 0 < Real.log y := by
    have hp : 0 < y * Real.log y := hyu.symm ▸ hu.trans (scalar_lt_level u)
    exact pos_of_mul_pos_right hp (by linarith)
  have hloglt := Real.log_lt_log (show 0 < y by linarith) hyz
  have hcross := (div_lt_div_iff₀ ht hu).mp (level_ratio_lt hu hut)
  rw [← hzt, ← hyu] at hcross
  have hprod : z * u * Real.log y < y * t * Real.log y := by
    calc
      z * u * Real.log y ≤ z * u * Real.log z :=
        mul_le_mul_of_nonneg_left hloglt.le (by positivity)
      _ < y * t * Real.log y := by linarith only [hcross]
  have hzuyt := lt_of_mul_lt_mul_right hprod hlog.le
  apply (div_lt_div_iff₀ ht hu).mpr
  linarith only [hzuyt]

end RicciFlow.HamiltonIveyCurve
