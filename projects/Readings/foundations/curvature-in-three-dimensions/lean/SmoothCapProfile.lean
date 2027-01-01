/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A smooth round-to-cylindrical radius profile

The variable of `capSpeed` and `capAngle` is dimensionless. For a cylinder of
radius `a > 0`, the argument of `capRadius a` is meridian arclength. The two
curvature expressions are those of a rotationally symmetric three-metric.
-/

noncomputable section

open Real Set MeasureTheory
open scoped ContDiff

namespace RicciFlow.RotationalCap

/-- Smooth angular speed, equal to one up to π/3 and zero from 2π/3 onward. -/
def capSpeed (x : ℝ) : ℝ := Real.smoothTransition (2 - 3 * x / π)

/-- The polar angle obtained by integrating the angular speed from the pole. -/
def capAngle (x : ℝ) : ℝ := ∫ v in (0 : ℝ)..x, capSpeed v

/-- Radius of a spherical section in the illustrated cap of cylinder radius `a`. -/
def capRadius (a s : ℝ) : ℝ := a * sin (capAngle (s / a))

private theorem speed_smooth : ContDiff ℝ ∞ capSpeed := by
  unfold capSpeed
  fun_prop

private theorem speed_left {x : ℝ} (hx : x ≤ π / 3) : capSpeed x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have h : 3 * x / π ≤ 1 := (div_le_one Real.pi_pos).2 (by linarith)
  linarith

private theorem speed_right {x : ℝ} (hx : 2 * π / 3 ≤ x) : capSpeed x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h : 2 ≤ 3 * x / π := (le_div_iff₀ Real.pi_pos).2 (by linarith)
  linarith

private theorem speed_bounds (x : ℝ) : 0 ≤ capSpeed x ∧ capSpeed x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem speed_antitone : Antitone capSpeed := by
  intro x y hxy
  apply Real.smoothTransition.monotone
  exact sub_le_sub_left (div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le) 2

private theorem speed_reflect (x : ℝ) : capSpeed x + capSpeed (π - x) = 1 := by
  have h (y : ℝ) : Real.smoothTransition y + Real.smoothTransition (1 - y) = 1 := by
    unfold Real.smoothTransition
    rw [sub_sub_cancel, add_comm (expNegInvGlue (1 - y)) (expNegInvGlue y), ← add_div]
    exact div_self (Real.smoothTransition.pos_denom y).ne'
  unfold capSpeed
  rw [show 2 - 3 * (π - x) / π = 1 - (2 - 3 * x / π) by field_simp; ring]
  exact h _

private theorem angle_hasDerivAt (x : ℝ) : HasDerivAt capAngle (capSpeed x) x :=
  intervalIntegral.integral_hasDerivAt_right (speed_smooth.continuous.intervalIntegrable ..)
    speed_smooth.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    speed_smooth.continuous.continuousAt

private theorem angle_smooth : ContDiff ℝ ∞ capAngle := by
  refine contDiff_infty_iff_deriv.2 ⟨fun x => (angle_hasDerivAt x).differentiableAt, ?_⟩
  rw [show deriv capAngle = capSpeed from funext fun x => (angle_hasDerivAt x).deriv]
  exact speed_smooth

private theorem angle_left {x : ℝ} (hx : 0 ≤ x) (hsmall : x ≤ π / 3) : capAngle x = x := by
  calc
    capAngle x = ∫ _ in (0 : ℝ)..x, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hx] at hy
      exact speed_left (hy.2.trans hsmall)
    _ = x := by simp

private theorem transition_area :
    (∫ x in (π / 3)..(2 * π / 3), capSpeed x) = π / 6 := by
  have hmirror :
      (∫ x in (π / 3)..(2 * π / 3), capSpeed (π - x)) =
        ∫ x in (π / 3)..(2 * π / 3), capSpeed x := by
    rw [intervalIntegral.integral_comp_sub_left]
    rw [show π - 2 * π / 3 = π / 3 by ring, show π - π / 3 = 2 * π / 3 by ring]
  have hsum :
      (∫ x in (π / 3)..(2 * π / 3), capSpeed x + capSpeed (π - x)) = π / 3 := by
    calc
      _ = ∫ _ in (π / 3)..(2 * π / 3), (1 : ℝ) :=
        intervalIntegral.integral_congr fun x _ => speed_reflect x
      _ = π / 3 := by simp [intervalIntegral.integral_const]; ring
  have hc : Continuous (fun x : ℝ => capSpeed (π - x)) :=
    speed_smooth.continuous.comp (continuous_const.sub continuous_id)
  rw [intervalIntegral.integral_add (speed_smooth.continuous.intervalIntegrable ..)
    (hc.intervalIntegrable ..), hmirror] at hsum
  linarith

private theorem angle_right {x : ℝ} (hx : 2 * π / 3 ≤ x) : capAngle x = π / 2 := by
  have h₁ : (∫ x in (0 : ℝ)..(π / 3), capSpeed x) = π / 3 :=
    angle_left (by positivity) le_rfl
  have h₂ : (∫ y in (2 * π / 3)..x, capSpeed y) = 0 := by
    calc
      _ = ∫ _ in (2 * π / 3)..x, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le hx] at hy
        exact speed_right hy.1
      _ = 0 := by simp
  have join (u v w : ℝ) :
      (∫ x in u..v, capSpeed x) + (∫ x in v..w, capSpeed x) = ∫ x in u..w, capSpeed x :=
    intervalIntegral.integral_add_adjacent_intervals
      (speed_smooth.continuous.intervalIntegrable ..)
      (speed_smooth.continuous.intervalIntegrable ..)
  unfold capAngle
  rw [← join 0 (2 * π / 3) x, ← join 0 (π / 3) (2 * π / 3), h₁, h₂, transition_area]
  ring

private theorem angle_bounds {x : ℝ} (hx : 0 < x) : 0 < capAngle x ∧ capAngle x ≤ π / 2 := by
  have hm : Monotone capAngle := monotone_of_deriv_nonneg
    (fun t => (angle_hasDerivAt t).differentiableAt)
    (fun t => by rw [(angle_hasDerivAt t).deriv]; exact (speed_bounds t).1)
  constructor
  · by_cases h : x ≤ π / 3
    · rwa [angle_left hx.le h]
    · have he := hm (le_of_not_ge h)
      rw [angle_left (by positivity) le_rfl] at he
      exact lt_of_lt_of_le (by positivity) he
  · by_cases h : x ≤ 2 * π / 3
    · simpa [angle_right (x := 2 * π / 3) le_rfl] using hm h
    · rw [angle_right (le_of_not_ge h)]

private theorem slope_hasDerivAt {a : ℝ} (ha : 0 < a) (s : ℝ) :
    HasDerivAt (capRadius a) (cos (capAngle (s / a)) * capSpeed (s / a)) s := by
  have hd := (hasDerivAt_id s).div_const a
  have ht := (angle_hasDerivAt (s / a)).comp s hd
  have h := ht.sin.const_mul a
  change HasDerivAt (capRadius a) (a * (cos (capAngle (s / a)) *
    (capSpeed (s / a) * (1 / a)))) s at h
  convert h using 1
  field_simp

private theorem radial_second_derivative {a : ℝ} (ha : 0 < a) (s : ℝ) :
    deriv (deriv (capRadius a)) s =
      (-sin (capAngle (s / a)) * (capSpeed (s / a)) ^ 2 +
        cos (capAngle (s / a)) * deriv capSpeed (s / a)) / a := by
  have hsmooth : Differentiable ℝ capSpeed := speed_smooth.differentiable (by simp)
  have hd := (hasDerivAt_id s).div_const a
  have ht := (angle_hasDerivAt (s / a)).comp s hd
  have hc := (hsmooth (s / a)).hasDerivAt.comp s hd
  rw [show deriv (capRadius a) = (fun z => cos (capAngle (z / a)) * capSpeed (z / a)) from
    funext fun z => (slope_hasDerivAt ha z).deriv]
  have hg : HasDerivAt (fun z => cos (capAngle (z / a)) * capSpeed (z / a))
      ((-sin (capAngle (s / a)) * (capSpeed (s / a) * (1 / a))) * capSpeed (s / a) +
      cos (capAngle (s / a)) * (deriv capSpeed (s / a) * (1 / a))) s := ht.cos.mul hc
  rw [hg.deriv]
  ring

/-- A single explicit smooth profile is exactly round near the pole and exactly
cylindrical at the far end. At every positive arclength it has positive radius,
nonnegative radial sectional-curvature expression, and spherical
sectional-curvature expression at least the curvature of that cylinder's
cross-sectional sphere. -/
theorem smooth_cap_profile {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ ∞ (capRadius a) ∧
    (∀ s : ℝ, 0 ≤ s → s ≤ a * (π / 3) → capRadius a s = a * sin (s / a)) ∧
    (∀ s : ℝ, a * (2 * π / 3) ≤ s → capRadius a s = a) ∧
    ∀ s : ℝ, 0 < s →
      0 < capRadius a s ∧
      0 ≤ -deriv (deriv (capRadius a)) s / capRadius a s ∧
      1 / a ^ 2 ≤ (1 - (deriv (capRadius a) s) ^ 2) / (capRadius a s) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold capRadius
    exact contDiff_const.mul (Real.contDiff_sin.comp (angle_smooth.comp (contDiff_id.div_const a)))
  · intro s hs ht
    rw [capRadius, angle_left (div_nonneg hs ha.le) ((div_le_iff₀ ha).2 (by linarith))]
  · intro s hs
    rw [capRadius, angle_right ((le_div_iff₀ ha).2 (by linarith)), Real.sin_pi_div_two, mul_one]
  · intro s hs
    have hx := angle_bounds (div_pos hs ha)
    have hsin : 0 < sin (capAngle (s / a)) := Real.sin_pos_of_pos_of_lt_pi hx.1
      (lt_of_le_of_lt hx.2 (by linarith [Real.pi_pos]))
    have hcos : 0 ≤ cos (capAngle (s / a)) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hx.2⟩
    have fpos : 0 < capRadius a s := mul_pos ha hsin
    refine ⟨fpos, div_nonneg (neg_nonneg.2 ?_) fpos.le, ?_⟩
    · rw [radial_second_derivative ha]
      apply div_nonpos_of_nonpos_of_nonneg _ ha.le
      exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hsin.le) (sq_nonneg _))
        (mul_nonpos_of_nonneg_of_nonpos hcos speed_antitone.deriv_nonpos)
    · rw [(slope_hasDerivAt ha s).deriv]
      have hv := speed_bounds (s / a)
      have hsquare : (capSpeed (s / a)) ^ 2 ≤ 1 := by
        nlinarith [mul_nonneg hv.1 (sub_nonneg.2 hv.2)]
      have hprod := mul_le_mul_of_nonneg_left hsquare (sq_nonneg (cos (capAngle (s / a))))
      calc
        1 / a ^ 2 = (sin (capAngle (s / a))) ^ 2 / (capRadius a s) ^ 2 := by
          unfold capRadius
          field_simp
        _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          nlinarith [Real.sin_sq_add_cos_sq (capAngle (s / a))]

-- End of smooth_cap_profile

/-- At cylinder radius √2, the analytic radial and spherical sectional-curvature
expressions of the actual smooth cap profile give scalar curvature at least one
at every positive arclength. -/
theorem scalar_one_cap_bounds {s : ℝ} (hs : 0 < s) :
    let f := capRadius (√2)
    let radial := -deriv (deriv f) s / f s
    let spherical := (1 - (deriv f s) ^ 2) / (f s) ^ 2
    0 ≤ radial ∧ 1 / 2 ≤ spherical ∧ 1 ≤ 4 * radial + 2 * spherical := by
  obtain ⟨_, hradial, hspherical⟩ :=
    (smooth_cap_profile (a := √2) (by positivity)).2.2.2 s hs
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hspherical
  exact ⟨hradial, hspherical, by linarith⟩

-- End of scalar_one_cap_bounds
end RicciFlow.RotationalCap
