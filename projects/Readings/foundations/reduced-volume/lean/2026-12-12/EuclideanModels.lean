/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Model calculations for reduced volume

In square-root time the flat action is ordinary kinetic energy. In one dimension
the reduced-volume density at time `τ` comes from rescaling the fixed density
`exp (-v²) / √π` by the length factor `2 √τ`. On the flat circle the interval
of velocities giving shortest lifts has half-width `b / (4 √τ)`.
-/

noncomputable section

open MeasureTheory Real

namespace RicciFlow.ReducedVolume

/-- On the unit square-root-time interval, a continuous velocity with displacement
`q - p` has at least the kinetic energy of the constant velocity `q - p`. -/
theorem straight_segment_energy_le {p q : ℝ} {u : ℝ → ℝ} (hu : Continuous u)
    (hend : (∫ r in (0 : ℝ)..1, u r) = q - p) :
    (q - p) ^ 2 / 2 ≤ (∫ r in (0 : ℝ)..1, u r ^ 2) / 2 := by
  let d := q - p
  have hsq : 0 ≤ ∫ r in (0 : ℝ)..1, (u r - d) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (by norm_num) fun r => sq_nonneg _
  have expand (r : ℝ) : (u r - d) ^ 2 = (u r ^ 2 - (2 * d) * u r) + d ^ 2 := by ring
  simp_rw [expand] at hsq
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, hend, intervalIntegral.integral_const] at hsq
  · dsimp [d] at hsq
    simp only [sub_zero] at hsq
    nlinarith
  all_goals (apply Continuous.intervalIntegrable; fun_prop)

/-- At any positive terminal time, a quarter of the time traverses half of the
straight segment in the minimizing parametrization. -/
theorem straight_segment_quarter_time (p q : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    p + √((τ / 4) / τ) * (q - p) = (p + q) / 2 := by
  rw [show (τ / 4) / τ = 1 / 4 by field_simp]
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one,
    show √(4 : ℝ) = 2 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
  ring

/-- The one-dimensional density in the initial velocity coordinate. -/
def velocityDensity (v : ℝ) : ℝ := exp (-(v ^ 2)) / √π

/-- The Euclidean density at displacement `x` in endpoint coordinates. -/
def endpointDensity (τ x : ℝ) : ℝ :=
  velocityDensity (x / (2 * √τ)) / (2 * √τ)

/-- In the fixed displacement coordinate this is the usual one-dimensional
Euclidean heat kernel, with variance `2 τ`. -/
theorem endpointDensity_eq {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    endpointDensity τ x = exp (-(x ^ 2) / (4 * τ)) / √(4 * π * τ) := by
  have hs : √(4 : ℝ) = 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have hexp : -(x / (2 * √τ)) ^ 2 = -(x ^ 2) / (4 * τ) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hτ.le, neg_div]
    norm_num
  rw [endpointDensity, velocityDensity, hexp, Real.sqrt_mul (by positivity : 0 ≤ 4 * π),
    Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), hs]
  ring

/-- Changing from the physical endpoint to the velocity coordinate preserves the
whole mass at every positive backward time. -/
theorem integral_endpointDensity {τ : ℝ} (hτ : 0 < τ) :
    (∫ x : ℝ, endpointDensity τ x) = 1 := by
  have hs : 0 < 2 * √τ := by positivity
  have hg : (∫ v : ℝ, exp (-(v ^ 2))) = √π := by
    simpa using integral_gaussian 1
  change (∫ x : ℝ, velocityDensity (x / (2 * √τ)) / (2 * √τ)) = 1
  rw [integral_div, Measure.integral_comp_div velocityDensity, abs_of_pos hs, smul_eq_mul]
  change (2 * √τ * (∫ v : ℝ, exp (-(v ^ 2)) / √π)) / (2 * √τ) = 1
  rw [integral_div, hg]
  field_simp [ne_of_gt hs, ne_of_gt (Real.sqrt_pos.2 Real.pi_pos)]

/-- The complete Gaussian band with endpoints `2 √τ · a` and `2 √τ · b`
also preserves its mass during dilation. -/
theorem integral_endpointDensity_band {τ : ℝ} (hτ : 0 < τ) (a b : ℝ) :
    (∫ x in (2 * √τ * a)..(2 * √τ * b), endpointDensity τ x) =
      ∫ v in a..b, velocityDensity v := by
  have hs : 2 * √τ ≠ 0 := by positivity
  simp only [endpointDensity, intervalIntegral.integral_div,
    intervalIntegral.integral_comp_div _ hs, mul_div_cancel_left₀ _ hs, smul_eq_mul]

/-- For a circle of circumference `b`, a lifted displacement has its full length
as distance downstairs exactly through the cut, including the antipodal tie. -/
theorem circle_lift_minimizes_iff {b τ : ℝ} (hb : 0 < b) (hτ : 0 < τ) (v : ℝ) :
    ‖((2 * √τ * v : ℝ) : AddCircle b)‖ = |2 * √τ * v| ↔ |v| ≤ b / (4 * √τ) := by
  rw [AddCircle.norm_coe_eq_abs_iff _ hb.ne', abs_of_pos hb, abs_mul,
    abs_of_pos (show 0 < 2 * √τ by positivity), le_div_iff₀ (show 0 < 4 * √τ by positivity)]
  constructor <;> intro h <;> nlinarith

private theorem velocityDensity_continuous : Continuous velocityDensity := by
  unfold velocityDensity
  fun_prop

private theorem velocityDensity_pos (v : ℝ) : 0 < velocityDensity v := by
  unfold velocityDensity
  positivity

/-- A later time removes two tails of positive Gaussian mass from the interval
of minimizing initial vectors on a flat circle of circumference `b > 0`. -/
theorem circle_velocity_mass_strictAnti {b : ℝ} (hb : 0 < b) :
    StrictAntiOn (fun τ : ℝ => ∫ v in -(b / (4 * √τ))..b / (4 * √τ), velocityDensity v)
      (Set.Ioi 0) := by
  intro s hs t ht hst
  have hs' : 0 < s := hs
  have ht' : 0 < t := ht
  let a := b / (4 * √s)
  let c := b / (4 * √t)
  have hca : c < a := div_lt_div_of_pos_left hb (by positivity)
    (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hs'.le hst) (by norm_num))
  have hi (x y : ℝ) := velocityDensity_continuous.intervalIntegrable (μ := volume) x y
  have left := intervalIntegral.intervalIntegral_pos_of_pos (hi (-a) (-c)) velocityDensity_pos
    (neg_lt_neg hca)
  have right := intervalIntegral.intervalIntegral_pos_of_pos (hi c a) velocityDensity_pos hca
  change (∫ v in -c..c, velocityDensity v) < ∫ v in -a..a, velocityDensity v
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (hi (-a) (-c)) (hi (-c) c)
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (hi (-a) c) (hi c a)
  linarith

/-- For the explicit shrinking-round-three-sphere formula at parameter `u > 0`,
the gap below the bound `3 / 2` is positive and decays at least as fast as `1 / u`. -/
theorem round_sphere_minimum_gap {u : ℝ} (hu : 0 < u) :
    0 < 3 / 2 - 3 / 2 * (1 - arctan u / u) ∧
      3 / 2 - 3 / 2 * (1 - arctan u / u) ≤ 3 * π / (4 * u) := by
  have hnorm : 3 / 2 - 3 / 2 * (1 - arctan u / u) = (3 / 2) * (arctan u / u) := by ring
  rw [hnorm]
  constructor
  · exact mul_pos (by norm_num) (div_pos (arctan_pos.mpr hu) hu)
  · have h := arctan_lt_pi_div_two u
    field_simp [hu.ne']
    linarith

end RicciFlow.ReducedVolume
