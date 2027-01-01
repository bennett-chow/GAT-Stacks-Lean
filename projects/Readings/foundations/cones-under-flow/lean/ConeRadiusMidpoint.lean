/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Metric.ConeRadius
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Radial distance at an actual midpoint of a metric cone

The cone may have an arbitrary metric space of directions. For endpoints
whose chord is shorter than the path through the vertex, equality in the
cone triangle inequality develops a midpoint into a Euclidean sector.
-/

noncomputable section

open Metric Real

namespace RicciFlow.ConeRadiusMidpoint

private def point (r a : ℝ) : ℂ := ⟨r * Real.cos a, r * Real.sin a⟩

private theorem dist_sq (x y : ℂ) : dist x y ^ 2 = (x.re - y.re) ^ 2 + (x.im - y.im) ^ 2 := by
  rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [pow_two]

private theorem norm_sq (x : ℂ) : ‖x‖^2 = x.re ^ 2 + x.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private theorem point_norm_sq (r a : ℝ) : ‖point r a‖^2 = r ^ 2 := by
  rw [norm_sq]
  dsimp only [point]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq a

private theorem polar_dist_sq (r s a b : ℝ) :
    dist (point r a) (point s b) ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * Real.cos (a - b) := by
  rw [dist_sq, Real.cos_sub]
  dsimp only [point]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq a + s ^ 2 * Real.sin_sq_add_cos_sq b

private theorem cosine_support {r t a D : ℝ} (hn : 0 ≤ D)
    (hD : D ^ 2 = r ^ 2 + t ^ 2 - 2 * r * t * Real.cos a) : r - t * Real.cos a ≤ D := by
  have he : D ^ 2 - (r - t * Real.cos a) ^ 2 = (t * Real.sin a) ^ 2 := by
    rw [hD]
    linear_combination - t ^ 2 * Real.sin_sq_add_cos_sq a
  apply (le_abs_self _).trans
  apply (sq_le_sq₀ (abs_nonneg _) hn).mp
  rw [sq_abs]
  nlinarith only [he, sq_nonneg (t * Real.sin a)]

private theorem capped_triangle {Y : Type*} [PseudoMetricSpace Y] (x y z : Y) :
    min π (dist x z) ≤ min π (dist x y) + min π (dist y z) := by
  rcases le_total (dist x y) π with hxy | hxy
  · rw [min_eq_right hxy]
    rcases le_total (dist y z) π with hyz | hyz
    · rw [min_eq_right hyz]
      exact (min_le_right ..).trans (dist_triangle ..)
    · rw [min_eq_left hyz]
      exact (min_le_left ..).trans (by linarith [dist_nonneg (x := x) (y := y)])
  · rw [min_eq_left hxy]
    exact (min_le_left ..).trans (le_add_of_nonneg_right (le_min Real.pi_pos.le dist_nonneg))

/-- For an actual midpoint between two cone points, the squared radius obeys
the Euclidean quadratic identity whenever their chord misses the vertex. -/
theorem squared_radius_at_midpoint {Y : Type*} [PseudoMetricSpace Y] {x m z : ℝ × Y}
    (hx : 0 ≤ x.1) (hm : 0 ≤ m.1) (hz : 0 ≤ z.1)
    (hshort : coneDistance x z < x.1 + z.1)
    (hleft : coneDistance x m = coneDistance x z / 2)
    (hright : coneDistance m z = coneDistance x z / 2) :
    m.1 ^ 2 = (x.1 ^ 2 + z.1 ^ 2) / 2 - coneDistance x z ^ 2 / 4 := by
  let a := min π (dist x.2 m.2)
  let b := min π (dist m.2 z.2)
  let θ := min π (dist x.2 z.2)
  let D := coneDistance x z
  have ha : 0 ≤ a := le_min Real.pi_pos.le dist_nonneg
  have hb : 0 ≤ b := le_min Real.pi_pos.le dist_nonneg
  have hθ : 0 ≤ θ := le_min Real.pi_pos.le dist_nonneg
  have haπ : a ≤ π := min_le_left ..
  have hbπ : b ≤ π := min_le_left ..
  have hθπ : θ ≤ π := min_le_left ..
  have hθab : θ ≤ a + b := capped_triangle ..
  have hsumpi : a + b < π := by
    by_contra! hsum
    have hcos := Real.strictAntiOn_cos.antitoneOn (show π - a ∈ Set.Icc 0 π from
      ⟨by linarith, by linarith⟩) ⟨hb, hbπ⟩ (by linarith : π - a ≤ b)
    rw [Real.cos_pi_sub] at hcos
    have h1 := cosine_support (coneDistance_nonneg x m) (coneDistance_sq hx hm)
    change x.1 - m.1 * Real.cos a ≤ _ at h1
    have h2' := cosine_support (coneDistance_nonneg m z) (r := z.1) (t := m.1) (a := b)
      (by rw [coneDistance_sq hm hz]; dsimp [b]; ring)
    rw [hleft] at h1
    rw [hright] at h2'
    have hc : Real.cos a + Real.cos b ≤ 0 := by linarith
    nlinarith only [h1, h2', hshort, mul_nonpos_of_nonneg_of_nonpos hm hc]
  let P := point x.1 (-a)
  let T := point m.1 0
  let Q := point z.1 b
  have hP : dist P T = D / 2 := by
    rw [← hleft]
    apply (sq_eq_sq₀ dist_nonneg (coneDistance_nonneg ..)).mp
    rw [polar_dist_sq, coneDistance_sq hx hm, sub_zero, Real.cos_neg]
  have hQ : dist T Q = D / 2 := by
    rw [← hright]
    apply (sq_eq_sq₀ dist_nonneg (coneDistance_nonneg ..)).mp
    rw [polar_dist_sq, coneDistance_sq hm hz, zero_sub, Real.cos_neg]
  have hpq : dist P Q ^ 2 = x.1 ^ 2 + z.1 ^ 2 - 2 * x.1 * z.1 * Real.cos (a + b) := by
    rw [polar_dist_sq, show - a - b= -(a + b) by ring, Real.cos_neg]
  have hge : D ≤ dist P Q := by
    apply (sq_le_sq₀ (coneDistance_nonneg ..) dist_nonneg).mp
    change coneDistance x z ^ 2 ≤ _
    rw [coneDistance_sq hx hz, hpq]
    have hab := Real.strictAntiOn_cos.antitoneOn ⟨hθ, hθπ⟩ ⟨add_nonneg ha hb, hsumpi.le⟩ hθab
    change _ - _ * Real.cos θ ≤ _
    gcongr
  have hPQ : dist P Q = D := le_antisymm
    (by have h := dist_triangle P T Q; rw [hP, hQ] at h; linarith) hge
  have mid : (P.re + Q.re - 2 * T.re) ^ 2 + (P.im + Q.im - 2 * T.im) ^ 2 = 0 := by
    calc
      _ = 2 * dist P T ^ 2 + 2 * dist T Q ^ 2 - dist P Q ^ 2 := by simp only [dist_sq]; ring
      _ = 0 := by rw [hP, hQ, hPQ]; ring
  have midre : P.re + Q.re = 2 * T.re := by
    nlinarith [sq_nonneg (P.im + Q.im - 2 * T.im), sq_nonneg (P.re + Q.re - 2 * T.re)]
  have midim : P.im + Q.im = 2 * T.im := by
    nlinarith [sq_nonneg (P.im + Q.im - 2 * T.im), sq_nonneg (P.re + Q.re - 2 * T.re)]
  have hrad : (P.re + Q.re) ^ 2 + (P.im + Q.im) ^ 2 = 2 * (‖P‖^2+‖Q‖^2) - dist P Q ^ 2 := by
    simp only [dist_sq, norm_sq]
    ring
  rw [midre, midim, hPQ, point_norm_sq, point_norm_sq] at hrad
  change (2 * (m.1 * Real.cos 0)) ^ 2 + (2 * (m.1 * Real.sin 0)) ^ 2 = _ at hrad
  simp only [Real.cos_zero, Real.sin_zero, mul_zero, mul_one, zero_pow (by decide : 2 ≠ 0),
    add_zero] at hrad
  change _ = _ - D ^ 2 / 4
  linarith

/-- Two distances to anchors on the same ray recover the unknown radius in the
three Euclidean sectors actually used by the figure. -/
theorem pictured_two_anchor_squares :
    let A := point 1 0
    let B := point 2 0
    let X := fun θ => point (3 / 2) θ
    (dist A (X 0) ^ 2, dist B (X 0) ^ 2) = (1 / 4, 1 / 4) ∧
    (dist A (X (π / 3)) ^ 2, dist B (X (π / 3)) ^ 2) = (7 / 4, 13 / 4) ∧
    (dist A (X (π / 2)) ^ 2, dist B (X (π / 2)) ^ 2) = (13 / 4, 25 / 4) ∧
    ∀ θ : ℝ, 2 + 2 * dist A (X θ) ^ 2 - dist B (X θ) ^ 2 = (3 / 2 : ℝ) ^ 2 := by
  dsimp only
  simp only [polar_dist_sq, zero_sub, Real.cos_neg, Real.cos_zero, Real.cos_pi_div_three,
    Real.cos_pi_div_two]
  norm_num
  intro θ
  ring

end RicciFlow.ConeRadiusMidpoint
