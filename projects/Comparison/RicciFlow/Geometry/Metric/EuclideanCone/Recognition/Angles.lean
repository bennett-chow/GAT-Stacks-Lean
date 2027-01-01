/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.DilationLaws
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Recovering angles from distances between two points on the unit sphere of a radial limit. -/

noncomputable section

open Set

namespace Metric

variable {X : Type*} [MetricSpace X] {o : X}

/-- The cosine-law angle inferred from the ambient chord of two unit directions. -/
def unitChordAngle (x y : sphere o 1) : ℝ := Real.arccos (1 - dist x y ^ 2 / 2)

theorem dist_unitSphere_le_two (x y : sphere o 1) : dist x y ≤ 2 := by
  have hx : dist x.val o = 1 := x.property
  have hy : dist o y.val = 1 := (dist_comm _ _).trans y.property
  exact (dist_triangle x.val o y.val).trans (by rw [hx, hy]; norm_num)

theorem cos_unitChordAngle (x y : sphere o 1) :
    Real.cos (unitChordAngle x y) = 1 - dist x y ^ 2 / 2 := by
  apply Real.cos_arccos
  · nlinarith only [sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2) |>.mpr
      (dist_unitSphere_le_two x y)]
  · linarith [sq_nonneg (dist x y)]

theorem unitChordAngle_comm (x y : sphere o 1) : unitChordAngle x y = unitChordAngle y x := by
  simp only [unitChordAngle, dist_comm x y]

theorem unitChordAngle_eq_zero_iff {x y : sphere o 1} : unitChordAngle x y = 0 ↔ x = y := by
  constructor
  · intro h
    have hc := cos_unitChordAngle x y
    rw [h, Real.cos_zero] at hc
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : dist x y ^ 2 = 0))
  · rintro rfl; simp [unitChordAngle]

/-- The unit chord has length 2 sin(θ/2), also at antipodal directions. -/
theorem dist_eq_sin_unitChordAngle (x y : sphere o 1) :
    dist x y = 2 * Real.sin (unitChordAngle x y / 2) := by
  let θ := unitChordAngle x y
  have hθ : 0 ≤ θ := Real.arccos_nonneg _
  have hπ : θ ≤ Real.pi := Real.arccos_le_pi _
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (by norm_num)
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])))).mp
  have hc : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    convert Real.cos_two_mul (θ / 2) using 2; ring
  have H := cos_unitChordAngle x y
  change Real.cos θ = _ at H
  change dist x y ^ 2 = (2 * Real.sin (θ / 2)) ^ 2
  nlinarith only [H, hc, Real.sin_sq_add_cos_sq (θ / 2)]

/-- Angular and ambient chord distances induce the same topology on the bounded unit section. -/
theorem unitChordAngle_comparison (x y : sphere o 1) :
    dist x y ≤ unitChordAngle x y ∧ unitChordAngle x y ≤ Real.pi / 2 * dist x y := by
  let θ := unitChordAngle x y
  have hθ : 0 ≤ θ := Real.arccos_nonneg _
  have hπ : θ ≤ Real.pi := Real.arccos_le_pi _
  rw [dist_eq_sin_unitChordAngle]
  change 2 * Real.sin (θ / 2) ≤ θ ∧ θ ≤ Real.pi / 2 * (2 * Real.sin (θ / 2))
  constructor
  · linarith [Real.sin_le (x := θ / 2) (by positivity)]
  · have hh := Real.mul_le_sin (x := θ / 2) (by positivity) (by linarith)
    have hp := mul_le_mul_of_nonneg_left hh Real.pi_pos.le
    field_simp at hp
    linarith

/-- Distances between arbitrary radii, expressed with the angle recovered from unit chords. -/
theorem ConeDilations.dist_sq_radial_units (P : ConeDilations o) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (x y : sphere o 1) :
    dist (P.dilate r hr x.val) (P.dilate s hs y.val) ^ 2 =
      r ^ 2 + s ^ 2 - 2 * r * s * Real.cos (unitChordAngle x y) := by
  rw [P.dist_sq_dilates, show dist x.val o = 1 from x.property,
    show dist y.val o = 1 from y.property, cos_unitChordAngle]
  change _ = r ^ 2 + s ^ 2 - 2 * r * s * (1 - dist x.val y.val ^ 2 / 2)
  ring

end Metric
