/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.Basic

/-! Radial similarities of a metric cone, including at the vertex. -/

noncomputable section

open Set

namespace Metric.EuclideanCone

variable {Y : Type*}

/-- Positive homothety of a metric cone. -/
def dilate (c : ℝ) (hc : 0 < c) : EuclideanCone Y → EuclideanCone Y
  | vertex => vertex
  | ray r y => ray ⟨c * r.val, mul_pos hc r.property⟩ y

@[simp] theorem dilate_vertex (c : ℝ) (hc : 0 < c) :
    dilate c hc (vertex : EuclideanCone Y) = vertex := rfl

@[simp] theorem radius_dilate (c : ℝ) (hc : 0 < c) (x : EuclideanCone Y) :
    (dilate c hc x).radius = c * x.radius := by cases x <;> simp [dilate, radius]

theorem dilate_mul (c d : ℝ) (hc : 0 < c) (hd : 0 < d) (x : EuclideanCone Y) :
    dilate c hc (dilate d hd x) = dilate (c * d) (mul_pos hc hd) x := by
  cases x <;> simp [dilate, mul_assoc]

@[simp] theorem dilate_one (x : EuclideanCone Y) : dilate 1 one_pos x = x := by
  cases x <;> simp [dilate]

theorem bijective_dilate (c : ℝ) (hc : 0 < c) :
    Function.Bijective (dilate c hc (Y := Y)) := by
  have h₁ : Function.LeftInverse (dilate c⁻¹ (inv_pos.mpr hc)) (dilate c hc (Y := Y)) := by
    intro x
    simpa only [dilate_mul, inv_mul_cancel₀ hc.ne'] using dilate_one x
  have h₂ : Function.RightInverse (dilate c⁻¹ (inv_pos.mpr hc)) (dilate c hc (Y := Y)) := by
    intro x
    simpa only [dilate_mul, mul_inv_cancel₀ hc.ne'] using dilate_one x
  exact ⟨h₁.injective, h₂.surjective⟩

variable [MetricSpace Y]

theorem dist_dilate (c : ℝ) (hc : 0 < c) (x y : EuclideanCone Y) :
    dist (dilate c hc x) (dilate c hc y) = c * dist x y := by
  cases x with
  | vertex => simp
  | ray r u =>
    cases y with
    | vertex => simp
    | ray s v =>
      exact (coneDistance_radial_mul c (r.val, u) (s.val, v)).trans
        (by rw [abs_of_pos hc, dist_ray_ray])

end Metric.EuclideanCone
