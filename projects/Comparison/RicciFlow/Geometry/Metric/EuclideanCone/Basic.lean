/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.Triangle

/-! The Euclidean metric cone over a link, with its vertex and positive radial rays. -/

noncomputable section

open Set

namespace Metric

/-- The vertex is a single point, including for the empty link.
Every other point has a positive radius and a unique direction on the link. -/
inductive EuclideanCone (Y : Type*) where
  | vertex
  | ray (r : Ioi (0 : ℝ)) (y : Y)

namespace EuclideanCone

variable {Y : Type*}

instance : Inhabited (EuclideanCone Y) := ⟨vertex⟩

/-- Radial coordinate measured from the vertex. -/
def radius : EuclideanCone Y → ℝ
  | vertex => 0
  | ray r _ => r.val

theorem radius_nonneg (x : EuclideanCone Y) : 0 ≤ x.radius := by
  cases x with
  | vertex => exact le_rfl
  | ray r _ => exact r.property.le

/-- Nonpositive radii select the vertex. -/
def ofPolar (r : ℝ) (y : Y) : EuclideanCone Y :=
  if h : 0 < r then ray ⟨r, h⟩ y else vertex

@[simp] theorem ofPolar_zero (y : Y) : ofPolar 0 y = vertex := by simp [ofPolar]

theorem ofPolar_pos {r : ℝ} (hr : 0 < r) (y : Y) : ofPolar r y = ray ⟨r, hr⟩ y := dite_eq_left hr

@[simp] theorem radius_ofPolar (r : ℝ) (y : Y) : (ofPolar r y).radius = max r 0 := by
  by_cases hr : 0 < r
  · simp [ofPolar, hr, radius, max_eq_left hr.le]
  · simp [ofPolar, hr, radius, max_eq_right (le_of_not_gt hr)]

variable [MetricSpace Y]

private def coneDist : EuclideanCone Y → EuclideanCone Y → ℝ
  | vertex, z => z.radius
  | x, vertex => x.radius
  | ray r u, ray s v => coneDistance (r.val, u) (s.val, v)

private theorem coneDist_triangle (x y z : EuclideanCone Y) :
    coneDist x z ≤ coneDist x y + coneDist y z := by
  cases x <;> cases y <;> cases z <;> simp only [coneDist, radius, zero_add, add_zero, le_refl]
  case vertex.ray.vertex s _ => exact add_nonneg s.property.le s.property.le
  case vertex.ray.ray s v t w =>
    have h := abs_radius_sub_le_coneDistance (x := (s.val, v)) (y := (t.val, w))
      s.property.le t.property.le
    linarith [neg_abs_le (s.val - t.val)]
  case ray.vertex.ray r u t w => exact coneDistance_le_add_radius r.property.le t.property.le
  case ray.ray.vertex r u s v =>
    have h := abs_radius_sub_le_coneDistance (x := (r.val, u)) (y := (s.val, v))
      r.property.le s.property.le
    linarith [le_abs_self (r.val - s.val)]
  case ray.ray.ray r u s v t w =>
    exact coneDistance_triangle r.property.le s.property.le t.property.le

/-- The cone metric uses the cosine of link distance truncated at π. -/
instance : MetricSpace (EuclideanCone Y) where
  dist := coneDist
  dist_self x := by cases x <;> simp [coneDist, radius, coneDistance_self]
  dist_comm x y := by cases x <;> cases y <;> simp [coneDist, coneDistance_comm]
  dist_triangle := coneDist_triangle
  eq_of_dist_eq_zero := by
    intro x y he
    cases x with
    | vertex =>
      cases y with
      | vertex => rfl
      | ray s _ => exact (s.property.ne' he).elim
    | ray r u =>
      cases y with
      | vertex => exact (r.property.ne' he).elim
      | ray s v =>
        have hp := (coneDistance_eq_zero_iff (x := (r.val, u)) (y := (s.val, v))
          r.property s.property).mp he
        have hrs : r = s := Subtype.ext (congrArg Prod.fst hp)
        exact congrArg₂ ray hrs (congrArg Prod.snd hp)

@[simp] theorem dist_vertex_left (x : EuclideanCone Y) : dist vertex x = x.radius := by
  cases x <;> rfl

@[simp] theorem dist_vertex_right (x : EuclideanCone Y) : dist x vertex = x.radius := by
  rw [dist_comm, dist_vertex_left]

theorem dist_ray_ray (r s : Ioi (0 : ℝ)) (u v : Y) :
    dist (ray r u) (ray s v) = coneDistance (r.val, u) (s.val, v) := rfl

theorem dist_ofPolar_of_nonneg {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (u v : Y) :
    dist (ofPolar r u) (ofPolar s v) = coneDistance (r, u) (s, v) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [coneDistance, Real.sqrt_sq hs, max_eq_left hs]
  rcases hs.eq_or_lt with rfl | hs
  · simp [coneDistance, Real.sqrt_sq hr.le, max_eq_left hr.le]
  rw [ofPolar_pos hr, ofPolar_pos hs, dist_ray_ray]

end EuclideanCone
end Metric
