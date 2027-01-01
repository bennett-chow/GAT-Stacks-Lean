/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.Recognition.AngularTriangle
import RicciFlow.Geometry.Metric.EuclideanCone.Compact

/-! Cone recognition from the single quadratic dilation identity, including the singleton case. -/

noncomputable section

open Set

namespace Metric.ConeDilations

variable {X : Type*} [MetricSpace X] {o : X}

/-- The unit sphere about o, equipped below with its intrinsic angular distance. -/
def UnitLink (_P : ConeDilations o) : Type _ := ↥(sphere o 1)

variable (P : ConeDilations o)

instance : MetricSpace P.UnitLink := by
  change MetricSpace (sphere o 1)
  apply MetricSpace.ofDistTopology unitChordAngle
  · intro x; exact unitChordAngle_eq_zero_iff.mpr rfl
  · exact unitChordAngle_comm
  · exact P.unitChordAngle_triangle
  · intro U
    constructor
    · intro hU x hx
      obtain ⟨r, hr, h⟩ := isOpen_iff.mp hU x hx
      exact ⟨r, hr, fun y hy => h ((dist_comm y x).trans_le
        (unitChordAngle_comparison x y).1 |>.trans_lt hy)⟩
    · intro hU
      refine isOpen_iff.mpr fun x hx => ?_
      obtain ⟨r, hr, h⟩ := hU x hx
      have hp : 0 < Real.pi / 2 := half_pos Real.pi_pos
      refine ⟨r / (Real.pi / 2), div_pos hr hp, fun y hy => h y ?_⟩
      have hd := (lt_div_iff₀ hp).mp ((dist_comm x y).trans_lt hy)
      exact (unitChordAngle_comparison x y).2.trans_lt ((mul_comm _ _).trans_lt hd)
  · exact fun _ _ h => unitChordAngle_eq_zero_iff.mp h

instance [ProperSpace X] : CompactSpace P.UnitLink :=
  isCompact_iff_compactSpace.mp (isCompact_sphere o 1)

namespace UnitLink

/-- The point of the original space underlying a direction. -/
def point (x : P.UnitLink) : X := (show sphere o 1 from x).val

theorem dist_point_center (x : P.UnitLink) : dist (point P x) o = 1 :=
  (show sphere o 1 from x).property

theorem dist_eq_angle (x y : P.UnitLink) :
    dist x y = unitChordAngle (show sphere o 1 from x) (show sphere o 1 from y) := rfl

end UnitLink

/-- Radius and direction determine the corresponding point of the original space. -/
def fromPolar : EuclideanCone P.UnitLink → X
  | .vertex => o
  | .ray r x => P.dilate r.val r.property (UnitLink.point P x)

theorem isometry_fromPolar : Isometry P.fromPolar := by
  apply Isometry.of_dist_eq
  intro x y
  cases x with
  | vertex =>
    cases y with
    | vertex => simp [fromPolar]
    | ray s v =>
      rw [dist_comm (P.fromPolar _), EuclideanCone.dist_vertex_left]
      change dist (P.dilate _ _ _) o = s.val
      exact (P.dist_dilate_center s.property (UnitLink.point P v)).trans
        (by rw [UnitLink.dist_point_center, mul_one])
  | ray r u =>
    cases y with
    | vertex =>
      rw [EuclideanCone.dist_vertex_right]
      change dist (P.dilate _ _ _) o = r.val
      exact (P.dist_dilate_center r.property (UnitLink.point P u)).trans
        (by rw [UnitLink.dist_point_center, mul_one])
    | ray s v =>
      apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      rw [EuclideanCone.dist_ray_ray, coneDistance_sq r.property.le s.property.le]
      have h := P.dist_sq_radial_units r.property s.property (show sphere o 1 from u)
        (show sphere o 1 from v)
      change _ = r.val ^ 2 + s.val ^ 2 - 2 * r.val * s.val * Real.cos (min Real.pi (dist u v))
      rw [min_eq_right (show dist u v ≤ Real.pi from Real.arccos_le_pi _)]
      exact h

theorem surjective_fromPolar : Function.Surjective P.fromPolar := by
  intro x
  by_cases hx : x = o
  · exact ⟨.vertex, hx.symm⟩
  let r := dist x o
  have hr : 0 < r := dist_pos.mpr hx
  let y := P.dilate r⁻¹ (inv_pos.mpr hr) x
  have hy : dist y o = 1 := (P.dist_dilate_center (inv_pos.mpr hr) x).trans (inv_mul_cancel₀ hr.ne')
  let u : P.UnitLink := (⟨y, hy⟩ : sphere o 1)
  exact ⟨.ray ⟨r, hr⟩ u, P.dilate_inv hr x⟩

/-- Recognition theorem. The link is compact whenever the original metric space is proper. -/
def polarIsometry : EuclideanCone P.UnitLink ≃ᵢ X where
  toEquiv := Equiv.ofBijective P.fromPolar ⟨P.isometry_fromPolar.injective, P.surjective_fromPolar⟩
  isometry_toFun := P.isometry_fromPolar

theorem polarIsometry_vertex : P.polarIsometry EuclideanCone.vertex = o := rfl

end Metric.ConeDilations
