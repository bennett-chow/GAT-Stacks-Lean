/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.Compact
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-! The cone on the angular unit sphere is isometric to the original Euclidean space. -/

noncomputable section

open Set InnerProductGeometry
open scoped RealInnerProductSpace

namespace Metric

/-- The unit sphere with intrinsic angular distance. -/
@[ext] structure AngularSphere (E : Type*) [NormedAddCommGroup E] where
  val : E
  norm_val : ‖val‖ = 1

namespace AngularSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem val_ne_zero (x : AngularSphere E) : x.val ≠ 0 := by
  intro hz
  have := x.norm_val
  simp [hz] at this

instance : MetricSpace (AngularSphere E) where
  dist x y := angle x.val y.val
  dist_self x := angle_self x.val_ne_zero
  dist_comm x y := angle_comm x.val y.val
  dist_triangle x y z := angle_le_angle_add_angle x.val y.val z.val
  eq_of_dist_eq_zero {x y} h :=
    AngularSphere.ext (eq_of_angle_eq_zero_of_norm_eq h (x.norm_val.trans y.norm_val.symm))

theorem dist_eq_angle (x y : AngularSphere E) : dist x y = angle x.val y.val := rfl

theorem dist_le_pi (x y : AngularSphere E) : dist x y ≤ Real.pi := angle_le_pi _ _

private def ofUnitSphere (x : sphere (0 : E) 1) : AngularSphere E :=
  ⟨x.val, by simp⟩

private theorem continuous_ofUnitSphere : Continuous (ofUnitSphere (E := E)) := by
  rw [continuous_iff_continuous_dist, continuous_iff_continuousAt]
  intro p
  have h₁ : p.1.val ≠ 0 := (ofUnitSphere p.1).val_ne_zero
  have h₂ : p.2.val ≠ 0 := (ofUnitSphere p.2).val_ne_zero
  let g := fun q : sphere (0 : E) 1 × sphere (0 : E) 1 => (q.1.val, q.2.val)
  have hg : Continuous g := continuous_subtype_val.fst'.prodMk continuous_subtype_val.snd'
  exact (continuousAt_angle (x := g p) h₁ h₂).comp (f := g) hg.continuousAt

/-- Retopologizing the ordinary unit sphere by angular distance preserves its compact topology. -/
def unitSphereHomeomorph [FiniteDimensional ℝ E] :
    sphere (0 : E) 1 ≃ₜ AngularSphere E := by
  let e : sphere (0 : E) 1 ≃ AngularSphere E :=
    { toFun := ofUnitSphere
      invFun := fun x => ⟨x.val, by simpa [mem_sphere] using x.norm_val⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Continuous.homeoOfEquivCompactToT2 (f := e) continuous_ofUnitSphere

instance [FiniteDimensional ℝ E] : CompactSpace (AngularSphere E) :=
  (unitSphereHomeomorph (E := E)).surjective.compactSpace unitSphereHomeomorph.continuous

end AngularSphere

namespace EuclideanCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Polar evaluation of the cone with its round unit link. -/
def toVector : EuclideanCone (AngularSphere E) → E
  | vertex => 0
  | ray r u => r.val • u.val

/-- The cone cosine law is precisely the Euclidean polarization identity. -/
theorem isometry_toVector : Isometry (toVector (E := E)) := by
  apply Isometry.of_dist_eq
  intro x y
  cases x with
  | vertex =>
    cases y with
    | vertex => simp
    | ray s v =>
      have hs : (0 : ℝ) < s.val := s.property
      simp [toVector, radius, norm_smul, abs_of_pos hs, v.norm_val]
  | ray r u =>
    cases y with
    | vertex =>
      have hr : (0 : ℝ) < r.val := r.property
      simp [toVector, radius, norm_smul, abs_of_pos hr, u.norm_val]
    | ray s v =>
      apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      rw [dist_ray_ray, coneDistance_sq r.property.le s.property.le]
      change dist (r.val • u.val) (s.val • v.val) ^ 2 = r.val ^ 2 + s.val ^ 2 -
        2 * r.val * s.val * Real.cos (min Real.pi (dist u v))
      rw [min_eq_right (AngularSphere.dist_le_pi u v), dist_eq_norm, norm_sub_sq_real,
        norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos r.property, abs_of_pos s.property, u.norm_val, v.norm_val,
        real_inner_smul_left, real_inner_smul_right,
        inner_eq_cos_angle_of_norm_eq_one u.norm_val v.norm_val, AngularSphere.dist_eq_angle]
      ring

theorem surjective_toVector : Function.Surjective (toVector (E := E)) := by
  intro x
  by_cases hx : x = 0
  · exact ⟨vertex, hx.symm⟩
  · exact ⟨ray ⟨‖x‖, norm_pos_iff.mpr hx⟩ ⟨NormedSpace.normalize x, NormedSpace.norm_normalize hx⟩,
      NormedSpace.norm_smul_normalize x⟩

/-- The pointed model used when the link in Section 5 is a unit round sphere. -/
def roundIsometryEquiv : EuclideanCone (AngularSphere E) ≃ᵢ E :=
  { Equiv.ofBijective toVector ⟨isometry_toVector.injective, surjective_toVector⟩ with
    isometry_toFun := isometry_toVector }

@[simp] theorem roundIsometryEquiv_vertex : roundIsometryEquiv (E := E) vertex = 0 := rfl

end EuclideanCone
end Metric
