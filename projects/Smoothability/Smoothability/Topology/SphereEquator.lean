/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Topology.SphereHemisphere
public import TauCeti.Geometry.Sphere.Circle
/-! # Actual equatorial coordinates for the closed-hemisphere decomposition. -/
public section
noncomputable section
open Metric TauCeti
namespace Smoothability

/-- The actual unit circle included in the common boundary of both hemispheres. -/
@[expose] def sphereTwoEquator : C(Sphere1, Sphere2) :=
  (diskToSphereTwo 1 (by norm_num)).comp
    ⟨fun z => ⟨z.val, sphere_subset_closedBall z.property⟩,
      continuous_subtype_val.subtype_mk _⟩

theorem sphereTwoEquator_val (z : Sphere1) :
    (sphereTwoEquator z).val = !₂[0, z.val 0, z.val 1] :=
  diskToSphereTwo_boundary 1 (by norm_num) z

theorem sphereTwoEquator_zero (z : Sphere1) : (sphereTwoEquator z).val 0 = 0 := by
  rw [sphereTwoEquator_val]
  rfl

/-- The equator is a boundary inclusion into either signed closed hemisphere. -/
@[expose] def circleToHemisphereTwo (s : ℝ) : C(Sphere1, ClosedHemisphereTwo s) :=
  ⟨fun z => ⟨sphereTwoEquator z, by rw [sphereTwoEquator_zero, mul_zero]⟩,
    sphereTwoEquator.continuous.subtype_mk _⟩

/-- The original unit circle is homeomorphic to the original equatorial subspace. -/
@[expose] def sphereTwoEquatorHomeomorph :
    Sphere1 ≃ₜ {x : Sphere2 // x.val 0 = 0} where
  toFun z := ⟨sphereTwoEquator z, sphereTwoEquator_zero z⟩
  invFun x := ⟨!₂[x.val.val 1, x.val.val 2], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    have hx := mem_sphere_zero_iff_norm.mp x.val.property
    have hn := EuclideanSpace.real_norm_sq_eq x.val.val
    rw [hx] at hn
    simp only [Fin.sum_univ_three, x.property, zero_pow (by decide : 2 ≠ 0), zero_add] at hn
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    simpa only [one_pow] using hn.symm⟩
  left_inv z := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [sphereTwoEquator_val]
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    rw [sphereTwoEquator_val]
    ext i
    fin_cases i
    · exact x.property.symm
    · rfl
    · rfl
  continuous_toFun := sphereTwoEquator.continuous.subtype_mk _
  continuous_invFun := by
    have hv : Continuous (fun x : {x : Sphere2 // x.val 0 = 0} =>
        (!₂[x.val.val 1, x.val.val 2] : EuclideanSpace ℝ (Fin 2))) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> fun_prop
    exact hv.subtype_mk _

/-- Every point of the actual hemisphere intersection has equatorial coordinates. -/
theorem exists_sphereTwoEquator_eq (x : Sphere2) (hx : x.val 0 = 0) :
    ∃ z : Sphere1, sphereTwoEquator z = x :=
  ⟨sphereTwoEquatorHomeomorph.symm ⟨x, hx⟩,
    congrArg Subtype.val (sphereTwoEquatorHomeomorph.apply_symm_apply ⟨x, hx⟩)⟩

/-- Both hemisphere disk boundaries are the same actual equator map. -/
theorem diskToHemisphereTwo_boundary (s : ℝ) (hs : s ^ 2 = 1) (z : Sphere1) :
    diskToHemisphereTwo s hs ⟨z.val, sphere_subset_closedBall z.property⟩ =
      circleToHemisphereTwo s z := by
  apply Subtype.ext
  apply Subtype.ext
  exact (diskToSphereTwo_boundary s hs z).trans (sphereTwoEquator_val z).symm

end Smoothability
