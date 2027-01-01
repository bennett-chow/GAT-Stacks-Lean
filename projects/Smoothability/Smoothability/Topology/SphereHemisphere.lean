/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import TauCeti.Topology.Sphere.Suspension
public import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! # Actual closed-disk coordinates for the hemispheres of the Euclidean two-sphere. -/
public section
noncomputable section
open Metric TauCeti
namespace Smoothability

abbrev ClosedDiskTwo := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The nonnegative height of a unit hemisphere over the actual closed two-disk. -/
@[expose] def hemisphereHeight (x : ClosedDiskTwo) : ℝ := Real.sqrt (1 - ‖x.val‖ ^ 2)

theorem hemisphereHeight_sq (x : ClosedDiskTwo) :
    hemisphereHeight x ^ 2 = 1 - ‖x.val‖ ^ 2 := by
  have h := mem_closedBall_zero_iff.mp x.property
  exact Real.sq_sqrt (by nlinarith [norm_nonneg x.val])

/-- The signed closed hemisphere, with its original sphere subspace topology. -/
abbrev ClosedHemisphereTwo (s : ℝ) := {x : Sphere2 // 0 ≤ s * x.val 0}

/-- The actual disk parameterization of either hemisphere; the sign satisfies `s²=1`. -/
@[expose] def diskToHemisphereTwo (s : ℝ) (hs : s ^ 2 = 1) :
    C(ClosedDiskTwo, ClosedHemisphereTwo s) where
  toFun x :=
    ⟨⟨!₂[s * hemisphereHeight x, x.val 0, x.val 1], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hx := EuclideanSpace.real_norm_sq_eq x.val
      simp only [Fin.sum_univ_two] at hx
      rw [mul_pow, hs, one_mul, hemisphereHeight_sq]
      linarith⟩, by
      change 0 ≤ s * (s * hemisphereHeight x)
      rw [← mul_assoc, ← pow_two, hs, one_mul]
      exact Real.sqrt_nonneg _⟩
  continuous_toFun := by
    have hv : Continuous (fun x : ClosedDiskTwo =>
        (!₂[s * hemisphereHeight x, x.val 0, x.val 1] : EuclideanSpace ℝ (Fin 3))) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      all_goals unfold hemisphereHeight
      all_goals fun_prop
    exact (hv.subtype_mk _).subtype_mk _

/-- Dropping the signed height gives a point in the actual closed disk. -/
@[expose] def hemisphereTwoToDisk (s : ℝ) : C(ClosedHemisphereTwo s, ClosedDiskTwo) where
  toFun x := ⟨!₂[x.val.val 1, x.val.val 2], by
    rw [mem_closedBall_zero_iff]
    have hx := mem_sphere_zero_iff_norm.mp x.val.property
    have hn := EuclideanSpace.real_norm_sq_eq x.val.val
    rw [hx] at hn
    simp only [Fin.sum_univ_three] at hn
    have hd := EuclideanSpace.real_norm_sq_eq (!₂[x.val.val 1, x.val.val 2])
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hd
    nlinarith [sq_nonneg (x.val.val 0),
      norm_nonneg (!₂[x.val.val 1, x.val.val 2])]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> fun_prop

/-- The disk-to-hemisphere map keeps both horizontal coordinates. -/
theorem hemisphereTwoToDisk_diskToHemisphereTwo (s : ℝ) (hs : s ^ 2 = 1)
    (x : ClosedDiskTwo) : hemisphereTwoToDisk s (diskToHemisphereTwo s hs x) = x := by
  apply Subtype.ext
  ext i
  fin_cases i <;> rfl

/-- The sign condition uniquely recovers the height from the horizontal coordinates. -/
theorem diskToHemisphereTwo_hemisphereTwoToDisk (s : ℝ) (hs : s ^ 2 = 1)
    (x : ClosedHemisphereTwo s) : diskToHemisphereTwo s hs (hemisphereTwoToDisk s x) = x := by
  have hx := mem_sphere_zero_iff_norm.mp x.val.property
  have hn := EuclideanSpace.real_norm_sq_eq x.val.val
  rw [hx] at hn
  simp only [Fin.sum_univ_three] at hn
  have hd : ‖(hemisphereTwoToDisk s x).val‖ ^ 2 =
      x.val.val 1 ^ 2 + x.val.val 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [hemisphereTwoToDisk, Fin.sum_univ_two]
  have hh : hemisphereHeight (hemisphereTwoToDisk s x) = s * x.val.val 0 := by
    unfold hemisphereHeight
    have he : 1 - ‖(hemisphereTwoToDisk s x).val‖ ^ 2 = (s * x.val.val 0) ^ 2 := by
      rw [hd, mul_pow, hs, one_mul]
      nlinarith
    rw [he, Real.sqrt_sq (x.property)]
  apply Subtype.ext
  apply Subtype.ext
  ext i
  fin_cases i
  · change s * hemisphereHeight (hemisphereTwoToDisk s x) = x.val.val 0
    rw [hh, ← mul_assoc, ← pow_two, hs, one_mul]
  · rfl
  · rfl

/-- The original closed two-disk is homeomorphic to either actual closed hemisphere. -/
@[expose] def closedDiskTwoHemisphereHomeomorph (s : ℝ) (hs : s ^ 2 = 1) :
    ClosedDiskTwo ≃ₜ ClosedHemisphereTwo s where
  toFun := diskToHemisphereTwo s hs
  invFun := hemisphereTwoToDisk s
  left_inv := hemisphereTwoToDisk_diskToHemisphereTwo s hs
  right_inv := diskToHemisphereTwo_hemisphereTwoToDisk s hs
  continuous_toFun := (diskToHemisphereTwo s hs).continuous
  continuous_invFun := (hemisphereTwoToDisk s).continuous

/-- The hemisphere parameterization regarded as a map to the original sphere. -/
@[expose] def diskToSphereTwo (s : ℝ) (hs : s ^ 2 = 1) : C(ClosedDiskTwo, Sphere2) :=
  ⟨fun x => (diskToHemisphereTwo s hs x).val,
    continuous_subtype_val.comp (diskToHemisphereTwo s hs).continuous⟩

/-- Both signed hemisphere maps have precisely the same actual equatorial values. -/
theorem diskToSphereTwo_boundary (s : ℝ) (hs : s ^ 2 = 1)
    (z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (diskToSphereTwo s hs ⟨z.val, sphere_subset_closedBall z.property⟩).val =
      !₂[0, z.val 0, z.val 1] := by
  have hz := mem_sphere_zero_iff_norm.mp z.property
  simp [diskToSphereTwo, diskToHemisphereTwo, hemisphereHeight, hz]

/-- The image of the actual disk parameterization is exactly the closed signed hemisphere. -/
theorem range_diskToSphereTwo (s : ℝ) (hs : s ^ 2 = 1) :
    Set.range (diskToSphereTwo s hs) = {x : Sphere2 | 0 ≤ s * x.val 0} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (diskToHemisphereTwo s hs y).property
  · intro hx
    refine ⟨hemisphereTwoToDisk s ⟨x, hx⟩, ?_⟩
    exact congrArg Subtype.val (diskToHemisphereTwo_hemisphereTwoToDisk s hs ⟨x, hx⟩)

/-- Each signed hemisphere is closed in the original sphere. -/
theorem isClosed_hemisphereTwo (s : ℝ) :
    IsClosed {x : Sphere2 | 0 ≤ s * x.val 0} :=
  isClosed_le continuous_const (by fun_prop)

/-- The two actual closed hemispheres cover the whole original sphere. -/
theorem hemisphereTwo_union :
    {x : Sphere2 | 0 ≤ x.val 0} ∪ {x : Sphere2 | x.val 0 ≤ 0} = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact le_total 0 (x.val 0)

/-- Their intersection is exactly the original equator. -/
theorem hemisphereTwo_inter :
    {x : Sphere2 | 0 ≤ x.val 0} ∩ {x : Sphere2 | x.val 0 ≤ 0} =
      {x : Sphere2 | x.val 0 = 0} := by
  ext x
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

end Smoothability
