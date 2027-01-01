/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.TwoSidedFixedPoints
import RicciFlow.LinearAlgebra.Quaternion.OrientedNormalForm

/-! # Sphere stabilizers and the kernel of the two-sided quaternion action

A pair of unit quaternions fixes a point of the unit sphere exactly when its
factors have the same real part. Its action on the whole four-space is the
identity exactly for the two diagonal central signs.
-/

namespace IndexTheory.SphericalCotangentDefect

open scoped Quaternion
open IndexTheory.SU2Character

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : E4) 1

/-- Equal real parts characterize actual unit-sphere fixed points of a quaternion pair. -/
theorem exists_quaternionTwoSidedAction_fixed_iff (u v : unitary ℍ) :
    (∃ x : S3, quaternionTwoSidedAction (u, v) (x : E4) = x) ↔
      (u : ℍ).re = (v : ℍ).re := by
  constructor
  · rintro ⟨x, hx⟩
    let y := Quaternion.linearIsometryEquivTuple.symm (x : E4)
    have hyn : ‖y‖ = 1 := by
      simpa only [y, LinearIsometryEquiv.norm_map] using
        mem_sphere_zero_iff_norm.mp x.property
    have hy : y ≠ 0 := by intro h; simp [h] at hyn
    have he : (u : ℍ) * y = y * (v : ℍ) :=
      (quaternionTwoSidedAction_fixed_iff u v x).mp hx
    have hu : (u : ℍ) = (y * (v : ℍ)) * y⁻¹ := by
      rw [← he, mul_assoc, mul_inv_cancel₀ hy, mul_one]
    calc
      (u : ℍ).re = ((y * (v : ℍ)) * y⁻¹).re := congrArg (fun a : ℍ => a.re) hu
      _ = (y⁻¹ * (y * (v : ℍ))).re := by simp only [Quaternion.re_mul]; ring
      _ = (v : ℍ).re := by rw [← mul_assoc, inv_mul_cancel₀ hy, one_mul]
  · intro hre
    have hn : Quaternion.normSq (u : ℍ) = Quaternion.normSq (v : ℍ) := by
      rw [normSq_eq_one_of_mem_unitary u.property, normSq_eq_one_of_mem_unitary v.property]
    have hi : imNorm (u : ℍ) = imNorm (v : ℍ) := by
      apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp
      change imNorm (u : ℍ) ^ 2 = imNorm (v : ℍ) ^ 2
      rw [imNorm_sq, imNorm_sq]
      rw [Quaternion.normSq_def', Quaternion.normSq_def', hre] at hn
      linarith
    obtain ⟨b, hb, hbu⟩ := Quaternion.exists_unit_intertwiner_normal (u : ℍ)
    obtain ⟨c, hc, hcv⟩ := Quaternion.exists_unit_intertwiner_normal (v : ℍ)
    have hb0 : b ≠ 0 := by intro h; simp [h] at hb
    let y := b⁻¹ * c
    have hy : Quaternion.normSq y = 1 := by
      dsimp [y]
      rw [map_mul, map_inv₀, hb, hc, inv_one, one_mul]
    have he : (u : ℍ) * y = y * (v : ℍ) := by
      dsimp [y]
      calc
        _ = b⁻¹ * ((b * (u : ℍ)) * (b⁻¹ * c)) := by
          simp only [mul_assoc, inv_mul_cancel_left₀ hb0]
        _ = b⁻¹ * (((⟨(v : ℍ).re, imNorm (v : ℍ), 0, 0⟩ : ℍ) * b) * (b⁻¹ * c)) := by
          rw [hbu, hre, hi]
        _ = b⁻¹ * ((⟨(v : ℍ).re, imNorm (v : ℍ), 0, 0⟩ : ℍ) * c) := by
          simp only [mul_assoc, mul_inv_cancel_left₀ hb0]
        _ = b⁻¹ * (c * (v : ℍ)) := by rw [hcv]
        _ = _ := by rw [mul_assoc]
    refine ⟨⟨Quaternion.linearIsometryEquivTuple y, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      rw [Quaternion.normSq_eq_norm_mul_self] at hy
      nlinarith [norm_nonneg y]
    · apply (quaternionTwoSidedAction_fixed_iff _ _ _).mpr
      simpa only [LinearIsometryEquiv.symm_apply_apply] using he

/-- The kernel consists exactly of the two simultaneous central signs. -/
theorem quaternionTwoSidedAction_eq_one_iff (u v : unitary ℍ) :
    quaternionTwoSidedAction (u, v) = 1 ↔
      u = v ∧ ((u : ℍ) = 1 ∨ (u : ℍ) = -1) := by
  constructor
  · intro ha
    have hfixed (y : ℍ) : (u : ℍ) * y = y * (v : ℍ) := by
      have h : quaternionTwoSidedAction (u, v)
          (Quaternion.linearIsometryEquivTuple y) = Quaternion.linearIsometryEquivTuple y := by
        rw [ha]
        rfl
      simpa only [LinearIsometryEquiv.symm_apply_apply] using
        (quaternionTwoSidedAction_fixed_iff u v _).mp h
    have huv : u = v := Subtype.ext (by simpa using hfixed 1)
    refine ⟨huv, ?_⟩
    subst v
    have hI := congrArg (fun a : ℍ => a.imK) (hfixed (⟨0, 0, 1, 0⟩ : ℍ))
    have hJ := congrArg (fun a : ℍ => a.imK) (hfixed (⟨0, 1, 0, 0⟩ : ℍ))
    have hK := congrArg (fun a : ℍ => a.imJ) (hfixed (⟨0, 1, 0, 0⟩ : ℍ))
    norm_num [Quaternion.imK_mul, Quaternion.imJ_mul] at hI hJ hK
    have hi : (u : ℍ).imI = 0 := by linarith
    have hj : (u : ℍ).imJ = 0 := by linarith
    have hk : (u : ℍ).imK = 0 := by linarith
    have hn := normSq_eq_one_of_mem_unitary u.property
    rw [Quaternion.normSq_def', hi, hj, hk] at hn
    have hr : (u : ℍ).re = 1 ∨ (u : ℍ).re = -1 :=
      sq_eq_one_iff.mp (by nlinarith only [hn])
    rcases hr with hr | hr
    · left
      ext <;> simp [hr, hi, hj, hk]
    · right
      ext <;> simp [hr, hi, hj, hk]
  · rintro ⟨rfl, hu⟩
    ext x : 1
    change quaternionTwoSidedAction (u, u) x = x
    apply (quaternionTwoSidedAction_fixed_iff _ _ _).mpr
    rcases hu with hu | hu <;> simp [hu]

end IndexTheory.SphericalCotangentDefect
