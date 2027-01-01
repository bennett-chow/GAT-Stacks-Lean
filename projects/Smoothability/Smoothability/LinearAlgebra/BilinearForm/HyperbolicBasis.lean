/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.BilinearForm.EvenCore
public import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-! # A perfect integral form with an isotropic basis is a hyperbolic plane -/

public section

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℤ V]

/-- Expand the form in an actual integral basis of two isotropic vectors. -/
theorem apply_eq_cross_of_isotropic_basis (B : LinearMap.BilinForm ℤ V) (hB : B.IsSymm)
    (e : V ≃ₗ[ℤ] ℤ × ℤ)
    (h₁ : B (e.symm (1, 0)) (e.symm (1, 0)) = 0)
    (h₂ : B (e.symm (0, 1)) (e.symm (0, 1)) = 0) (x y : V) :
    B x y = ((e x).1 * (e y).2 + (e x).2 * (e y).1) *
      B (e.symm (1, 0)) (e.symm (0, 1)) := by
  have hexp (a : V) : a = (e a).1 • e.symm (1, 0) + (e a).2 • e.symm (0, 1) := by
    apply e.injective
    simp only [map_add]
    ext <;> simp
  have hs : B (e.symm (0, 1)) (e.symm (1, 0)) =
      B (e.symm (1, 0)) (e.symm (0, 1)) := hB.eq _ _
  calc
    B x y = B ((e x).1 • e.symm (1, 0) + (e x).2 • e.symm (0, 1))
        ((e y).1 • e.symm (1, 0) + (e y).2 • e.symm (0, 1)) :=
      congrArg₂ (fun a b => B a b) (hexp x) (hexp y)
    _ = _ := by
      simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply,
        zsmul_eq_mul, Int.cast_id,
        h₁, h₂, hs]
      ring

/-- Perfectness forces the off-diagonal coefficient of an isotropic integral basis to be a unit. -/
theorem isUnit_cross_of_isotropic_basis (B : LinearMap.BilinForm ℤ V) (hB : B.IsSymm)
    [B.IsPerfPair] (e : V ≃ₗ[ℤ] ℤ × ℤ)
    (h₁ : B (e.symm (1, 0)) (e.symm (1, 0)) = 0)
    (h₂ : B (e.symm (0, 1)) (e.symm (0, 1)) = 0) :
    IsUnit (B (e.symm (1, 0)) (e.symm (0, 1))) := by
  obtain ⟨x, hx⟩ := (LinearMap.IsPerfPair.bijective_left B).surjective
    ((LinearMap.fst ℤ ℤ ℤ).comp e.toLinearMap)
  have h := LinearMap.congr_fun hx (e.symm (1, 0))
  rw [B.apply_eq_cross_of_isotropic_basis hB e h₁ h₂] at h
  simp only [LinearEquiv.apply_symm_apply, mul_zero, mul_one, zero_add,
    LinearMap.comp_apply, LinearMap.fst_apply, LinearEquiv.coe_coe] at h
  exact IsUnit.of_mul_eq_one (e x).2 (by rwa [mul_comm])

/-- Rescale one coordinate by a sign, through an integral involution. -/
@[expose] def hyperbolicCoordinateSign (ε : ℤ) (hε : ε * ε = 1) :
    (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ where
  toFun x := (x.1, ε * x.2)
  invFun x := (x.1, ε * x.2)
  left_inv x := by ext <;> simp [← mul_assoc, hε]
  right_inv x := by ext <;> simp [← mul_assoc, hε]
  map_add' x y := by ext <;> simp [mul_add]
  map_smul' r x := by ext <;> simp [mul_left_comm]

/-- Two isotropic vectors forming an integral basis identify a perfect symmetric
pairing with the actual hyperbolic plane, including the possible sign correction. -/
theorem nonempty_hyperbolic_isometry_of_isotropic_basis
    (B : LinearMap.BilinForm ℤ V) (hB : B.IsSymm) [B.IsPerfPair]
    (e : V ≃ₗ[ℤ] ℤ × ℤ)
    (h₁ : B (e.symm (1, 0)) (e.symm (1, 0)) = 0)
    (h₂ : B (e.symm (0, 1)) (e.symm (0, 1)) = 0) :
    Nonempty (B.IsometryEquiv Smoothability.EvenCore.hyperbolicPlane) := by
  let ε := B (e.symm (1, 0)) (e.symm (0, 1))
  have hε : ε * ε = 1 := by
    rcases Int.isUnit_iff.mp (B.isUnit_cross_of_isotropic_basis hB e h₁ h₂) with h | h
    · simp [ε, h]
    · simp [ε, h]
  refine ⟨{ toLinearEquiv := e.trans (hyperbolicCoordinateSign ε hε)
            map_app' := ?_ }⟩
  intro x y
  rw [B.apply_eq_cross_of_isotropic_basis hB e h₁ h₂]
  rw [Smoothability.EvenCore.hyperbolicPlane_apply]
  change (e x).1 * (ε * (e y).2) + (ε * (e x).2) * (e y).1 =
    ((e x).1 * (e y).2 + (e x).2 * (e y).1) * ε
  ring

end LinearMap.BilinForm
