/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import IndexTheory.Donaldson.IntegralForm
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.Pi

/-! # Perfect integral pairings on a rank-one free module -/

public section

open IndexTheory.Donaldson

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℤ V]

/-- A rank-one integral bilinear form is determined by its value on a generator. -/
theorem apply_eq_mul_of_equiv_int (B : LinearMap.BilinForm ℤ V) (e : V ≃ₗ[ℤ] ℤ)
    (x y : V) : B x y = e x * e y * B (e.symm 1) (e.symm 1) := by
  have hx : x = e x • e.symm 1 := e.injective (by simp)
  have hy : y = e y • e.symm 1 := e.injective (by simp)
  calc
    B x y = B (e x • e.symm 1) (e y • e.symm 1) := congrArg₂ (fun a b => B a b) hx hy
    _ = _ := by simp only [map_zsmul, smul_apply, zsmul_eq_mul, Int.cast_id]; ring

/-- A perfect integral pairing on a rank-one free module has unit coefficient. -/
theorem isUnit_generator_self_of_equiv_int (B : LinearMap.BilinForm ℤ V)
    [B.IsPerfPair] (e : V ≃ₗ[ℤ] ℤ) : IsUnit (B (e.symm 1) (e.symm 1)) := by
  obtain ⟨x, hx⟩ := (LinearMap.IsPerfPair.bijective_left B).surjective e.toLinearMap
  have h := LinearMap.congr_fun hx (e.symm 1)
  rw [B.apply_eq_mul_of_equiv_int e, e.apply_symm_apply, mul_one] at h
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h
  exact IsUnit.of_mul_eq_one (e x) (by rwa [mul_comm])

/-- A perfect rank-one integral form is signed standard, on its actual integral carrier. -/
theorem isSignedStandard_of_equiv_int (B : LinearMap.BilinForm ℤ V)
    [B.IsPerfPair] (e : V ≃ₗ[ℤ] ℤ) : IsSignedStandard B := by
  let E := e.trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm
  have hE (x : V) (i : Fin 1) : E x i = e x := rfl
  have hf (x y : V) : standardForm 1 (E x) (E y) = e x * e y := by
    simp only [standardForm_apply, Fin.sum_univ_one, hE]
  rcases Int.isUnit_iff.mp (B.isUnit_generator_self_of_equiv_int e) with h | h
  · refine Or.inl ⟨1, E, ?_⟩
    intro x y
    rw [B.apply_eq_mul_of_equiv_int e, h, mul_one, hf]
  · refine Or.inr ⟨1, E, ?_⟩
    intro x y
    rw [LinearMap.neg_apply, LinearMap.neg_apply, B.apply_eq_mul_of_equiv_int e, h, hf]
    ring

end LinearMap.BilinForm
