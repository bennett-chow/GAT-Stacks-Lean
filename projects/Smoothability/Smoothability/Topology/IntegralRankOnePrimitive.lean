/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Algebra.Group.Int.Units

/-! # Detecting an integral generator by a functional with value one -/

public section

namespace Smoothability

/-- In an infinite cyclic module, an element on which an integral functional is one
is a generator. The functional, rather than a rational normalization, detects primitivity. -/
theorem span_singleton_eq_top_of_integer_equiv
    {M : Type*} [AddCommGroup M] [hM : Module ℤ M] (e : M ≃ₗ[ℤ] ℤ)
    (f : M →ₗ[ℤ] ℤ) (a : M) (ha : f a = 1) : Submodule.span ℤ {a} = ⊤ := by
  cases (AddCommGroup.uniqueIntModule (M := M)).uniq hM
  have hx : e a • e.symm 1 = a := e.injective (by
    rw [map_zsmul, e.apply_symm_apply]
    exact mul_one _)
  have hn : e a * f (e.symm 1) = 1 := by
    calc
      _ = f (e a • e.symm 1) := (map_zsmul f _ _).symm
      _ = 1 := by rw [hx, ha]
  apply (Submodule.span_singleton_eq_top_iff ℤ a).mpr
  intro b
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hn with h | h
  · refine ⟨e b, e.injective ?_⟩
    calc
      _ = e b • e a := e.map_smul' _ _
      _ = e b := by rw [h]; exact mul_one _
  · refine ⟨-e b, e.injective ?_⟩
    calc
      _ = -e b • e a := e.map_smul' _ _
      _ = e b := by rw [h]; change -e b * -1 = e b; simp

/-- The same detecting functional is an isomorphism, normalized by the specified generator. -/
theorem linearMap_bijective_of_integer_equiv
    {M : Type*} [AddCommGroup M] [hM : Module ℤ M] (e : M ≃ₗ[ℤ] ℤ)
    (f : M →ₗ[ℤ] ℤ) (a : M) (ha : f a = 1) : Function.Bijective f := by
  cases (AddCommGroup.uniqueIntModule (M := M)).uniq hM
  have hs := (Submodule.span_singleton_eq_top_iff ℤ a).mp
    (span_singleton_eq_top_of_integer_equiv e f a ha)
  constructor
  · intro x y hxy
    obtain ⟨m, rfl⟩ := hs x
    obtain ⟨n, rfl⟩ := hs y
    have hxy' : f (m • a) = f (n • a) := by
      simpa only [int_smul_eq_zsmul] using hxy
    have hmn : m = n := by
      simpa only [map_zsmul, ha, smul_eq_mul, mul_one] using hxy'
    rw [hmn]
  · intro n
    refine ⟨n • a, ?_⟩
    rw [map_zsmul, ha]
    exact mul_one _

end Smoothability
