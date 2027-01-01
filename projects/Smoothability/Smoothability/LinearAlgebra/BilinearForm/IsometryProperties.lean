/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! # Symmetry and nondegeneracy transported by actual bilinear isometries -/

public section

namespace LinearMap.BilinForm.IsometryEquiv

variable {R V W : Type*} [CommSemiring R] [AddCommMonoid V] [AddCommMonoid W]
  [Module R V] [Module R W] {B : LinearMap.BilinForm R V} {C : LinearMap.BilinForm R W}

/-- The target of an isometry is exactly the transported source form. -/
theorem eq_congr (e : B.IsometryEquiv C) : C = LinearMap.BilinForm.congr e.toLinearEquiv B := by
  ext x y
  obtain ⟨a, rfl⟩ := e.toLinearEquiv.surjective x
  obtain ⟨b, rfl⟩ := e.toLinearEquiv.surjective y
  rw [LinearMap.BilinForm.congr_apply,
    e.toLinearEquiv.symm_apply_apply, e.toLinearEquiv.symm_apply_apply]
  exact e.map_app' a b

/-- Nondegeneracy is invariant under a bilinear isometry. -/
theorem nondegenerate_iff (e : B.IsometryEquiv C) : B.Nondegenerate ↔ C.Nondegenerate := by
  rw [e.eq_congr, LinearMap.BilinForm.nondegenerate_congr_iff]

/-- Symmetry is invariant under a bilinear isometry. -/
theorem isSymm_iff (e : B.IsometryEquiv C) : B.IsSymm ↔ C.IsSymm := by
  constructor
  · intro h
    constructor
    intro x y
    obtain ⟨a, rfl⟩ := e.toLinearEquiv.surjective x
    obtain ⟨b, rfl⟩ := e.toLinearEquiv.surjective y
    exact (e.map_app' a b).trans ((h.eq a b).trans (e.map_app' b a).symm)
  · intro h
    constructor
    intro x y
    exact (e.map_app' x y).symm.trans ((h.eq (e x) (e y)).trans (e.map_app' y x))

end LinearMap.BilinForm.IsometryEquiv
