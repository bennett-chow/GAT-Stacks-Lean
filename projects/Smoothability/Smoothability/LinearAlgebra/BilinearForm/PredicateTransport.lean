/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.BilinearForm.StandardComparison

/-! # Producer predicates transported by actual integral isometries -/

public section

namespace IndexTheory.Donaldson

variable {V W : Type*} [AddCommGroup V] [Module ℤ V] [AddCommGroup W] [Module ℤ W]
variable {B : LinearMap.BilinForm ℤ V} {C : LinearMap.BilinForm ℤ W}

/-- Positivity is invariant under an integral isometry, for either integer module instance. -/
theorem positiveDefinite_iff_of_isometry (e : B.IsometryEquiv C) :
    PositiveDefinite B ↔ PositiveDefinite C := by
  constructor
  · intro h y hy
    have hx : e.symm y ≠ 0 := by
      intro hx
      apply hy
      apply e.symm.toLinearEquiv.injective
      simpa only [LinearMap.BilinForm.IsometryEquiv.coe_toLinearEquiv, map_zero] using hx
    have hp := h (e.symm y) hx
    simpa only [e.symm.map_app] using hp
  · intro h x hx
    have hy : e x ≠ 0 := by
      intro hy
      apply hx
      apply e.toLinearEquiv.injective
      simpa only [LinearMap.BilinForm.IsometryEquiv.coe_toLinearEquiv, map_zero] using hy
    simpa only [e.map_app] using h (e x) hy

/-- Definite forms have the same predicate after an actual integral isometry. -/
theorem isDefinite_iff_of_isometry (e : B.IsometryEquiv C) : IsDefinite B ↔ IsDefinite C := by
  rw [IsDefinite, IsDefinite, positiveDefinite_iff_of_isometry e,
    positiveDefinite_iff_of_isometry e.neg]

/-- Standardness transports in both directions through the actual integral pairing. -/
theorem isStandard_iff_of_isometry (e : B.IsometryEquiv C) : IsStandard B ↔ IsStandard C := by
  constructor
  · exact standard_of_isometry C B e.symm.toLinearEquiv
      (fun x y => (e.symm.map_app y x).symm)
  · exact standard_of_isometry B C e.toLinearEquiv (fun x y => (e.map_app y x).symm)

/-- Signed standardness transports through actual integral isometry. -/
theorem isSignedStandard_iff_of_isometry (e : B.IsometryEquiv C) :
    IsSignedStandard B ↔ IsSignedStandard C := by
  rw [IsSignedStandard, IsSignedStandard, isStandard_iff_of_isometry e,
    isStandard_iff_of_isometry e.neg]

end IndexTheory.Donaldson
