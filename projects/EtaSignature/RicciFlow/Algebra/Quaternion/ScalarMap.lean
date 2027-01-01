/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Star.Unitary

/-! # Scalar maps on quaternions and unit quaternions -/

open scoped Quaternion

namespace Quaternion

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Coordinatewise scalar change preserves Hamilton multiplication and quaternion conjugation. -/
def scalarMap (f : R →+* S) : ℍ[R] →⋆* ℍ[S] where
  toFun q := ⟨f q.re, f q.imI, f q.imJ, f q.imK⟩
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp [sub_eq_add_neg]
  map_star' a := by ext <;> simp

/-- Scalar change is injective whenever the coefficient homomorphism is injective. -/
theorem scalarMap_injective (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective (scalarMap f) := by
  intro a b h
  exact QuaternionAlgebra.ext (hf (congrArg (fun q : ℍ[S] => q.re) h))
    (hf (congrArg (fun q : ℍ[S] => q.imI) h))
    (hf (congrArg (fun q : ℍ[S] => q.imJ) h))
    (hf (congrArg (fun q : ℍ[S] => q.imK) h))

/-- Scalar change preserves the zero quaternion. -/
theorem scalarMap_zero (f : R →+* S) : scalarMap f 0 = 0 := by ext <;> simp [scalarMap]

/-- Scalar change also preserves addition. -/
theorem scalarMap_add (f : R →+* S) (a b : ℍ[R]) :
    scalarMap f (a + b) = scalarMap f a + scalarMap f b := by ext <;> simp [scalarMap]

/-- Scalar change by the identity fixes every quaternion. -/
theorem scalarMap_id (q : ℍ[R]) : scalarMap (RingHom.id R) q = q := rfl

/-- Successive scalar changes agree with the composite coefficient map. -/
theorem scalarMap_comp (f : R →+* S) (g : S →+* T) (q : ℍ[R]) :
    scalarMap (g.comp f) q = scalarMap g (scalarMap f q) := rfl

/-- Scalar change restricted to unit quaternions. -/
def unitaryScalarMap (f : R →+* S) : unitary ℍ[R] →* unitary ℍ[S] :=
  (Unitary.map (scalarMap f)).toMonoidHom

/-- The induced map on unit quaternions is faithful. -/
theorem unitaryScalarMap_injective (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective (unitaryScalarMap f) :=
  Unitary.map_injective (scalarMap_injective f hf)

/-- Unit quaternion realization commutes with the underlying scalar map. -/
theorem unitaryScalarMap_coe (f : R →+* S) (q : unitary ℍ[R]) :
    (unitaryScalarMap f q : ℍ[S]) = scalarMap f (q : ℍ[R]) := rfl

/-- The identity scalar map fixes unit quaternions. -/
theorem unitaryScalarMap_id (q : unitary ℍ[R]) : unitaryScalarMap (RingHom.id R) q = q := rfl

/-- Scalar change on unit quaternions respects composition. -/
theorem unitaryScalarMap_comp (f : R →+* S) (g : S →+* T) (q : unitary ℍ[R]) :
    unitaryScalarMap (g.comp f) q = unitaryScalarMap g (unitaryScalarMap f q) := rfl

end Quaternion
