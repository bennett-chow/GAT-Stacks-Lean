/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Quaternion
import Mathlib.Algebra.Star.Unitary
import Mathlib.Tactic.NormNum

/-! # Faithful realization of rational unit quaternions over the reals -/

open scoped Quaternion

namespace Quaternion

/-- Coordinatewise rational scalar extension, preserving multiplication and conjugation. -/
noncomputable def rationalRealization : ℍ[ℚ] →⋆* ℍ where
  toFun q := ⟨q.re, q.imI, q.imJ, q.imK⟩
  map_one' := by ext <;> norm_num
  map_mul' a b := by ext <;> simp [sub_eq_add_neg]
  map_star' a := by ext <;> simp

/-- Rational scalar extension is faithful. -/
theorem rationalRealization_injective : Function.Injective rationalRealization := by
  intro a b h
  have h0 := congrArg (fun q : ℍ => q.re) h
  have h1 := congrArg (fun q : ℍ => q.imI) h
  have h2 := congrArg (fun q : ℍ => q.imJ) h
  have h3 := congrArg (fun q : ℍ => q.imK) h
  exact QuaternionAlgebra.ext (Rat.cast_injective h0) (Rat.cast_injective h1)
    (Rat.cast_injective h2) (Rat.cast_injective h3)

/-- The faithful scalar extension on unit quaternions. -/
noncomputable def unitaryRationalRealization : unitary ℍ[ℚ] →* unitary ℍ :=
  (Unitary.map rationalRealization).toMonoidHom

/-- The realization of rational unit quaternions is injective. -/
theorem unitaryRationalRealization_injective :
    Function.Injective unitaryRationalRealization :=
  Unitary.map_injective rationalRealization_injective

end Quaternion
