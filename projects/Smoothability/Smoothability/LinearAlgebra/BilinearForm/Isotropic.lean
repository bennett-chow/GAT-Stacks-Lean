/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.Algebra.Module.Primitive
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

/-!
# Primitive isotropic vectors and odd partners

In a free integral module a nonzero isotropic vector has a primitive isotropic
factor. A symmetric perfect pairing supplies a unit-pairing partner to a primitive
vector. If the form is odd, that partner can be chosen with odd norm without
extending the primitive vector to a basis.
-/

public section

namespace LinearMap.BilinForm

variable {M : Type*} [AddCommGroup M]

/-- Divide a nonzero isotropic vector by its content, retaining the actual
positive integral factor and the equality to the original vector. -/
theorem exists_primitive_isotropic_factor [Module.Free ℤ M] (B : LinearMap.BilinForm ℤ M)
    {x : M} (hx : x ≠ 0) (hxx : B x x = 0) :
    ∃ (d : ℤ) (e : M), 0 < d ∧ TauCeti.IsPrimitive e ∧ x = d • e ∧ B e e = 0 := by
  obtain ⟨d, e, hd, he, rfl⟩ := TauCeti.exists_eq_zsmul_isPrimitive hx
  refine ⟨d, e, hd, he, rfl, ?_⟩
  have h : d * d * B e e = 0 := by
    simpa only [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, Int.cast_id, mul_assoc] using hxx
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hd.ne' hd.ne')

end LinearMap.BilinForm

namespace LinearMap.BilinForm.IsSymm

variable {M : Type*} [AddCommGroup M]

/-- Perfectness turns a functional witnessing primitivity into a vector pairing
to one with the primitive vector. -/
theorem exists_pairing_eq_one_of_isPrimitive {B : LinearMap.BilinForm ℤ M}
    [B.IsPerfPair] (hB : B.IsSymm) {e : M} (he : TauCeti.IsPrimitive e) :
    ∃ f : M, B e f = 1 := by
  obtain ⟨φ, hφ⟩ := TauCeti.isPrimitive_def.mp he
  refine ⟨B.toPerfPair.symm φ, ?_⟩
  have hsym : B e (B.toPerfPair.symm φ) = B (B.toPerfPair.symm φ) e := hB.eq _ _
  rw [hsym]
  change B.toPerfPair (B.toPerfPair.symm φ) e = 1
  rw [LinearEquiv.apply_symm_apply]
  exact hφ

/-- In an odd symmetric perfect integral form every primitive vector has an
odd-norm partner pairing to one. -/
theorem exists_odd_partner {B : LinearMap.BilinForm ℤ M} [B.IsPerfPair]
    (hB : B.IsSymm) {e : M} (he : TauCeti.IsPrimitive e)
    (hodd : ∃ x : M, Odd (B x x)) : ∃ f : M, B e f = 1 ∧ Odd (B f f) := by
  obtain ⟨f, hef⟩ := hB.exists_pairing_eq_one_of_isPrimitive he
  by_cases hf : Odd (B f f)
  · exact ⟨f, hef, hf⟩
  obtain ⟨x, hx⟩ := hodd
  have hf_even : Even (B f f) := Int.not_odd_iff_even.mp hf
  have hfx : B f x = B x f := hB.eq f x
  let c := 1 - B e x
  refine ⟨x + c • f, ?_, ?_⟩
  · simp [c, hef]
  · have hnorm : B (x + c • f) (x + c • f) =
        B x x + 2 * (c * B x f) + c * c * B f f := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, hfx]
      ring
    rw [hnorm]
    exact (hx.add_even (even_two_mul _)).add_even (hf_even.mul_left _)

/-- A primitive isotropic vector in an odd symmetric perfect integral form is
the difference of orthogonal vectors of norms one and minus one. -/
theorem exists_orthogonal_unit_pair_of_isotropic {B : LinearMap.BilinForm ℤ M}
    [B.IsPerfPair] (hB : B.IsSymm) {e : M} (he : TauCeti.IsPrimitive e)
    (hee : B e e = 0) (hodd : ∃ x : M, Odd (B x x)) :
    ∃ u v : M, B u u = 1 ∧ B v v = -1 ∧ B u v = 0 ∧ e = u - v := by
  obtain ⟨f, hef, hf⟩ := hB.exists_odd_partner he hodd
  obtain ⟨k, hk⟩ := hf.exists_bit1
  have hfe : B f e = 1 := (hB.eq f e).trans hef
  refine ⟨f - k • e, f - (k + 1) • e, ?_, ?_, ?_, ?_⟩
  · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, hee, hef, hfe, hk]
    ring
  · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, hee, hef, hfe, hk]
    ring
  · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, hee, hef, hfe, hk]
    ring
  · simp only [add_smul, one_smul]
    abel

end LinearMap.BilinForm.IsSymm
