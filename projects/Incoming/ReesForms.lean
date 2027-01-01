/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu connected-fiber argument.
-/
import Mathlib.RingTheory.ReesAlgebra

/-! # Two indices on a Rees ring

The degree-n forms on the birational model are A^n. Filter them by
powers of I. In the second Rees ring a (k,n)-coefficient lies in I^k A^n.
Conversely every such coefficient can be put on its own monomial.
-/

noncomputable section
namespace MMPCheck
open Polynomial

variable {R : Type*} [CommRing R]

/-- Extension of the base ideal to a Rees ring. -/
abbrev onCone (I A : Ideal R) : Ideal (reesAlgebra A) :=
  I.map (algebraMap R (reesAlgebra A))

/-- The coefficient restriction applies also to inhomogeneous polynomials. -/
theorem cone_coefficient {I A : Ideal R} {p : reesAlgebra A}
    (hp : p ∈ onCone I A) (n : ℕ) : p.val.coeff n ∈ I * A ^ n := by
  have h := Submodule.restrictScalars_map_smul_eq I (⊤ : Ideal (reesAlgebra A))
  rw [Ideal.smul_eq_mul, Ideal.mul_top] at h
  have hp' : p ∈ I • (⊤ : Ideal (reesAlgebra A)).restrictScalars R := h ▸ hp
  refine Submodule.smul_induction_on hp' ?_ ?_
  · intro r hr f _
    change (r • f.val).coeff n ∈ _
    rw [coeff_smul, smul_eq_mul]
    exact Ideal.mul_mem_mul hr ((mem_reesAlgebra_iff A _).mp f.property n)
  · intro f g hf hg
    change (f.val + g.val).coeff n ∈ _
    rw [coeff_add]
    exact (I * A ^ n).add_mem hf hg

/-- A single form times an element of the base ideal is in its extension. -/
theorem cone_monomial {I A : Ideal R} {n : ℕ} {x : R} (hx : x ∈ I * A ^ n) :
    ∃ p ∈ onCone I A, p.val = monomial n x := by
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro r hr a ha
    let u : reesAlgebra A := ⟨monomial n a, reesAlgebra.monomial_mem.mpr ha⟩
    refine ⟨_, (onCone I A).mul_mem_right u (Ideal.mem_map_of_mem _ hr), ?_⟩
    change C r * monomial n a = monomial n (r * a)
    rw [C_mul_monomial]
  · intro x y hx hy
    obtain ⟨p, hp, ep⟩ := hx
    obtain ⟨q, hq, eq⟩ := hy
    refine ⟨_, (onCone I A).add_mem hp hq, ?_⟩
    change p.val + q.val = _
    rw [ep, eq, map_add]

/-- The second Rees ring, with outer index the power of the base ideal. -/
abbrev Forms (I A : Ideal R) := reesAlgebra (onCone I A)

def formCoeff {I A : Ideal R} (p : Forms I A) (k n : ℕ) : R :=
  (p.val.coeff k).val.coeff n

theorem form_coeff_mem {I A : Ideal R} (p : Forms I A) (k n : ℕ) :
    formCoeff p k n ∈ I ^ k * A ^ n := by
  have h := (mem_reesAlgebra_iff _ _).mp p.property k
  rw [onCone, ← Ideal.map_pow] at h
  exact cone_coefficient h n

/-- The ideal defining the associated graded ring. -/
abbrev layerIdeal (I A : Ideal R) : Ideal (Forms I A) :=
  onCone (onCone I A) (onCone I A)

theorem layer_coeff {I A : Ideal R} {p : Forms I A} (hp : p ∈ layerIdeal I A)
    (k n : ℕ) : formCoeff p k n ∈ I ^ (k + 1) * A ^ n := by
  have h := cone_coefficient hp k
  change p.val.coeff k ∈ onCone I A * onCone I A ^ k at h
  rw [← pow_succ', onCone, ← Ideal.map_pow] at h
  exact cone_coefficient h n

def oneForm {I A : Ideal R} {k n : ℕ} {x : R} (hx : x ∈ I ^ k * A ^ n) : Forms I A :=
  let u : reesAlgebra A := ⟨monomial n x, reesAlgebra.monomial_mem.mpr (Ideal.mul_le_right hx)⟩
  ⟨monomial k u, reesAlgebra.monomial_mem.mpr (by
    rw [onCone, ← Ideal.map_pow]
    obtain ⟨p, hp, ep⟩ := cone_monomial hx
    exact (show p = u from Subtype.ext ep) ▸ hp)⟩

theorem form_coeff_self {I A : Ideal R} {k n : ℕ} {x : R} (hx : x ∈ I ^ k * A ^ n) :
    formCoeff (oneForm hx) k n = x := by
  simp [formCoeff, oneForm]

/-- Membership in the layer ideal is exact on monomials. -/
theorem form_in_layer {I A : Ideal R} {k n : ℕ} {x : R} (hx : x ∈ I ^ k * A ^ n) :
    oneForm hx ∈ layerIdeal I A ↔ x ∈ I ^ (k + 1) * A ^ n := by
  constructor
  · intro he
    simpa only [form_coeff_self] using layer_coeff he k n
  intro he
  let u : reesAlgebra A := ⟨monomial n x, reesAlgebra.monomial_mem.mpr (Ideal.mul_le_right hx)⟩
  have hu : u ∈ onCone I A * onCone I A ^ k := by
    rw [← pow_succ', onCone, ← Ideal.map_pow]
    obtain ⟨p, hp, ep⟩ := cone_monomial he
    exact (show p = u from Subtype.ext ep) ▸ hp
  obtain ⟨p, hp, ep⟩ := cone_monomial hu
  exact (show p = oneForm hx from Subtype.ext ep) ▸ hp

theorem form_sub {I A : Ideal R} {k n : ℕ} {x y : R} (hx : x ∈ I ^ k * A ^ n)
    (hy : y ∈ I ^ k * A ^ n) :
    oneForm hx - oneForm hy = oneForm ((I ^ k * A ^ n).sub_mem hx hy) := by
  apply Subtype.ext
  simp only [oneForm, Subalgebra.coe_sub]
  rw [← map_sub]
  apply congrArg (monomial k)
  apply Subtype.ext
  simp only [Subalgebra.coe_sub, map_sub]

theorem form_add {I A : Ideal R} {k n : ℕ} {x y : R} (hx : x ∈ I ^ k * A ^ n)
    (hy : y ∈ I ^ k * A ^ n) :
    oneForm hx + oneForm hy = oneForm ((I ^ k * A ^ n).add_mem hx hy) := by
  apply Subtype.ext
  simp only [oneForm, Subalgebra.coe_add]
  rw [← map_add]
  apply congrArg (monomial k)
  apply Subtype.ext
  simp only [Subalgebra.coe_add, map_add]

end MMPCheck
end
