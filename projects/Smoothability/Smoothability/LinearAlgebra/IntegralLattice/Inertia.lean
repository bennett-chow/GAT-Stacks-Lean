/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum
public import Mathlib.Data.Int.ModEq

/-! # Rank and signed-signature arithmetic for actual integral lattices -/

public section

namespace TauCeti.IntegralLattice

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- The integer signature, with the convention positive index minus negative index. -/
@[expose]
noncomputable def signatureNumber (L : IntegralLattice V) : ℤ :=
  (L.sigPos : ℤ) - L.sigNeg

/-- Nondegeneracy makes the null index vanish, including in rank zero. -/
@[simp]
theorem sigNull_eq_zero_of_nondegenerate (L : IntegralLattice V) [L.IsNondegenerate] :
    L.sigNull = 0 := by
  by_contra h
  have hdeg := L.isDegenerate_iff_sigNull_pos.mpr (Nat.pos_of_ne_zero h)
  exact L.isDegenerate_iff_not_nondegenerate.mp hdeg L.form_nondegenerate

/-- The positive and negative indices exhaust integral rank for a nondegenerate lattice. -/
theorem finrank_eq_sigPos_add_sigNeg (L : IntegralLattice V) [L.IsNondegenerate] :
    Module.finrank ℤ L = L.sigPos + L.sigNeg := by
  simpa only [L.finrank_carrier, L.sigNull_eq_zero_of_nondegenerate, add_zero]
    using L.signature_sum_eq_finrank.symm

/-- Indefiniteness is equivalent to positivity of both non-null inertia indices. -/
theorem isIndefinite_iff_sigPos_pos_and_sigNeg_pos (L : IntegralLattice V) :
    L.IsIndefinite ↔ 0 < L.sigPos ∧ 0 < L.sigNeg := by
  rw [isIndefinite_iff_not_semidef, isPosSemidef_iff_sigNeg_eq_zero,
    isNegSemidef_iff_sigPos_eq_zero]
  omega

/-- Integral rank and integer signature have the same parity. -/
theorem finrank_modEq_signatureNumber (L : IntegralLattice V) [L.IsNondegenerate] :
    (Module.finrank ℤ L : ℤ) ≡ L.signatureNumber [ZMOD 2] := by
  have h := L.finrank_eq_sigPos_add_sigNeg
  change (Module.finrank ℤ L : ℤ) % 2 = L.signatureNumber % 2
  unfold signatureNumber
  omega

/-- The integer signature is additive under actual orthogonal sum. -/
@[simp]
theorem signatureNumber_orthogonalSum (L : IntegralLattice V) (M : IntegralLattice W) :
    (L.orthogonalSum M).signatureNumber = L.signatureNumber + M.signatureNumber := by
  simp only [signatureNumber, sigPos_orthogonalSum, sigNeg_orthogonalSum, Nat.cast_add]
  ring

/-- Integral lattice isometries preserve the integer signature. -/
theorem Isometry.signatureNumber_eq {L : IntegralLattice V} {M : IntegralLattice W}
    (e : Isometry L M) : L.signatureNumber = M.signatureNumber := by
  simp only [signatureNumber, e.sigPos_eq, e.sigNeg_eq]

/-- Equal rank and signed signature determine both inertia indices of nondegenerate lattices. -/
theorem inertia_eq_of_rank_signatureNumber_eq (L : IntegralLattice V) (M : IntegralLattice W)
    [L.IsNondegenerate] [M.IsNondegenerate]
    (hr : Module.finrank ℤ L = Module.finrank ℤ M)
    (hs : L.signatureNumber = M.signatureNumber) :
    L.sigPos = M.sigPos ∧ L.sigNeg = M.sigNeg := by
  have hL := L.finrank_eq_sigPos_add_sigNeg
  have hM := M.finrank_eq_sigPos_add_sigNeg
  unfold signatureNumber at hs
  omega

/-- Equality of the full inertia triple is equivalent to equal integral rank and
integer signature for nondegenerate lattices. -/
theorem signature_eq_iff_rank_signatureNumber_eq (L : IntegralLattice V)
    (M : IntegralLattice W) [L.IsNondegenerate] [M.IsNondegenerate] :
    L.signature = M.signature ↔ Module.finrank ℤ L = Module.finrank ℤ M ∧
      L.signatureNumber = M.signatureNumber := by
  constructor
  · intro h
    refine ⟨L.finrank_eq_of_signature_eq h, ?_⟩
    exact congrArg (fun s : ℕ × ℕ × ℕ => (s.1 : ℤ) - s.2.2) h
  · rintro ⟨hr, hs⟩
    obtain ⟨hp, hn⟩ := L.inertia_eq_of_rank_signatureNumber_eq M hr hs
    simp only [signature, hp, hn, sigNull_eq_zero_of_nondegenerate]

end TauCeti.IntegralLattice
