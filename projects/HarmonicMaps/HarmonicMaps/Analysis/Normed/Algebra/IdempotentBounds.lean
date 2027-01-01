/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Algebra.Ring.Idempotent
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.GCongr

/-!
# Quadratic compression error for nearby idempotents

Compressing an idempotent `q` to the range of a contractive idempotent `p`
changes the identity there by at most `‖p - q‖²`. No commutation is assumed.
Orthogonal projections supply the intended geometric application.
-/
namespace IsIdempotentElem
variable {A : Type*} [NormedRing A] {p q : A}

/-- The compression error has an exact quadratic factorization. -/
theorem mul_mul_sub_eq_neg_mul_sub_mul_sub (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) : p * q * p - p = -(p * (p - q) * (p - q) * p) := by
  have h : p * (p - q) * (p - q) * p =
      p * (p * p) * p - (p * p) * q * p - p * q * (p * p) + p * (q * q) * p := by
    noncomm_ring
  simp only [hp.eq, hq.eq] at h
  rw [h]
  abel

/-- A contractive idempotent has a quadratic compression error relative to any
other idempotent. -/
theorem norm_mul_mul_sub_le_sq (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpn : ‖p‖ ≤ 1) : ‖p * q * p - p‖ ≤ ‖p - q‖ ^ 2 := by
  rw [hp.mul_mul_sub_eq_neg_mul_sub_mul_sub hq, norm_neg]
  calc
    ‖p * (p - q) * (p - q) * p‖ ≤
        ‖p‖ * ‖p - q‖ * ‖p - q‖ * ‖p‖ := by
      apply (norm_mul_le _ _).trans
      gcongr
      apply (norm_mul_le _ _).trans
      gcongr
      exact norm_mul_le _ _
    _ ≤ 1 * ‖p - q‖ * ‖p - q‖ * 1 := by gcongr
    _ = _ := by ring

end IsIdempotentElem
