/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.ParityLinkedAction
import RicciFlow.LinearAlgebra.Quaternion.TwoSidedStabilizers

/-! # The full kernel of the actual parity-linked action -/

namespace IndexTheory.SphericalCotangentDefect

open QuaternionGroup.ParityLink
open scoped Quaternion

variable (m n : ℕ) [NeZero m] [NeZero n]

private theorem parity_left_diagonal :
    (cyclicRep (4 * m) (Multiplicative.ofAdd (2 * m : ZMod (4 * m))) : ℍ) = -1 := by
  have h := ZMod.toCircle_divisor_natCast (show 2 ∣ 4 * m by omega) 1
  simp only [show 4 * m / 2 = 2 * m by omega, Nat.mul_one,
    Nat.cast_mul, Nat.cast_ofNat] at h
  change Quaternion.ofComplex (ZMod.toCircle (2 * m : ZMod (4 * m)) : ℂ) = -1
  rw [h, ZMod.toCircle_half 1]
  change Quaternion.ofComplex (-1) = -1
  rw [map_neg, map_one]

/-- The actual raw kernel is diagonal for every positive pair, independently of freeness. -/
theorem parityLinkedRawAction_kernel :
    (parityLinkedRawAction m n).ker = centralKernel m n := by
  apply le_antisymm _ (centralKernel_le_parityLinkedRawAction_ker m n)
  intro g hg
  let u := cyclicRep (4 * m) g.val.1
  let v := binaryDihedralRep n g.val.2
  have ha : quaternionTwoSidedAction (u, v) = 1 := hg
  obtain ⟨he, hsign⟩ := (quaternionTwoSidedAction_eq_one_iff u v).mp ha
  rcases hsign with hp | hp
  · left
    apply Subtype.ext
    apply Prod.ext
    · apply cyclicRep_injective (4 * m)
      apply Subtype.ext
      simpa using hp
    · apply binaryDihedralRep_injective n
      apply Subtype.ext
      change (v : ℍ) = (binaryDihedralRep n 1 : ℍ)
      simpa only [map_one, OneMemClass.coe_one] using
        (congrArg (fun a : unitary ℍ => (a : ℍ)) he).symm.trans hp
  · right
    apply Subtype.ext
    apply Prod.ext
    · apply cyclicRep_injective (4 * m)
      apply Subtype.ext
      exact hp.trans (parity_left_diagonal m).symm
    · apply binaryDihedralRep_injective n
      apply Subtype.ext
      exact ((congrArg (fun a : unitary ℍ => (a : ℍ)) he).symm.trans hp).trans
        (binaryDihedralRep_half n).symm

/-- The actual effective quotient is faithful even at nonfree parameters. -/
theorem parityLinkedAction_injective : Function.Injective (parityLinkedAction m n) := by
  apply (QuotientGroup.injective_lift_iff _ _ _).mpr
  exact (parityLinkedRawAction_kernel m n).symm

/-- The image consists of exactly `4mn` distinct actual matrices. -/
theorem card_range_parityLinkedRawAction :
    Nat.card (parityLinkedRawAction m n).range = 4 * m * n := by
  have hr : (parityLinkedRawAction m n).range = (parityLinkedAction m n).range := by
    ext A
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨QuotientGroup.mk g, rfl⟩
    · rintro ⟨g, rfl⟩
      induction g using QuotientGroup.induction_on with
      | H g => exact ⟨g, rfl⟩
  rw [hr]
  change Nat.card (Set.range (parityLinkedAction m n)) = 4 * m * n
  rw [Nat.card_range_of_injective (parityLinkedAction_injective m n)]
  exact effective_card m n

end IndexTheory.SphericalCotangentDefect
