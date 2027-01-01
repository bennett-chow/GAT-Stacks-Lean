/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.ParityLinkCard
import RicciFlow.LinearAlgebra.Quaternion.CircleProductAction
import RicciFlow.LinearAlgebra.Quaternion.CyclicRepPowers
import RicciFlow.LinearAlgebra.Quaternion.TwoSidedFixedPoints
import RicciFlow.LinearAlgebra.Orthogonal.QuotientAction

/-! # Actual parity-linked actions and their free effective quotients -/

namespace IndexTheory.SphericalCotangentDefect

open QuaternionGroup.ParityLink
open scoped Quaternion

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : E4) 1

/-- The actual restriction of the pinned left cyclic and right binary-dihedral action. -/
noncomputable def parityLinkedRawAction (m n : ℕ) [NeZero m] [NeZero n] :
    subgroup m n →* (E4 ≃ₗᵢ[ℝ] E4) :=
  (circleProductAction (4 * m) (binaryDihedralRep n)).comp (subgroup m n).subtype

/-- The parity link determines the exact central sign of the left half-period. -/
theorem parityLinked_left_half (m n : ℕ) [NeZero m] (g : subgroup m n) :
    (cyclicRep (4 * m) g.val.1 : ℍ) ^ (2 * m) =
      match g.val.2 with
      | .a _ => 1
      | .xa _ => -1 := by
  have ht := cyclicRep_pow_divisor (show 2 ∣ 4 * m by omega) g.val.1
  rw [show 4 * m / 2 = 2 * m by omega] at ht
  have hp := congrArg Multiplicative.toAdd g.property
  change (ZMod.castHom (by omega : 2 ∣ 4 * m) (ZMod 2)) g.val.1.toAdd =
    (QuaternionGroup.parity n g.val.2).toAdd at hp
  cases hb : g.val.2 with
  | a k =>
    rw [hb] at hp
    change _ = 0 at hp
    rw [hp] at ht
    simpa using ht
  | xa k =>
    rw [hb] at hp
    change _ = 1 at hp
    rw [hp] at ht
    have hz : ZMod.toCircle (1 : ZMod 2) = -1 := ZMod.toCircle_half 1
    rw [hz] at ht
    change _ = Quaternion.ofComplex (-1) at ht
    simpa only [map_neg, map_one] using ht

private theorem linked_left_diagonal (m : ℕ) [NeZero m] :
    (cyclicRep (4 * m) (Multiplicative.ofAdd (2 * m : ZMod (4 * m))) : ℍ) = -1 := by
  have h := ZMod.toCircle_divisor_natCast (show 2 ∣ 4 * m by omega) 1
  simp only [show 4 * m / 2 = 2 * m by omega, Nat.mul_one,
    Nat.cast_mul, Nat.cast_ofNat] at h
  change Quaternion.ofComplex (ZMod.toCircle (2 * m : ZMod (4 * m)) : ℂ) = -1
  rw [h, ZMod.toCircle_half 1]
  change Quaternion.ofComplex (-1) = -1
  rw [map_neg, map_one]

/-- The shared diagonal sign acts as the identity on the actual quaternion vector space. -/
theorem parityLinkedRawAction_diagonal (m n : ℕ) [NeZero m] [NeZero n] :
    parityLinkedRawAction m n (diagonal m n) = 1 := by
  ext x : 1
  change circleProductAction (4 * m) (binaryDihedralRep n) (diagonal m n).val x = x
  rw [circleProductAction_apply]
  change Quaternion.linearIsometryEquivTuple
    ((cyclicRep (4 * m) (Multiplicative.ofAdd (2 * m : ZMod (4 * m))) : ℍ) *
      Quaternion.linearIsometryEquivTuple.symm x * star (binaryDihedralRep n (.a n) : ℍ)) = x
  rw [linked_left_diagonal, binaryDihedralRep_half]
  simp only [star_neg, star_one, neg_one_mul, mul_neg_one, neg_neg,
    LinearIsometryEquiv.apply_symm_apply]

/-- The explicitly enumerated diagonal subgroup lies in the raw representation kernel. -/
theorem centralKernel_le_parityLinkedRawAction_ker (m n : ℕ) [NeZero m] [NeZero n] :
    centralKernel m n ≤ (parityLinkedRawAction m n).ker := by
  rintro g (rfl | rfl)
  · exact map_one _
  · exact parityLinkedRawAction_diagonal m n

/-- Every nonzero stabilizer in the raw link is a diagonal central sign.
Evenness excludes off-circle fixed points; coprimality handles rotation fibers. -/
theorem parityLinkedRawAction_stabilizer (m n : ℕ) [NeZero m] [NeZero n]
    (hm : Even m) (hcop : (4 * m).Coprime n) (g : subgroup m n)
    {x : E4} (hx : x ≠ 0) (hfix : parityLinkedRawAction m n g x = x) :
    g ∈ centralKernel m n := by
  let u := cyclicRep (4 * m) g.val.1
  let v := binaryDihedralRep n g.val.2
  have hf : quaternionTwoSidedAction (u, v) x = x := hfix
  have hl := parityLinked_left_half m n g
  cases hb : g.val.2 with
  | a k =>
    rw [hb] at hl
    have hu : (u ^ 2) ^ m = 1 := by
      apply Subtype.ext
      change ((u : ℍ) ^ 2) ^ m = 1
      rw [← pow_mul]
      exact hl
    have hv : (v ^ 2) ^ n = 1 := by
      rw [← pow_mul]
      change binaryDihedralRep n g.val.2 ^ (2 * n) = 1
      rw [hb]
      exact binaryDihedralRep_a_period n k
    have hs := eq_one_of_twoSided_fixed_of_coprime (u ^ 2) (v ^ 2)
      (hcop.of_dvd_left (dvd_mul_left m 4)) hu hv hx
      (quaternionTwoSidedAction_pow_fixed u v x hf 2)
    obtain ⟨he, hsign⟩ := eq_of_twoSided_fixed_of_sq_eq_one u v hx hf hs.1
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
        exact hp.trans (linked_left_diagonal m).symm
      · apply binaryDihedralRep_injective n
        apply Subtype.ext
        exact ((congrArg (fun a : unitary ℍ => (a : ℍ)) he).symm.trans hp).trans
          (binaryDihedralRep_half n).symm
  | xa k =>
    rw [hb] at hl
    have hv : (v : ℍ) ^ 2 = -1 := by
      change (binaryDihedralRep n g.val.2 : ℍ) ^ 2 = -1
      rw [hb]
      exact binaryDihedralRep_xa_sq n k
    have hu := sq_eq_neg_one_of_twoSided_fixed u v hx hf hv
    have hp : (u : ℍ) ^ (2 * m) = 1 := by rw [pow_mul, hu, hm.neg_one_pow]
    have hbad := congrArg (fun q : ℍ => q.re) (hl.symm.trans hp)
    norm_num at hbad

/-- The canonical descended action on the actual effective quotient. -/
noncomputable def parityLinkedAction (m n : ℕ) [NeZero m] [NeZero n] :
    Effective m n →* (E4 ≃ₗᵢ[ℝ] E4) :=
  QuotientGroup.lift (centralKernel m n) (parityLinkedRawAction m n)
    (centralKernel_le_parityLinkedRawAction_ker m n)

/-- The quotient action has exactly the original raw matrices on quotient representatives. -/
@[simp] theorem parityLinkedAction_mk (m n : ℕ) [NeZero m] [NeZero n]
    (g : subgroup m n) :
    parityLinkedAction m n (QuotientGroup.mk g) = parityLinkedRawAction m n g := rfl

/-- The effective action preserves the specified positive orientation. -/
theorem det_parityLinkedAction (m n : ℕ) [NeZero m] [NeZero n] (g : Effective m n) :
    LinearMap.det (parityLinkedAction m n g).toLinearEquiv.toLinearMap = 1 :=
  RicciFlow.OrthogonalAction.det_quotient_lift _ _ _
    (fun g => det_circleProductAction (4 * m) (binaryDihedralRep n) g.val) g

/-- The actual effective parity-linked action is free on the unit three-sphere. -/
theorem parityLinkedAction_free (m n : ℕ) [NeZero m] [NeZero n]
    (hm : Even m) (hcop : (4 * m).Coprime n) (g : Effective m n) (x : S3)
    (hfix : parityLinkedAction m n g (x : E4) = x) : g = 1 := by
  apply (RicciFlow.OrthogonalAction.quotient_lift_free_iff _ _ _).mpr _ g x hfix
  intro a y hy
  exact parityLinkedRawAction_stabilizer m n hm hcop a
    (ne_zero_of_mem_unit_sphere y) hy

end IndexTheory.SphericalCotangentDefect
