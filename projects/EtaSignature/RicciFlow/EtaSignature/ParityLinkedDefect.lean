/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.ParityLinkedEta
import RicciFlow.EtaSignature.UniformTorusDefect
import RicciFlow.GroupTheory.Quaternion.ParityLinkCover
import RicciFlow.GroupTheory.Subgroup.FiniteCover
import Mathlib.Data.Fintype.BigOperators

/-! # The actual cyclic-cover calculation for parity-linked binary-dihedral actions -/

namespace RicciFlow.EtaSignature

open QuaternionGroup.ParityLink IndexTheory.SphericalCotangentDefect

private theorem subgroupDefectSum_eq_erase
    {G : Type*} [Group G]
    (ρ : G →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)))
    (H : Subgroup G) [Fintype H] [DecidableEq H] :
    subgroupDefectSum ρ H = ∑ h ∈ Finset.univ.erase (1 : H),
      rotationCotProduct (standardMatrix (ρ h).toLinearEquiv.toLinearMap) := by
  unfold subgroupDefectSum
  apply Finset.sum_congr
  · ext x
    simp only [Finset.mem_erase]
  · intro h _
    rfl

variable (m n : ℕ) [NeZero m] [NeZero n] (hm : Even m) (hcop : (4 * m).Coprime n)

include hm

/-- The intrinsic matrix defect is computed from actual descended cyclic subgroups.
The cover argument includes the degenerate rotation/common intersection at `n = 1`. -/
theorem cotangentDefect_parityLinked_eq_dedekind :
    cotangentDefect (parityLinkedAction m n) =
      2 * (DedekindSum.dedekindSumRat (ZMod.linkedCrtExponent hcop) (2 * m) : ℝ) -
      2 * (DedekindSum.dedekindSumRat (ZMod.linkedCrtExponent hcop) (2 * m * n) : ℝ) -
      4 * (DedekindSum.dedekindSumRat (ZMod.linkedCrtExponent hcop) (4 * m) : ℝ) := by
  classical
  let ρ := parityLinkedAction m n
  let f : Effective m n → ℝ := fun g =>
    rotationCotProduct (standardMatrix (ρ g).toLinearEquiv.toLinearMap)
  let sumH : Subgroup (Effective m n) → ℝ := fun H => subgroupDefectSum ρ H
  have hcyclic (H : Subgroup (Effective m n)) [IsCyclic H] :
      sumH H = 4 * Nat.card H *
        (DedekindSum.dedekindSumRat (ZMod.linkedCrtExponent hcop) (Nat.card H) : ℝ) := by
    have hN : Fintype.card (Effective m n) ∣ 4 * m * n := dvd_of_eq (by
      simpa only [Nat.card_eq_fintype_card] using effective_card m n)
    exact subgroupDefectSum_eq_uniform_dedekind ρ (parityLinkedAction_free m n hm hcop)
      hN (ZMod.linkedCrtUnit hcop) rfl (exists_parityLinked_torusPower m n hm hcop) H
  have hK : sumH (centralCyclicSubgroup m n) = 4 * (2 * (m : ℝ)) *
      (DedekindSum.dedekindSumRat (ZMod.linkedCrtExponent hcop) (2 * m) : ℝ) := by
    rw [hcyclic, centralCyclicSubgroup_card]
    push_cast
    rfl
  have hA : sumH (rotationCyclicSubgroup m n) = 4 * (2 * (m : ℝ) * n) *
      (DedekindSum.dedekindSumRat (ZMod.linkedCrtExponent hcop) (2 * m * n) : ℝ) := by
    have := rotationCyclicSubgroup_isCyclic m n hm (hcop.of_dvd_left (dvd_mul_left m 4))
    rw [hcyclic, rotationCyclicSubgroup_card]
    push_cast
    rfl
  have hB (i : Fin n) : sumH (offCyclicSubgroup m n i) = 4 * (4 * (m : ℝ)) *
      (DedekindSum.dedekindSumRat (ZMod.linkedCrtExponent hcop) (4 * m) : ℝ) := by
    have := offCyclicSubgroup_isCyclic m n hm i
    rw [hcyclic, offCyclicSubgroup_card]
    push_cast
    rfl
  have hsum := Subgroup.sum_erase_one_eq_sum_cover_sub (cyclicCoverSubgroup m n)
    (centralCyclicSubgroup m n) (centralCyclicSubgroup_le_cover m n)
    (cyclicCoverSubgroup_inf m n) (mem_cyclicCoverSubgroup m n) f
  have heq : (fun a b : Effective m n => Classical.propDecidable (a = b)) =
      decidableEqEffective m n := Subsingleton.elim _ _
  rw [heq] at hsum
  have hsub (H : Subgroup (Effective m n)) :
      (∑ h ∈ (Finset.univ.erase 1 : Finset H), f h) = sumH H := by
    exact (subgroupDefectSum_eq_erase ρ H).symm
  simp_rw [hsub] at hsum
  rw [Fintype.sum_option] at hsum
  simp only [cyclicCoverSubgroup_none, cyclicCoverSubgroup_some, hA, hB, hK,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_option,
    Nat.add_sub_cancel, nsmul_eq_mul] at hsum
  unfold cotangentDefect
  change -((Fintype.card (Effective m n) : ℝ)⁻¹ * ∑ g ∈ Finset.univ.erase 1, f g) = _
  rw [hsum, ← Nat.card_eq_fintype_card, effective_card]
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  push_cast
  field_simp
  ring

/-- The existing canonical executable evaluator equals the cover's three full sums. -/
theorem parityLinkedEta_eq_dedekind :
    parityLinkedEta m n hcop =
      2 * DedekindSum.dedekindSumRat (ZMod.linkedCrtExponent hcop) (2 * m) -
      2 * DedekindSum.dedekindSumRat (ZMod.linkedCrtExponent hcop) (2 * m * n) -
      4 * DedekindSum.dedekindSumRat (ZMod.linkedCrtExponent hcop) (4 * m) := by
  have h := (parityLinkedEta_eq_cotangentDefect m n hm hcop).trans
    (cotangentDefect_parityLinked_eq_dedekind m n hm hcop)
  exact_mod_cast h

end RicciFlow.EtaSignature
