/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.TetrahedralLinkFamilyEta
import RicciFlow.EtaSignature.UniformTorusDefect
import RicciFlow.GroupTheory.Quaternion.TetrahedralLinkFamilyCover
import RicciFlow.GroupTheory.Subgroup.FiniteCover

/-! # Seven-subgroup calculation of the linked tetrahedral matrix defect -/

namespace RicciFlow.EtaSignature

open BinaryTetrahedral.TetrahedralLinkFamily IndexTheory.SphericalCotangentDefect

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

variable (n : ℕ) [NeZero n] (hn : Odd n)

include hn

/-- The actual effective action's intrinsic defect is a combination of three
full cyclic sums, using its positive uniform exponent. -/
theorem cotangentDefect_tetrahedralLinkFamily_eq_dedekind :
    cotangentDefect (tetrahedralLinkFamilyAction n) =
      2 * (DedekindSum.dedekindSumRat (6 * (n : ℤ) + 1) (6 * n) : ℝ) -
      2 * (DedekindSum.dedekindSumRat (6 * (n : ℤ) + 1) (12 * n) : ℝ) -
      4 * (DedekindSum.dedekindSumRat (6 * (n : ℤ) + 1) (18 * n) : ℝ) := by
  classical
  let ρ := tetrahedralLinkFamilyAction n
  let f : Effective n → ℝ := fun g =>
    rotationCotProduct (standardMatrix (ρ g).toLinearEquiv.toLinearMap)
  let sumH : Subgroup (Effective n) → ℝ := fun H => subgroupDefectSum ρ H
  have hcyclic (H : Subgroup (Effective n)) [IsCyclic H] :
      sumH H = 4 * Nat.card H *
        (DedekindSum.dedekindSumRat (6 * (n : ℤ) + 1) (Nat.card H) : ℝ) := by
    have hN : Fintype.card (Effective n) ∣ 72 * n := dvd_of_eq (by
      simpa only [Nat.card_eq_fintype_card] using effective_card n)
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      subgroupDefectSum_eq_uniform_dedekind ρ (tetrahedralLinkFamilyAction_free n hn)
        hN (tetrahedralLinkFamilyUnit n hn) (by push_cast; rfl)
        (exists_tetrahedralLinkFamily_torusPower n hn) H
  have hK : sumH (centralCyclicSubgroup n) = 4 * (6 * (n : ℝ)) *
      (DedekindSum.dedekindSumRat (6 * (n : ℤ) + 1) (6 * n) : ℝ) := by
    rw [hcyclic, centralCyclicSubgroup_card]
    push_cast
    rfl
  have hA (i : Fin 3) : sumH (coordinateCyclicSubgroup n i) = 4 * (12 * (n : ℝ)) *
      (DedekindSum.dedekindSumRat (6 * (n : ℤ) + 1) (12 * n) : ℝ) := by
    have := coordinateCyclicSubgroup_isCyclic n hn i
    rw [hcyclic, coordinateCyclicSubgroup_card]
    push_cast
    rfl
  have hB (i : Fin 4) : sumH (halfCyclicSubgroup n i) = 4 * (18 * (n : ℝ)) *
      (DedekindSum.dedekindSumRat (6 * (n : ℤ) + 1) (18 * n) : ℝ) := by
    rw [hcyclic, halfCyclicSubgroup_card]
    push_cast
    rfl
  have hsum := Subgroup.sum_erase_one_eq_sum_cover_sub (cyclicCoverSubgroup n)
    (centralCyclicSubgroup n) (centralCyclicSubgroup_le_cover n)
    (cyclicCoverSubgroup_inf n) (mem_cyclicCoverSubgroup n) f
  have heq : (fun a b : Effective n => Classical.propDecidable (a = b)) =
      decidableEqEffective n := Subsingleton.elim _ _
  rw [heq] at hsum
  have hsub (H : Subgroup (Effective n)) :
      (∑ h ∈ (Finset.univ.erase 1 : Finset H), f h) = sumH H := by
    exact (subgroupDefectSum_eq_erase ρ H).symm
  simp_rw [hsub] at hsum
  have hsplit : (∑ i : Fin 7, sumH (cyclicCoverSubgroup n i)) =
      (∑ i : Fin 3, sumH (coordinateCyclicSubgroup n i)) +
      ∑ i : Fin 4, sumH (halfCyclicSubgroup n i) := by
    simpa only [cyclicCoverSubgroup_castAdd, cyclicCoverSubgroup_natAdd] using
      (Fin.sum_univ_add (fun i : Fin (3 + 4) => sumH (cyclicCoverSubgroup n i)))
  rw [hsplit] at hsum
  simp only [hA, hB, hK, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  unfold cotangentDefect
  change -((Fintype.card (Effective n) : ℝ)⁻¹ * ∑ g ∈ Finset.univ.erase 1, f g) = _
  rw [hsum, ← Nat.card_eq_fintype_card, effective_card]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  push_cast
  field_simp
  ring

/-- The existing executable evaluator is the three-sum expression obtained from
the actual matrix defect. No subgroup census is a caller input. -/
theorem tetrahedralLinkFamilyEta_eq_dedekind :
    tetrahedralLinkFamilyEta n hn =
      2 * DedekindSum.dedekindSumRat (6 * (n : ℤ) + 1) (6 * n) -
      2 * DedekindSum.dedekindSumRat (6 * (n : ℤ) + 1) (12 * n) -
      4 * DedekindSum.dedekindSumRat (6 * (n : ℤ) + 1) (18 * n) := by
  have h := (tetrahedralLinkFamilyEta_eq_cotangentDefect n hn).trans
    (cotangentDefect_tetrahedralLinkFamily_eq_dedekind n hn)
  exact_mod_cast h

end RicciFlow.EtaSignature
