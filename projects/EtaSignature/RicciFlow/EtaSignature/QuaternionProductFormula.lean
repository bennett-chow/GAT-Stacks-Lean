/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.CircleProductEta
import RicciFlow.EtaSignature.UniformTorusDefect
import RicciFlow.GroupTheory.Quaternion.CyclicCover
import RicciFlow.GroupTheory.Subgroup.FiniteCover
import RicciFlow.NumberTheory.DedekindSum.HalfPeriod
import RicciFlow.NumberTheory.ZMod.SignedHalfPeriod
import Mathlib.Data.Fintype.BigOperators

/-! # Exact eta of coprime circle–generalized-quaternion products -/

namespace RicciFlow.EtaSignature

open IndexTheory.SphericalCotangentDefect QuaternionGroup

private def circlePreimage (m n : ℕ) (H : Subgroup (QuaternionGroup n)) :
    Subgroup (Multiplicative (ZMod m) × QuaternionGroup n) :=
  (⊤ : Subgroup (Multiplicative (ZMod m))).prod H

private theorem circlePreimage_card (m n : ℕ) [NeZero m]
    (H : Subgroup (QuaternionGroup n)) :
    Nat.card (circlePreimage m n H) = m * Nat.card H := by
  unfold circlePreimage
  rw [Nat.card_congr (Subgroup.prodEquiv (⊤ : Subgroup (Multiplicative (ZMod m))) H).toEquiv,
    Nat.card_prod, Subgroup.card_top, Nat.card_eq_fintype_card]
  simp

private theorem subgroup_sum_eq_erase {G : Type*} [Group G]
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

variable (m n : ℕ) [NeZero m] [NeZero n]
  (hcop : m.Coprime (Fintype.card (QuaternionGroup n)))

/-- The actual cyclic cover computes the intrinsic matrix defect by three full sums.
The cyclic endpoint `n = 1` is included without a strict-inclusion assumption. -/
theorem cotangentDefect_quaternionProduct_eq_dedekind :
    cotangentDefect (circleProductAction m (binaryDihedralRep n)) =
      2 * (DedekindSum.dedekindSumRat (ZMod.signedCrtExponent hcop) (2 * m) : ℝ) -
      2 * (DedekindSum.dedekindSumRat (ZMod.signedCrtExponent hcop) (2 * m * n) : ℝ) -
      4 * (DedekindSum.dedekindSumRat (ZMod.signedCrtExponent hcop) (4 * m) : ℝ) := by
  classical
  let ρ := circleProductAction m (binaryDihedralRep n)
  let f : Multiplicative (ZMod m) × QuaternionGroup n → ℝ := fun g =>
    rotationCotProduct (standardMatrix (ρ g).toLinearEquiv.toLinearMap)
  let sumH : Subgroup (Multiplicative (ZMod m) × QuaternionGroup n) → ℝ :=
    fun H => subgroupDefectSum ρ H
  have hcyclic (H : Subgroup (QuaternionGroup n)) [IsCyclic H] :
      sumH (circlePreimage m n H) = 4 * (m * Nat.card H) *
        (DedekindSum.dedekindSumRat (ZMod.signedCrtExponent hcop) (m * Nat.card H) : ℝ) := by
    have ht : IsCyclic (⊤ : Subgroup (Multiplicative (ZMod m))) :=
      Subgroup.topEquiv.isCyclic.mpr inferInstance
    have hd : Nat.card H ∣ Fintype.card (QuaternionGroup n) := by
      simpa only [Nat.card_eq_fintype_card] using H.card_subgroup_dvd_card
    have : IsCyclic (circlePreimage m n H) := by
      unfold circlePreimage
      rw [(Subgroup.prodEquiv (⊤ : Subgroup (Multiplicative (ZMod m))) H).isCyclic]
      apply Group.isCyclic_prod_iff.mpr
      refine ⟨ht, inferInstance, ?_⟩
      rw [Subgroup.card_top, Nat.card_eq_fintype_card]
      simpa using hcop.of_dvd_right hd
    have hN : Fintype.card (Multiplicative (ZMod m) × QuaternionGroup n) ∣
        m * Fintype.card (QuaternionGroup n) := by
      simp only [Fintype.card_prod, Fintype.card_multiplicative, ZMod.card, dvd_refl]
    have h := subgroupDefectSum_eq_uniform_dedekind ρ
      (circleProductAction_free m (binaryDihedralRep n) (binaryDihedralRep_injective n) hcop)
      hN (ZMod.signedCrtUnit hcop) rfl
      (exists_circleProduct_torusPower m (binaryDihedralRep n) hcop) (circlePreimage m n H)
    rw [circlePreimage_card] at h
    simpa only [Nat.cast_mul] using h
  have hK : sumH (circlePreimage m n (centralSubgroup n)) = 4 * (2 * (m : ℝ)) *
      (DedekindSum.dedekindSumRat (ZMod.signedCrtExponent hcop) (2 * m) : ℝ) := by
    have : IsCyclic (centralSubgroup n) := by unfold centralSubgroup; infer_instance
    rw [hcyclic, centralSubgroup_card]
    simp only [mul_comm m 2, Nat.cast_ofNat]
    ring
  have hA : sumH (circlePreimage m n (rotationSubgroup n)) = 4 * (2 * (m : ℝ) * n) *
      (DedekindSum.dedekindSumRat (ZMod.signedCrtExponent hcop) (2 * m * n) : ℝ) := by
    have : IsCyclic (rotationSubgroup n) := by unfold rotationSubgroup; infer_instance
    rw [hcyclic, rotationSubgroup_card]
    rw [show m * (2 * n) = 2 * m * n by ring]
    push_cast
    ring
  have hB (i : Fin n) : sumH (circlePreimage m n (offSubgroup n i)) = 4 * (4 * (m : ℝ)) *
      (DedekindSum.dedekindSumRat (ZMod.signedCrtExponent hcop) (4 * m) : ℝ) := by
    have : IsCyclic (offSubgroup n i) := by unfold offSubgroup; infer_instance
    rw [hcyclic, offSubgroup_card]
    simp only [mul_comm m 4, Nat.cast_ofNat]
    ring
  have hle (i : Option (Fin n)) : circlePreimage m n (centralSubgroup n) ≤
      circlePreimage m n (cyclicCoverSubgroup n i) := by
    intro g hg
    exact ⟨hg.1, centralSubgroup_le_cover n i hg.2⟩
  have hinf (i j : Option (Fin n)) (hij : i ≠ j) :
      circlePreimage m n (cyclicCoverSubgroup n i) ⊓ circlePreimage m n (cyclicCoverSubgroup n j) =
        circlePreimage m n (centralSubgroup n) := by
    ext g
    change ((True ∧ g.2 ∈ cyclicCoverSubgroup n i) ∧
      (True ∧ g.2 ∈ cyclicCoverSubgroup n j)) ↔ (True ∧ g.2 ∈ centralSubgroup n)
    rw [← cyclicCoverSubgroup_inf n i j hij]
    simp only [Subgroup.mem_inf, true_and]
  have hcover (g : Multiplicative (ZMod m) × QuaternionGroup n) :
      ∃ i, g ∈ circlePreimage m n (cyclicCoverSubgroup n i) := by
    obtain ⟨i, hi⟩ := mem_cyclicCoverSubgroup n g.2
    exact ⟨i, ⟨Subgroup.mem_top _, hi⟩⟩
  have hsum := Subgroup.sum_erase_one_eq_sum_cover_sub
    (fun i => circlePreimage m n (cyclicCoverSubgroup n i))
    (circlePreimage m n (centralSubgroup n)) hle hinf hcover f
  have heq : (fun a b : Multiplicative (ZMod m) × QuaternionGroup n =>
      Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Multiplicative (ZMod m) × QuaternionGroup n)) :=
    Subsingleton.elim _ _
  rw [heq] at hsum
  have hsub (H : Subgroup (Multiplicative (ZMod m) × QuaternionGroup n)) :
      (∑ h ∈ (Finset.univ.erase 1 : Finset H), f h) = sumH H :=
    (subgroup_sum_eq_erase ρ H).symm
  simp_rw [hsub] at hsum
  rw [Fintype.sum_option] at hsum
  simp only [cyclicCoverSubgroup, hA, hB, hK, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_option, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
  unfold cotangentDefect
  change -((Fintype.card (Multiplicative (ZMod m) × QuaternionGroup n) : ℝ)⁻¹ *
    ∑ g ∈ Finset.univ.erase 1, f g) = _
  rw [hsum]
  simp only [Fintype.card_prod, Fintype.card_multiplicative, ZMod.card, QuaternionGroup.card]
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  push_cast
  field_simp
  ring

/-- The accepted canonical product evaluator equals the three-sum calculation. -/
theorem circleProductEta_quaternion_eq_dedekind :
    circleProductEta m (QuaternionGroup n) hcop =
      2 * DedekindSum.dedekindSumRat (ZMod.signedCrtExponent hcop) (2 * m) -
      2 * DedekindSum.dedekindSumRat (ZMod.signedCrtExponent hcop) (2 * m * n) -
      4 * DedekindSum.dedekindSumRat (ZMod.signedCrtExponent hcop) (4 * m) := by
  have h := (circleProductEta_eq_cotangentDefect m (binaryDihedralRep n)
    (binaryDihedralRep_injective n) hcop).trans
    (cotangentDefect_quaternionProduct_eq_dedekind m n hcop)
  exact_mod_cast h

/-- One full Dedekind sum suffices for every positive coprime product parameter. -/
theorem circleProductEta_quaternion_eq_singleDedekind :
    circleProductEta m (QuaternionGroup n) hcop = 1 / 2 -
      2 * DedekindSum.dedekindSumRat (ZMod.signedCrtExponent hcop) (2 * m * n) := by
  rw [circleProductEta_quaternion_eq_dedekind m n hcop]
  have h := DedekindSum.dedekindSumRat_half_period_combination m
    (ZMod.signedCrtExponent hcop) (NeZero.pos m)
    (ZMod.signedCrtExponent_mod_four_mul hcop (by rw [QuaternionGroup.card]; omega))
  linarith

/-- Fast exact arithmetic, separate from the canonical distinct-carrier evaluator. -/
def quaternionProductEtaFast : ℚ :=
  1 / 2 - 2 * DedekindSum.dedekindSumRat (ZMod.signedCrtExponent hcop) (2 * m * n)

/-- The fast formula agrees with the already accepted canonical product evaluator. -/
theorem quaternionProductEtaFast_eq :
    quaternionProductEtaFast m n hcop = circleProductEta m (QuaternionGroup n) hcop :=
  (circleProductEta_quaternion_eq_singleDedekind m n hcop).symm

end RicciFlow.EtaSignature
