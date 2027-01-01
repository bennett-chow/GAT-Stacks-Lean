/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.CircleProductEta
import RicciFlow.EtaSignature.UniformTorusDefect
import RicciFlow.GroupTheory.Quaternion.BinaryOctahedralRealization
import RicciFlow.GroupTheory.Quaternion.BinaryOctahedralProductCover
import RicciFlow.GroupTheory.Subgroup.FiniteCover

/-! # Four exact Dedekind sums for the coprime circle–octahedral action -/

namespace RicciFlow.EtaSignature

open IndexTheory.SphericalCotangentDefect BinaryOctahedral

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

variable (m : ℕ) [NeZero m] (hcop : m.Coprime (Fintype.card Group))

/-- An executable four-sum expression, with the established CRT sign convention. -/
def octahedralProductEtaFast : ℚ :=
  2 * DedekindSum.dedekindSumRat (ZMod.signedCrtExponent hcop) (2 * m) -
  2 * DedekindSum.dedekindSumRat (ZMod.signedCrtExponent hcop) (4 * m) -
  2 * DedekindSum.dedekindSumRat (ZMod.signedCrtExponent hcop) (6 * m) -
  2 * DedekindSum.dedekindSumRat (ZMod.signedCrtExponent hcop) (8 * m)

/-- The four sums follow from actual cyclic subgroups and positive matrix frames. -/
theorem cotangentDefect_octahedralProduct_eq :
    cotangentDefect (circleProductAction m representation) =
      (octahedralProductEtaFast m hcop : ℝ) := by
  classical
  let ρ := circleProductAction m representation
  let f : Multiplicative (ZMod m) × Group → ℝ := fun g =>
    rotationCotProduct (standardMatrix (ρ g).toLinearEquiv.toLinearMap)
  let sumH : Subgroup (Multiplicative (ZMod m) × Group) → ℝ :=
    fun H => subgroupDefectSum ρ H
  have hcyclic (H : Subgroup Group) [IsCyclic H] :
      sumH (circlePreimage m H) = 4 * (m * Nat.card H) *
        (DedekindSum.dedekindSumRat (ZMod.signedCrtExponent hcop) (m * Nat.card H) : ℝ) := by
    have := circlePreimage_isCyclic m H (by simpa only [card] using hcop)
    have hN : Fintype.card (Multiplicative (ZMod m) × Group) ∣ m * Fintype.card Group := by
      simp only [Fintype.card_prod, Fintype.card_multiplicative, ZMod.card, dvd_refl]
    have h := subgroupDefectSum_eq_uniform_dedekind ρ
      (circleProductAction_free m representation representation_injective hcop)
      hN (ZMod.signedCrtUnit hcop) rfl
      (exists_circleProduct_torusPower m representation hcop) (circlePreimage m H)
    rw [circlePreimage_card] at h
    simpa only [Nat.cast_mul] using h
  have hsum := Subgroup.sum_erase_one_eq_sum_cover_sub
    (fun i => circlePreimage m (coverSubgroup i)) (circlePreimage m coverCenter)
    (circlePreimage_center_le m) (circlePreimage_cover_inf m)
    (mem_circlePreimage_cover m) f
  simp only [f, ← subgroup_sum_eq_erase] at hsum
  have heq : (fun a b : Multiplicative (ZMod m) × Group => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Multiplicative (ZMod m) × Group)) := Subsingleton.elim _ _
  rw [heq] at hsum
  change (∑ g ∈ Finset.univ.erase 1, f g) =
    (∑ i : Fin 13, sumH (circlePreimage m (coverSubgroup i))) -
      (Fintype.card (Fin 13) - 1) • sumH (circlePreimage m coverCenter) at hsum
  simp_rw [hcyclic] at hsum
  simp_rw [coverSubgroup_card, coverCenter_card] at hsum
  norm_num only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Nat.reduceAdd,
    Nat.reduceLT, ite_true, ite_false, Fintype.card_fin, Nat.reduceSub,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at hsum
  unfold cotangentDefect
  change -((Fintype.card (Multiplicative (ZMod m) × Group) : ℝ)⁻¹ *
    ∑ g ∈ Finset.univ.erase 1, f g) = _
  rw [hsum]
  simp only [Fintype.card_prod, Fintype.card_multiplicative, ZMod.card, card,
    octahedralProductEtaFast, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, Nat.cast_mul,
    Nat.cast_ofNat]
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  simp only [mul_comm m 2, mul_comm m 4, mul_comm m 6, mul_comm m 8]
  field_simp
  ring

/-- The faster expression equals the accepted distinct-cyclic-subgroup algorithm. -/
theorem octahedralProductEtaFast_eq :
    octahedralProductEtaFast m hcop = circleProductEta m Group hcop := by
  have h := (cotangentDefect_octahedralProduct_eq m hcop).symm.trans
    (circleProductEta_eq_cotangentDefect m representation representation_injective hcop).symm
  exact_mod_cast h

end RicciFlow.EtaSignature
