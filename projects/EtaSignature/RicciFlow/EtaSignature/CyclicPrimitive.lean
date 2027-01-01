/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.CyclicRestriction
import RicciFlow.GroupTheory.CyclicSubgroups.Partition
import RicciFlow.NumberTheory.DedekindSum.Primitive

/-! # Möbius evaluation of generator contributions from oriented certificates -/

namespace RicciFlow.EtaSignature.CyclicRestrictionCertificate

open IndexTheory.SphericalCotangentDefect FiniteCyclicSubgroups
open scoped ArithmeticFunction.Moebius

local notation "E4" => EuclideanSpace ℝ (Fin 4)

variable {G : Type*} [Group G] {ρ : G →* (E4 ≃ₗᵢ[ℝ] E4)} {H : Subgroup G}
  [Fintype H] {d : ℕ} [NeZero d] {q : (ZMod d)ˣ}

open scoped Classical in
private theorem orderDividing_defect_sum_eq (c : CyclicRestrictionCertificate ρ H d q)
    {e : ℕ} (he : e ∣ d) :
    orderDividingSum (fun h : H =>
      rotationCotProduct (standardMatrix (ρ h).toLinearEquiv.toLinearMap)) e =
        subgroupDefectSum (ρ.comp H.subtype) (divisorSubgroup c.equiv e) := by
  classical
  have : IsCyclic H := isCyclic_of_surjective c.equiv c.equiv.surjective
  conv_lhs => rw [← card_divisorSubgroup c.equiv he]
  rw [orderDividingSum_eq_sum_subgroup]
  simp only [subgroupDefectSum, MonoidHom.comp_apply, Subgroup.coe_subtype]
  apply Finset.sum_congr
  · ext x
    simp
  · intro x _
    rfl

open scoped Classical in
/-- The defect of each actual divisor subgroup partitions into the generator
contributions of its divisor subgroups, with the identity always omitted. -/
theorem divisor_partition (c : CyclicRestrictionCertificate ρ H d q)
    {e : ℕ} [NeZero e] (he : e ∣ d) :
    subgroupDefectSum (ρ.comp H.subtype) (divisorSubgroup c.equiv e) =
      ∑ a ∈ e.divisors, orderSum (fun x : divisorSubgroup c.equiv a =>
        rotationCotProduct (standardMatrix (ρ (x : H)).toLinearEquiv.toLinearMap)) a := by
  have : IsCyclic H := isCyclic_of_surjective c.equiv c.equiv.surjective
  rw [← c.orderDividing_defect_sum_eq he, ← sum_orderSum_divisors _ (NeZero.ne e)]
  apply Finset.sum_congr rfl
  intro a ha
  have had : a ∣ d := (Nat.mem_divisors.mp ha).1.trans he
  conv_lhs => rw [← card_divisorSubgroup c.equiv had]
  rw [orderSum_eq_orderSum_subgroup]
  rw [card_divisorSubgroup c.equiv had]

open scoped Classical in
/-- The order-one divisor has zero defect; it contains no nonidentity generator. -/
theorem divisor_defect_sum_one (c : CyclicRestrictionCertificate ρ H d q) :
    subgroupDefectSum (ρ.comp H.subtype) (divisorSubgroup c.equiv 1) = 0 := by
  rw [← c.orderDividing_defect_sum_eq (one_dvd d), orderDividingSum_one]

/-- The generator contribution is the Möbius transform of the divisor defect sums. -/
theorem primitive_defect_sum_eq (c : CyclicRestrictionCertificate ρ H d q) :
    orderSum (fun h : H =>
      rotationCotProduct (standardMatrix (ρ h).toLinearEquiv.toLinearMap)) d =
        4 * (DedekindSum.primitiveSumRat (q.val.val : ℤ) d : ℝ) := by
  classical
  have : IsCyclic H := isCyclic_of_surjective c.equiv c.equiv.surjective
  rw [orderSum_eq_moebius _ (NeZero.pos d), DedekindSum.primitiveSumRat_cast,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hed : e ∣ d := (Nat.mem_divisors.mp he).1
  have : NeZero e := ⟨(Nat.pos_of_dvd_of_pos hed (NeZero.pos d)).ne'⟩
  rw [c.orderDividing_defect_sum_eq hed, c.divisor_defect_sum_eq hed]
  ring

open scoped Classical in
/-- The displayed Möbius formula for generators of the actual cyclic subgroup.
The explicit identity exclusion gives zero also when the subgroup is trivial. -/
theorem generator_defect_sum_eq (c : CyclicRestrictionCertificate ρ H d q) :
    (∑ h ∈ (Finset.univ.erase (1 : H)).filter (fun h => Subgroup.zpowers h = ⊤),
      rotationCotProduct (standardMatrix (ρ h).toLinearEquiv.toLinearMap)) =
        4 * (DedekindSum.primitiveSumRat (q.val.val : ℤ) d : ℝ) := by
  have h := orderSum_card_eq_sum_generators (fun h : H =>
    rotationCotProduct (standardMatrix (ρ h).toLinearEquiv.toLinearMap))
  rw [c.card_eq] at h
  refine (Finset.sum_congr ?_ (fun _ _ => rfl)).trans (h.symm.trans c.primitive_defect_sum_eq)
  ext x
  simp

end RicciFlow.EtaSignature.CyclicRestrictionCertificate
