/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quotient.CentralCyclic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.TypeTags.Finite

/-! # A cyclic factor linked to a binary character

The diagonal kernel is defined by an ambient-coordinate test. At odd left
half-order it can be trivial because the ambient diagonal is outside the link.
-/

namespace CyclicCharacterLink

open ZMod.OddDouble

variable {G : Type*} [Group G]

/-- The actual fiber product of a cyclic parity and a binary character. -/
def subgroup (m : ℕ) (χ : G →* Multiplicative (ZMod 2)) :
    Subgroup (Multiplicative (ZMod (2 * m)) × G) :=
  (((parity m).toMultiplicative).comp (MonoidHom.fst _ _)).eqLocus
    (χ.comp (MonoidHom.snd _ _))

instance decidableMem (m : ℕ) (χ : G →* Multiplicative (ZMod 2)) :
    DecidablePred (fun g : Multiplicative (ZMod (2 * m)) × G => g ∈ subgroup m χ) :=
  fun g => inferInstanceAs (Decidable ((parity m).toMultiplicative g.1 = χ g.2))

private def diagonal (m : ℕ) (z : Subgroup.center G) :
    Multiplicative (ZMod (2 * m)) × G := (Multiplicative.ofAdd (m : ZMod (2 * m)), z)

private theorem diagonal_sq (m : ℕ) (z : Subgroup.center G) (hz : (z : G) ^ 2 = 1) :
    diagonal m z * diagonal m z = 1 := by
  apply Prod.ext
  · change Multiplicative.ofAdd ((m : ZMod (2 * m)) + m) = Multiplicative.ofAdd 0
    apply congrArg Multiplicative.ofAdd
    simpa only [two_mul, Nat.cast_add] using ZMod.natCast_self (2 * m)
  · change (z : G) * (z : G) = 1
    exact (pow_two (z : G)) ▸ hz

/-- The intersection with the ambient two-element diagonal subgroup, with an
explicit finite equality test. The diagonal need not belong to the link. -/
def centralKernel (m : ℕ) (χ : G →* Multiplicative (ZMod 2))
    (z : Subgroup.center G) (hz : (z : G) ^ 2 = 1) : Subgroup (subgroup m χ) where
  carrier := {g | g.val = 1 ∨ g.val = diagonal m z}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    change a.val * b.val = 1 ∨ a.val * b.val = diagonal m z
    rcases ha with ha | ha <;> rcases hb with hb | hb
    all_goals rw [ha, hb]; simp [diagonal_sq m z hz]
  inv_mem' := by
    intro a ha
    change a.val⁻¹ = 1 ∨ a.val⁻¹ = diagonal m z
    rcases ha with ha | ha
    · rw [ha, inv_one]; exact Or.inl rfl
    · rw [ha]; exact Or.inr (inv_eq_of_mul_eq_one_left (diagonal_sq m z hz))

theorem mem_centralKernel_iff (m : ℕ) (χ : G →* Multiplicative (ZMod 2))
    (z : Subgroup.center G) (hz : (z : G) ^ 2 = 1) (g : subgroup m χ) :
    g ∈ centralKernel m χ z hz ↔
      g.val = 1 ∨ g.val = (Multiplicative.ofAdd (m : ZMod (2 * m)), (z : G)) := Iff.rfl

instance decidableMemCentralKernel [DecidableEq G] (m : ℕ)
    (χ : G →* Multiplicative (ZMod 2)) (z : Subgroup.center G) (hz : (z : G) ^ 2 = 1) :
    DecidablePred (fun g : subgroup m χ => g ∈ centralKernel m χ z hz) :=
  fun g => inferInstanceAs (Decidable (g.val = 1 ∨ g.val = diagonal m z))

instance centralKernel_normal (m : ℕ) (χ : G →* Multiplicative (ZMod 2))
    (z : Subgroup.center G) (hz : (z : G) ^ 2 = 1) : (centralKernel m χ z hz).Normal := by
  apply Subgroup.normal_of_le_center
  intro a ha
  apply Subgroup.mem_center_iff.mpr
  intro b
  apply Subtype.ext
  change b.val * a.val = a.val * b.val
  rcases ha with ha | ha
  · rw [ha, mul_one, one_mul]
  · rw [ha]
    apply Prod.ext
    · exact mul_comm _ _
    · exact (Subgroup.mem_center_iff.mp z.property) b.val.2

instance (priority := 2000) decidableRelCentralKernel [DecidableEq G] (m : ℕ)
    (χ : G →* Multiplicative (ZMod 2)) (z : Subgroup.center G) (hz : (z : G) ^ 2 = 1) :
    DecidableRel (QuotientGroup.leftRel (centralKernel m χ z hz)).r :=
  fun a b => decidable_of_iff (a⁻¹ * b ∈ centralKernel m χ z hz)
    QuotientGroup.leftRel_apply.symm

/-- The standard quotient by the actual diagonal intersection. -/
abbrev Effective (m : ℕ) (χ : G →* Multiplicative (ZMod 2))
    (z : Subgroup.center G) (hz : (z : G) ^ 2 = 1) := subgroup m χ ⧸ centralKernel m χ z hz

instance (priority := 2000) decidableEqEffective [DecidableEq G] (m : ℕ)
    (χ : G →* Multiplicative (ZMod 2)) (z : Subgroup.center G) (hz : (z : G) ^ 2 = 1) :
    DecidableEq (Effective m χ z hz) :=
  @Quotient.decidableEq _ (QuotientGroup.leftRel (centralKernel m χ z hz))
    (decidableRelCentralKernel m χ z hz)

/-- The restriction of the actual central-sign absorption map. -/
def oddMap (m : ℕ) (hm : Odd m) (χ : G →* Multiplicative (ZMod 2))
    (z : Subgroup.center G) (hz : (z : G) ^ 2 = 1) :
    subgroup m χ →* Multiplicative (ZMod m) × G :=
  (CentralCyclicQuotient.centralMap m hm (z : G) hz
    (fun g => ((Subgroup.mem_center_iff.mp z.property) g).symm)).comp (subgroup m χ).subtype

/-- At odd half-order the ambient diagonal is outside the link. -/
theorem centralKernel_eq_bot_of_odd (m : ℕ) (hm : Odd m)
    (χ : G →* Multiplicative (ZMod 2)) (z : Subgroup.center G) (hz : (z : G) ^ 2 = 1)
    (hχ : χ z = 1) : centralKernel m χ z hz = ⊥ := by
  apply le_antisymm _ bot_le
  intro g hg
  change g = 1
  rcases hg with hg | hg
  · exact Subtype.ext hg
  · have hp := g.property
    change (parity m).toMultiplicative g.val.1 = χ g.val.2 at hp
    rw [hg] at hp
    change Multiplicative.ofAdd (parity m (m : ZMod (2 * m))) = χ z at hp
    rw [parity_midpoint m hm, hχ] at hp
    exact False.elim ((by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) hp)

private theorem oddMap_injective (m : ℕ) [NeZero m] (hm : Odd m)
    (χ : G →* Multiplicative (ZMod 2)) (z : Subgroup.center G) (hz : (z : G) ^ 2 = 1)
    (hχ : χ z = 1) : Function.Injective (oddMap m hm χ z hz) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro g hg
  change g = 1
  have he := (CentralCyclicQuotient.centralMap_eq_one_iff m hm (z : G) hz
    (fun g => ((Subgroup.mem_center_iff.mp z.property) g).symm) g.val.1 g.val.2).mp hg
  have hk : g ∈ centralKernel m χ z hz := by
    rcases he with he | he
    · exact Or.inl (Prod.ext he.1 he.2)
    · exact Or.inr (Prod.ext he.1 he.2)
  rw [centralKernel_eq_bot_of_odd m hm χ z hz hχ] at hk
  exact hk

private def oddSection (m : ℕ) (hm : Odd m) (χ : G →* Multiplicative (ZMod 2))
    (z : Subgroup.center G) (hχ : χ z = 1) (x : Multiplicative (ZMod m) × G) :
    subgroup m χ :=
  ⟨CentralCyclicQuotient.sectionMap m x * diagonal m z ^ (χ x.2).toAdd.val, by
    change (parity m).toMultiplicative
      ((CentralCyclicQuotient.sectionMap m x).1 * (diagonal m z).1 ^ (χ x.2).toAdd.val) =
        χ (x.2 * (z : G) ^ (χ x.2).toAdd.val)
    rw [map_mul, map_pow, map_mul, map_pow, hχ, one_pow, mul_one]
    change Multiplicative.ofAdd (parity m ((2 * x.1.toAdd.val : ℕ) : ZMod (2 * m))) *
      Multiplicative.ofAdd (parity m (m : ZMod (2 * m))) ^ (χ x.2).toAdd.val = χ x.2
    rw [parity_double, parity_midpoint m hm, show Multiplicative.ofAdd (0 : ZMod 2) = 1 from rfl,
      one_mul]
    apply Multiplicative.toAdd.injective
    change (χ x.2).toAdd.val • (1 : ZMod 2) = (χ x.2).toAdd
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]⟩

private theorem oddSection_rightInverse (m : ℕ) [NeZero m] (hm : Odd m)
    (χ : G →* Multiplicative (ZMod 2)) (z : Subgroup.center G) (hz : (z : G) ^ 2 = 1)
    (hχ : χ z = 1) : Function.RightInverse (oddSection m hm χ z hχ) (oddMap m hm χ z hz) := by
  intro x
  let f := CentralCyclicQuotient.centralMap m hm (z : G) hz
    (fun g => ((Subgroup.mem_center_iff.mp z.property) g).symm)
  change f (CentralCyclicQuotient.sectionMap m x * diagonal m z ^ (χ x.2).toAdd.val) = x
  rw [map_mul, map_pow]
  have hd : f (diagonal m z) = 1 :=
    (CentralCyclicQuotient.centralMap_eq_one_iff m hm (z : G) hz _ _ _).mpr
      (Or.inr ⟨rfl, rfl⟩)
  rw [hd, one_pow, mul_one]
  exact CentralCyclicQuotient.section_rightInverse m hm (z : G) hz _ x

/-- The computable odd-order splitting, with a character-corrected explicit inverse. -/
def oddEquiv (m : ℕ) [NeZero m] (hm : Odd m) (χ : G →* Multiplicative (ZMod 2))
    (z : Subgroup.center G) (hz : (z : G) ^ 2 = 1) (hχ : χ z = 1) :
    subgroup m χ ≃* Multiplicative (ZMod m) × G where
  toFun := oddMap m hm χ z hz
  invFun := oddSection m hm χ z hχ
  left_inv _ := oddMap_injective m hm χ z hz hχ (oddSection_rightInverse m hm χ z hz hχ _)
  right_inv := oddSection_rightInverse m hm χ z hz hχ
  map_mul' := map_mul (oddMap m hm χ z hz)

/-- The splitting uses exactly the accepted central quotient map on raw coordinates. -/
theorem oddEquiv_apply (m : ℕ) [NeZero m] (hm : Odd m)
    (χ : G →* Multiplicative (ZMod 2)) (z : Subgroup.center G) (hz : (z : G) ^ 2 = 1)
    (hχ : χ z = 1) (g : subgroup m χ) :
    oddEquiv m hm χ z hz hχ g = CentralCyclicQuotient.centralMap m hm (z : G) hz
      (fun g => ((Subgroup.mem_center_iff.mp z.property) g).symm) g.val := rfl

/-- The effective odd link is computably the same product, because its kernel is trivial. -/
def effectiveOddEquiv (m : ℕ) [NeZero m] (hm : Odd m)
    (χ : G →* Multiplicative (ZMod 2)) (z : Subgroup.center G) (hz : (z : G) ^ 2 = 1)
    (hχ : χ z = 1) : Effective m χ z hz ≃* Multiplicative (ZMod m) × G :=
  ((QuotientGroup.quotientMulEquivOfEq (centralKernel_eq_bot_of_odd m hm χ z hz hχ)).trans
    QuotientGroup.quotientBot).trans (oddEquiv m hm χ z hz hχ)

theorem effectiveOddEquiv_apply_mk (m : ℕ) [NeZero m] (hm : Odd m)
    (χ : G →* Multiplicative (ZMod 2)) (z : Subgroup.center G) (hz : (z : G) ^ 2 = 1)
    (hχ : χ z = 1) (g : subgroup m χ) :
    effectiveOddEquiv m hm χ z hz hχ (QuotientGroup.mk' (centralKernel m χ z hz) g) =
      oddEquiv m hm χ z hz hχ g := rfl

private def discrepancy (m : ℕ) (χ : G →* Multiplicative (ZMod 2)) :
    Multiplicative (ZMod (2 * m)) × G →* Multiplicative (ZMod 2) :=
  ((parity m).toMultiplicative).comp (MonoidHom.fst _ _) / (χ.comp (MonoidHom.snd _ _))

private theorem discrepancy_ker (m : ℕ) (χ : G →* Multiplicative (ZMod 2)) :
    (discrepancy m χ).ker = subgroup m χ := by
  ext g
  change (parity m).toMultiplicative g.1 / χ g.2 = 1 ↔ _
  exact div_eq_one

private theorem discrepancy_surjective (m : ℕ) (χ : G →* Multiplicative (ZMod 2)) :
    Function.Surjective (discrepancy m χ) := by
  intro e
  fin_cases e
  · exact ⟨1, map_one _⟩
  · refine ⟨(Multiplicative.ofAdd (1 : ZMod (2 * m)), 1), ?_⟩
    change Multiplicative.ofAdd (parity m (1 : ZMod (2 * m))) / χ 1 = _
    rw [map_one χ, div_one]
    change Multiplicative.ofAdd
      (ZMod.castHom (dvd_mul_right 2 m) (ZMod 2) (1 : ZMod (2 * m))) = _
    rw [map_one]
    rfl

/-- Linking by a binary character cuts the ambient product cardinality in half. -/
theorem raw_card [Finite G] (m : ℕ) [NeZero m] (χ : G →* Multiplicative (ZMod 2)) :
    Nat.card (subgroup m χ) = m * Nat.card G := by
  classical
  let := Fintype.ofFinite G
  have h := Subgroup.card_ker_mul_card_of_surjective (discrepancy_surjective m χ)
  rw [discrepancy_ker] at h
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_multiplicative, ZMod.card] at h
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
  calc
    Nat.card (subgroup m χ) * 2 = (2 * m) * Nat.card G := by
      simpa only [Nat.card_eq_fintype_card] using h
    _ = (m * Nat.card G) * 2 := by ac_rfl

theorem effective_card_odd (m : ℕ) [NeZero m] (hm : Odd m)
    (χ : G →* Multiplicative (ZMod 2)) (z : Subgroup.center G) (hz : (z : G) ^ 2 = 1)
    (hχ : χ z = 1) : Nat.card (Effective m χ z hz) = m * Nat.card G := by
  rw [Nat.card_congr (effectiveOddEquiv m hm χ z hz hχ).toEquiv,
    Nat.card_prod, Nat.card_eq_fintype_card (α := Multiplicative (ZMod m)),
    Fintype.card_multiplicative, ZMod.card]

/-- At positive even half-order the actual diagonal intersection has two elements. -/
theorem centralKernel_card_even (m : ℕ) [NeZero m] (hm : Even m)
    (χ : G →* Multiplicative (ZMod 2)) (z : Subgroup.center G) (hz : (z : G) ^ 2 = 1)
    (hχ : χ z = 1) : Nat.card (centralKernel m χ z hz) = 2 := by
  have hd : diagonal m z ∈ subgroup m χ := by
    change Multiplicative.ofAdd (parity m (m : ZMod (2 * m))) = χ z
    rw [hχ]
    apply congrArg Multiplicative.ofAdd
    change ZMod.castHom (dvd_mul_right 2 m) (ZMod 2) (m : ZMod (2 * m)) = 0
    rw [map_natCast]
    exact (ZMod.natCast_eq_zero_iff m 2).mpr (even_iff_two_dvd.mp hm)
  let d : subgroup m χ := ⟨diagonal m z, hd⟩
  have hne : d ≠ 1 := by
    intro h
    have hp := congrArg (fun g : subgroup m χ => g.val.1.toAdd) h
    change (m : ZMod (2 * m)) = 0 at hp
    have hdiv := (ZMod.natCast_eq_zero_iff m (2 * m)).mp hp
    have hle := Nat.le_of_dvd (NeZero.pos m) hdiv
    have := NeZero.pos m
    omega
  change {g : subgroup m χ | g.val = 1 ∨ g.val = diagonal m z}.ncard = 2
  have he : {g : subgroup m χ | g.val = 1 ∨ g.val = diagonal m z} = {1, d} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
    rfl
  rw [he]
  exact Set.ncard_pair hne.symm

/-- The quotient order on the even half-order side, without a freeness assumption. -/
theorem effective_card_even [Finite G] (m : ℕ) [NeZero m] (hm : Even m)
    (χ : G →* Multiplicative (ZMod 2)) (z : Subgroup.center G) (hz : (z : G) ^ 2 = 1)
    (hχ : χ z = 1) : Nat.card (Effective m χ z hz) = m * Nat.card G / 2 := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (centralKernel m χ z hz)
  rw [raw_card, centralKernel_card_even m hm χ z hz hχ] at h
  rw [h, Nat.mul_div_cancel _ (by decide : 0 < 2)]

end CyclicCharacterLink
