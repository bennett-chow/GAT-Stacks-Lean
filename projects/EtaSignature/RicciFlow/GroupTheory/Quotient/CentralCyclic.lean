/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.NumberTheory.ZMod.OddDouble
import RicciFlow.NumberTheory.ZMod.PeriodicHom
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.NoncommCoprod

/-! # CentralCyclicQuotient -/

namespace CentralCyclicQuotient

open ZMod.OddDouble

private def signHom {G : Type*} [Group G] (z : G) (hz : z ^ 2 = 1) :
    Multiplicative (ZMod 2) →* G :=
  (ZMod.periodicHom 2 z hz).copy (fun e => z ^ e.toAdd.val) (by
    funext e
    exact (ZMod.periodicHom_apply 2 z hz e).symm)

/-- Absorb the shared central sign into the right factor. -/
def centralMap {G : Type*} [Group G] (m : ℕ) (hm : Odd m)
    (z : G) (hz : z ^ 2 = 1) (hc : ∀ g : G, Commute z g) :
    Multiplicative (ZMod (2 * m)) × G →* Multiplicative (ZMod m) × G :=
  (((halfResidue m hm).toMultiplicative).comp (MonoidHom.fst _ _)).prod
    (MonoidHom.noncommCoprod
      ((signHom z hz).comp (parity m).toMultiplicative) (MonoidHom.id G)
      (fun t g => (hc g).pow_left (parity m t.toAdd).val))

/-- An explicit section, doubling the odd cyclic coordinate. -/
def sectionMap {G : Type*} (m : ℕ) (x : Multiplicative (ZMod m) × G) :
    Multiplicative (ZMod (2 * m)) × G :=
  (Multiplicative.ofAdd ((2 * x.1.toAdd.val : ℕ) : ZMod (2 * m)), x.2)

/-- The section is a right inverse to the central quotient map. -/
theorem section_rightInverse {G : Type*} [Group G] (m : ℕ) [NeZero m] (hm : Odd m)
    (z : G) (hz : z ^ 2 = 1) (hc : ∀ g : G, Commute z g) :
    Function.RightInverse (sectionMap (G := G) m) (centralMap m hm z hz hc) := by
  rintro ⟨a,g⟩
  apply Prod.ext
  · change Multiplicative.ofAdd (halfResidue m hm ((2 * a.toAdd.val : ℕ) : ZMod (2 * m))) = a
    rw [half_double]
    rfl
  · change z ^ (parity m ((2 * a.toAdd.val : ℕ) : ZMod (2 * m))).val * g = g
    rw [parity_double]
    simp

/-- The exact kernel consists of the identity and shared central sign. -/
theorem centralMap_eq_one_iff {G : Type*} [Group G] (m : ℕ) [NeZero m] (hm : Odd m)
    (z : G) (hz : z ^ 2 = 1) (hc : ∀ g : G, Commute z g)
    (t : Multiplicative (ZMod (2 * m))) (g : G) :
    centralMap m hm z hz hc (t,g) = 1 ↔
      (t = 1 ∧ g = 1) ∨ (t = Multiplicative.ofAdd (m : ZMod (2 * m)) ∧ g = z) := by
  constructor
  · intro h
    have ha : halfResidue m hm t.toAdd = 0 :=
      congrArg Multiplicative.toAdd (congrArg Prod.fst h)
    have hg : z ^ (parity m t.toAdd).val * g = 1 := congrArg Prod.snd h
    have ht := reconstruct m hm t.toAdd
    rw [ha] at ht
    simp only [ZMod.val_zero, Nat.mul_zero, zero_add] at ht
    generalize he : parity m t.toAdd = e at hg ht
    fin_cases e
    · left
      constructor
      · apply Multiplicative.toAdd.injective
        change t.toAdd = 0
        change t.toAdd = ((m * 0 : ℕ) : ZMod (2 * m)) at ht
        simpa only [Nat.mul_zero, Nat.cast_zero] using ht
      · change z ^ 0 * g = 1 at hg
        simpa only [pow_zero, one_mul] using hg
    · right
      constructor
      · apply Multiplicative.toAdd.injective
        change t.toAdd = (m : ZMod (2 * m))
        change t.toAdd = ((m * 1 : ℕ) : ZMod (2 * m)) at ht
        simpa only [Nat.mul_one] using ht
      · change z ^ 1 * g = 1 at hg
        have hg' : z * g = 1 := by simpa only [pow_one] using hg
        calc
          g = (z * z) * g := by rw [← pow_two, hz, one_mul]
          _ = z * (z * g) := mul_assoc _ _ _
          _ = z := by rw [hg', mul_one]
  · rintro (⟨ht,hg⟩ | ⟨ht,hg⟩)
    · rw [ht,hg]
      exact map_one _
    · rw [ht,hg]
      apply Prod.ext
      · change Multiplicative.ofAdd (halfResidue m hm (m : ZMod (2 * m))) = 1
        rw [half_midpoint]
        rfl
      · change z ^ (parity m (m : ZMod (2 * m))).val * z = 1
        rw [parity_midpoint m hm]
        change z ^ 1 * z = 1
        simpa only [pow_one, pow_two] using hz

/-- The computable canonical equivalence from the actual kernel quotient. -/
def quotientEquiv {G : Type*} [Group G] (m : ℕ) [NeZero m] (hm : Odd m)
    (z : G) (hz : z ^ 2 = 1) (hc : ∀ g : G, Commute z g) :
    (Multiplicative (ZMod (2 * m)) × G) ⧸ (centralMap m hm z hz hc).ker ≃*
      Multiplicative (ZMod m) × G :=
  QuotientGroup.quotientKerEquivOfRightInverse (centralMap m hm z hz hc)
    (sectionMap m) (section_rightInverse m hm z hz hc)

end CentralCyclicQuotient
