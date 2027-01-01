/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.NumberTheory.ZMod.CyclicQuotient
import Mathlib.GroupTheory.Goursat

/-! # Subdirect products with a specified cyclic left factor

A subgroup projecting onto both factors is a fiber product for canonical residue
reduction on the left and an onto character on the right. The equality concerns
the original ambient coordinates, not an arbitrary cyclic reparametrization.
-/

namespace Subgroup

variable {G : Type*} [Group G] {n : ℕ}

/-- Every subdirect product with a finite cyclic left factor is an actual
canonical-residue fiber. The character and quotient modulus are conclusions. -/
theorem exists_cyclic_fiber_of_surjective [NeZero n]
    (H : Subgroup (Multiplicative (ZMod n) × G))
    (hleft : Function.Surjective (Prod.fst ∘ H.subtype))
    (hright : Function.Surjective (Prod.snd ∘ H.subtype)) :
    ∃ (d : ℕ) (hd : d ∣ n) (χ : G →* Multiplicative (ZMod d)),
      0 < d ∧ Function.Surjective χ ∧
        ∀ (t : Multiplicative (ZMod n)) (g : G),
          (t, g) ∈ H ↔
            (ZMod.castHom hd (ZMod d)).toAddMonoidHom.toMultiplicative t = χ g := by
  let K := H.goursatFst
  let L := H.goursatSnd
  let : L.Normal := H.normal_goursatSnd hright
  obtain ⟨e, he⟩ := H.goursat_surjective hleft hright
  let q := ZMod.quotientGeneratorEquiv K
  let χ : G →* Multiplicative (ZMod (Nat.card (Multiplicative (ZMod n) ⧸ K))) :=
    q.symm.toMonoidHom.comp (e.symm.toMonoidHom.comp (QuotientGroup.mk' L))
  refine ⟨_, ZMod.quotient_card_dvd K, χ, ?_, ?_, ?_⟩
  · exact Nat.card_pos
  · exact q.symm.surjective.comp (e.symm.surjective.comp (QuotientGroup.mk'_surjective L))
  · intro t g
    have hmem : (t, g) ∈ H ↔ e (QuotientGroup.mk' K t) = QuotientGroup.mk' L g := by
      constructor
      · intro hg
        have himage : (QuotientGroup.mk' K t, QuotientGroup.mk' L g) ∈
            (((QuotientGroup.mk' K).prodMap (QuotientGroup.mk' L)).comp H.subtype).range :=
          ⟨⟨(t, g), hg⟩, rfl⟩
        rw [he] at himage
        exact himage
      · intro hg
        have himage : (QuotientGroup.mk' K t, QuotientGroup.mk' L g) ∈
            (((QuotientGroup.mk' K).prodMap (QuotientGroup.mk' L)).comp H.subtype).range := by
          rw [he]
          exact hg
        obtain ⟨y, hy⟩ := himage
        have hdiff : (t, g) / y.val ∈ H.goursatFst.prod H.goursatSnd := by
          constructor
          · exact QuotientGroup.eq_iff_div_mem.mp (congrArg Prod.fst hy).symm
          · exact QuotientGroup.eq_iff_div_mem.mp (congrArg Prod.snd hy).symm
        simpa only [div_mul_cancel] using
          H.mul_mem (H.goursatFst_prod_goursatSnd_le hdiff) y.property
    rw [hmem]
    change e (QuotientGroup.mk' K t) = QuotientGroup.mk' L g ↔
      (ZMod.castHom (ZMod.quotient_card_dvd K)
        (ZMod (Nat.card (Multiplicative (ZMod n) ⧸ K)))).toAddMonoidHom.toMultiplicative t =
          q.symm (e.symm (QuotientGroup.mk' L g))
    rw [← ZMod.quotientGeneratorEquiv_symm_mk]
    change _ ↔ q.symm (QuotientGroup.mk' K t) = q.symm (e.symm (QuotientGroup.mk' L g))
    rw [q.symm.injective.eq_iff, ← e.injective.eq_iff, e.apply_symm_apply]

end Subgroup
