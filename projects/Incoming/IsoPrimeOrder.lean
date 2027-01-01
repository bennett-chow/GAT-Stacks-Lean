/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of orders on an isomorphism open.
-/
import FieldComparison
import Mathlib.AlgebraicGeometry.OrderOfVanishing
import Mathlib.AlgebraicGeometry.Restrict

/-! # Orders at corresponding prime divisors

An isomorphism of stalks identifies the two ideal lattices and the
principal ideals. Their coheights compute the lengths of the quotient
modules. Taking fractions then gives the equality of orders.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace MMPCheck.Projective

private theorem iso_ring_order {R S : Type*} [CommRing R] [CommRing S]
    (f : R ≃+* S) (a : R) : Ring.ord S (f a) = Ring.ord R a := by
  have h := Order.coheight_orderIso f.idealComapOrderIso.symm (Ideal.span {a})
  rw [RingEquiv.idealComapOrderIso_symm_apply, Ideal.map_span, Set.image_singleton] at h
  unfold Ring.ord
  rw [Module.length_quotient, Module.length_quotient]
  exact h

private theorem iso_stalk_order {R S K L : Type*} [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] [IsNoetherianRing R] [IsNoetherianRing S]
    [Ring.KrullDimLE 1 R] [Ring.KrullDimLE 1 S]
    [Field K] [Field L] [Algebra R K] [Algebra S L] [IsFractionRing R K] [IsFractionRing S L]
    (f : R ≃+* S) (a : R) :
    Ring.ordFrac S (algebraMap S L (f a)) = Ring.ordFrac R (algebraMap R K a) := by
  by_cases ha : a = 0
  · simp only [ha, map_zero]
  have hb : f a ≠ 0 := fun h => ha (f.injective (h.trans (map_zero f).symm))
  rw [Ring.ordFrac_eq_ord S hb, Ring.ordFrac_eq_ord R ha,
    Ring.ordMonoidWithZeroHom_eq_ord (mem_nonZeroDivisors_iff_ne_zero.mpr hb),
    Ring.ordMonoidWithZeroHom_eq_ord (mem_nonZeroDivisors_iff_ne_zero.mpr ha), iso_ring_order]

private theorem iso_stalk_map {M X : Scheme.{0}} (p : M ⟶ X) [IsIso p] (y : M) :
    IsIso (p.stalkMap y) := by
  have : IsOpenImmersion p := IsOpenImmersion.of_isIso p
  infer_instance

/-- The chosen field equivalence preserves the order of each rational
function over the isomorphism open. No normality of either scheme is used. -/
theorem iso_prime_order {M X : Scheme.{0}} [IsIntegral M] [IsIntegral X]
    [IsLocallyNoetherian M] [IsLocallyNoetherian X] (p : M ⟶ X)
    (e : X.functionField ≃+* M.functionField) (he : respects_stalks p e) (y : M)
    (hy : Order.coheight y = 1) (ho : ∃ U : X.Opens, p y ∈ U ∧ IsIso (p ∣_ U)) :
    Order.coheight (p y) = 1 ∧ Function.Surjective (p.stalkMap y) ∧
      ∀ a : X.functionField, a ≠ 0 → Scheme.ord (e a) y = Scheme.ord a (p y) := by
  obtain ⟨U, hu, hU⟩ := ho
  have : IsIso (p.stalkMap y) :=
    (Arrow.isIso_iff_isIso_of_isIso (morphismRestrictStalkMap p U ⟨y, hu⟩).hom).mp
      (iso_stalk_map (p ∣_ U) ⟨y, hu⟩)
  have hb := ConcreteCategory.bijective_of_isIso (p.stalkMap y)
  let f := RingEquiv.ofBijective (p.stalkMap y).hom hb
  have hx : Order.coheight (p y) = 1 := by
    have h := ringKrullDim_eq_of_ringEquiv f
    rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at h
    exact (WithBot.coe_eq_coe.mp h).trans hy
  refine ⟨hx, hb.surjective, ?_⟩
  have : Ring.KrullDimLE 1 (X.presheaf.stalk (p y)) := krullDimLE_of_coheight_le hx.le
  have : Ring.KrullDimLE 1 (M.presheaf.stalk y) := krullDimLE_of_coheight_le hy.le
  have h (b : X.presheaf.stalk (p y)) :
      M.ordHom y hy (e (algebraMap (X.presheaf.stalk (p y)) X.functionField b)) =
        X.ordHom (p y) hx (algebraMap (X.presheaf.stalk (p y)) X.functionField b) := by
    rw [he y b]
    exact iso_stalk_order (K := X.functionField) (L := M.functionField) f b
  intro a _
  obtain ⟨b, c, _, rfl⟩ := IsFractionRing.div_surjective (X.presheaf.stalk (p y)) a
  rw [Scheme.ord_eq_ordHom_of_coheight_eq_one hy, Scheme.ord_eq_ordHom_of_coheight_eq_one hx,
    map_div₀, map_div₀, map_div₀, h b, h c]

end MMPCheck.Projective
end
