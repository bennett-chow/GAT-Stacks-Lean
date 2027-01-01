/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.TorusInvolution
public import Smoothability.Topology.OpenMapDescent

/-! # The actual torus quotient and its complement of sixteen singular orbits -/

public section
noncomputable section

open Set Topology

namespace Smoothability.Kummer

theorem torus_orbitRel_iff (z w : Torus) :
    MulAction.orbitRel ℤˣ Torus z w ↔ z = w ∨ z = -w := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨u, hu⟩
    rw [Units.smul_def] at hu
    rcases Int.isUnit_iff.mp u.isUnit with h | h
    · exact Or.inl (by simpa only [h, one_smul] using hu.symm)
    · exact Or.inr (by simpa only [h, neg_one_smul] using hu.symm)
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul _ _⟩
    · refine ⟨-1, ?_⟩
      change (-1 : ℤ) • w = -w
      exact neg_one_smul ℤ w

/-- The original orbit projection of the sign involution. -/
@[expose] def torusQuotientMk : C(Torus, TorusQuotient) :=
  ⟨Quotient.mk _, continuous_quotient_mk'⟩

theorem torusQuotientMk_eq_iff (x y : Torus) :
    torusQuotientMk x = torusQuotientMk y ↔ x = y ∨ x = -y :=
  Quotient.eq.trans (torus_orbitRel_iff x y)

/-- Each actual fixed point gives its singular orbit in the full quotient. -/
@[expose] def torusSingularPoint (i : TorusFixedIndex) : TorusQuotient :=
  torusQuotientMk (torusFixedPoint i)

theorem torusSingularPoint_injective : Function.Injective torusSingularPoint := by
  intro i j h
  apply torusFixedPoint_injective
  rcases (torusQuotientMk_eq_iff _ _).mp h with h | h
  · exact h
  · exact h.trans (torusFixedPoint_fixed j)

/-- Inclusion of the free orbit space in the full orbit space. -/
@[expose] def freeTorusQuotientInclusion : C(FreeTorusQuotient, TorusQuotient) where
  toFun := Quotient.lift (fun x : FreeTorus => torusQuotientMk x.1) (by
    intro x y h
    obtain ⟨u, hu⟩ := h
    exact Quotient.sound ⟨u, congrArg Subtype.val hu⟩)
  continuous_toFun := (torusQuotientMk.continuous.comp continuous_subtype_val).quotient_lift _

@[simp]
theorem freeTorusQuotientInclusion_mk (x : FreeTorus) :
    freeTorusQuotientInclusion (Quotient.mk _ x) = torusQuotientMk x.1 := rfl

theorem freeTorusQuotientInclusion_injective :
    Function.Injective freeTorusQuotientInclusion := by
  intro a b
  induction a using Quotient.inductionOn with
  | h x =>
    induction b using Quotient.inductionOn with
    | h y =>
      intro h
      obtain ⟨u, hu⟩ := Quotient.exact h
      exact Quotient.sound ⟨u, Subtype.ext hu⟩

theorem isOpenEmbedding_freeTorusQuotientInclusion :
    IsOpenEmbedding freeTorusQuotientInclusion := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    freeTorusQuotientInclusion.continuous freeTorusQuotientInclusion_injective
  apply isOpenMap_of_continuous_surjective_comp
    (p := Quotient.mk (MulAction.orbitRel ℤˣ FreeTorus))
    continuous_quotient_mk' Quotient.mk_surjective
  change IsOpenMap (torusQuotientMk ∘ (Subtype.val : FreeTorus → Torus))
  exact (MulAction.isOpenQuotientMap_quotientMk (Γ := ℤˣ) (T := Torus)).isOpenMap.comp
    (TauCeti.isOpen_freeLocus ℤˣ Torus).isOpenMap_subtype_val

/-- The regular quotient is precisely the complement of the sixteen actual
singular orbits. This identifies the topological and smooth regular models. -/
theorem range_freeTorusQuotientInclusion :
    range freeTorusQuotientInclusion = (range torusSingularPoint)ᶜ := by
  ext q
  constructor
  · rintro ⟨a, rfl⟩
    induction a using Quotient.inductionOn with
    | h x =>
      rintro ⟨i, hi⟩
      apply (mem_freeTorus_iff x.1).mp x.property
      rcases (torusQuotientMk_eq_iff _ _).mp hi with h | h
      · simpa only [h] using torusFixedPoint_fixed i
      · simpa only [h, neg_neg] using (torusFixedPoint_fixed i).symm
  · intro hq
    induction q using Quotient.inductionOn with
    | h x =>
      have hx : -x ≠ x := by
        intro he
        obtain ⟨i, hi⟩ := exists_torusFixedPoint x he
        exact hq ⟨i, congrArg torusQuotientMk hi⟩
      exact ⟨Quotient.mk _ ⟨x, (mem_freeTorus_iff x).mpr hx⟩, rfl⟩

/-- The free quotient has exactly the subspace topology inherited from the
complement of the singular orbits in the full torus quotient. -/
@[expose] def freeTorusQuotientHomeomorph :
    FreeTorusQuotient ≃ₜ ↥((range torusSingularPoint)ᶜ) :=
  isOpenEmbedding_freeTorusQuotientInclusion.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr range_freeTorusQuotientInclusion)

theorem freeTorusQuotientInclusion_not_singular (x : FreeTorusQuotient) :
    freeTorusQuotientInclusion x ∉ range torusSingularPoint := by
  change freeTorusQuotientInclusion x ∈ (range torusSingularPoint)ᶜ
  rw [← range_freeTorusQuotientInclusion]
  exact mem_range_self x

end Smoothability.Kummer
