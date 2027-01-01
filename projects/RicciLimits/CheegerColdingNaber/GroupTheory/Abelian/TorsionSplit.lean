/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.GroupTheory.Abelian.Pure
import Mathlib.GroupTheory.Torsion

/-!
# Torsion of a pure split exact sequence

The exact-sequence splitting restricts to canonical torsion subgroups. Both the
prescribed inclusion and quotient are retained. An isomorphism between the torsion
of the kernel and quotient then yields a direct double whose first summand is
exactly the kernel of the prescribed quotient on torsion. The manifold duality
and linking-form inputs in the CFSZ application are separate obligations.
-/

namespace AddMonoidHom

variable {K B C : Type*} [AddCommGroup K] [AddCommGroup B] [AddCommGroup C]

/-- A pure short exact sequence with finitely generated quotient splits on torsion,
with the prescribed inclusion and quotient still giving the two factors. -/
theorem exists_torsion_addEquiv_prod_of_exact_of_isPure_range [AddGroup.FG C]
    (i : K →+ B) (f : B →+ C) (hi : Function.Injective i)
    (hf : Function.Surjective f) (h : Function.Exact i f) (hp : i.range.IsPure) :
    ∃ e : AddCommGroup.torsion B ≃+ AddCommGroup.torsion K × AddCommGroup.torsion C,
      (∀ k : AddCommGroup.torsion K,
        e ⟨i k, AddCommGroup.le_comap_torsion i k.property⟩ = (k, 0)) ∧
      ∀ b : AddCommGroup.torsion B, ((e b).2 : C) = f b := by
  obtain ⟨v, hv₁, hv₂⟩ := i.exists_addEquiv_prod_of_exact_of_isPure_range f hi hf h hp
  have ht : AddCommGroup.torsion (K × C) =
      (AddCommGroup.torsion K).prod (AddCommGroup.torsion C) := by
    ext x
    exact IsOfFinAddOrder.prod_iff
  let e := ((v.addSubgroupMap (AddCommGroup.torsion B)).trans
    (AddEquiv.addSubgroupCongr (v.map_torsion.trans ht))).trans
      (AddSubgroup.prodEquiv _ _)
  refine ⟨e, ?_, ?_⟩
  · intro k
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.fst (hv₁ k)
    · exact congrArg Prod.snd (hv₁ k)
  · intro b
    exact hv₂ b


/-- If the kernel and quotient have isomorphic torsion, a pure short exact sequence
has doubled torsion, with the actual quotient kernel as the first summand. -/
theorem exists_torsion_addEquiv_double_of_exact_of_isPure_range [AddGroup.FG C]
    (i : K →+ B) (f : B →+ C) (hi : Function.Injective i)
    (hf : Function.Surjective f) (h : Function.Exact i f) (hp : i.range.IsPure)
    (d : AddCommGroup.torsion K ≃+ AddCommGroup.torsion C) :
    ∃ e : AddCommGroup.torsion B ≃+ AddCommGroup.torsion C × AddCommGroup.torsion C,
      (∀ k : AddCommGroup.torsion K,
        e ⟨i k, AddCommGroup.le_comap_torsion i k.property⟩ = (d k, 0)) ∧
      (∀ b : AddCommGroup.torsion B, ((e b).2 : C) = f b) ∧
      e '' {b : AddCommGroup.torsion B | f b = 0} =
        Set.range (fun a : AddCommGroup.torsion C => (a, 0)) := by
  obtain ⟨v, hv₁, hv₂⟩ := i.exists_torsion_addEquiv_prod_of_exact_of_isPure_range f hi hf h hp
  let e := v.trans (d.prodCongr (AddEquiv.refl (AddCommGroup.torsion C)))
  have he₁ : ∀ k : AddCommGroup.torsion K,
      e ⟨i k, AddCommGroup.le_comap_torsion i k.property⟩ = (d k, 0) := by
    intro k
    change (d.prodCongr (AddEquiv.refl _)) (v _) = _
    rw [hv₁]
    rfl
  have he₂ : ∀ b : AddCommGroup.torsion B, ((e b).2 : C) = f b := hv₂
  refine ⟨e, he₁, he₂, ?_⟩
  ext x
  constructor
  · rintro ⟨b, hb, rfl⟩
    refine ⟨(e b).1, ?_⟩
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact (he₂ b).trans hb |>.symm
  · rintro ⟨a, rfl⟩
    refine ⟨e.symm (a, 0), ?_, e.apply_symm_apply _⟩
    change f (e.symm (a, 0)) = 0
    rw [← he₂, e.apply_symm_apply]
    rfl
end AddMonoidHom
