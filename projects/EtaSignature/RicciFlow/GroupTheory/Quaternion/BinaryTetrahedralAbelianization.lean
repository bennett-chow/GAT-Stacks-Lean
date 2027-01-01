/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.BinaryTetrahedralCharacter
import RicciFlow.GroupTheory.Quotient.Abelianization

/-! # Abelianization of the actual tetrahedral quaternion model -/

namespace BinaryTetrahedral

open scoped commutatorElement

private def enumerated (i : Fin 24) : Group := ⟨unit i, ⟨i, rfl⟩⟩

private def commutatorWitness (i : Fin 24) : Fin 24 × Fin 24 :=
  (#[
    ⟨0, 0⟩, ⟨2, 4⟩, ⟨4, 13⟩, ⟨4, 8⟩, ⟨2, 10⟩, ⟨2, 9⟩,
    ⟨2, 11⟩, ⟨2, 8⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩,
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩,
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩] : Array (Fin 24 × Fin 24))[i.val]'(by simp)

private theorem witness_eq : ∀ i : Fin 24, cubicCharacter (enumerated i) = 1 →
    ⁅enumerated (commutatorWitness i).1, enumerated (commutatorWitness i).2⁆ =
      enumerated i := by
  decide +kernel

/-- The kernel elements are exactly the single commutators in the actual model. -/
theorem exists_commutator_iff (g : Group) :
    (∃ a b : Group, ⁅a, b⁆ = g) ↔ cubicCharacter g = 1 := by
  constructor
  · rintro ⟨a, b, rfl⟩
    simp [commutatorElement_def]
  · intro hg
    obtain ⟨i, hi⟩ := g.property
    have hgi : enumerated i = g := Subtype.ext hi
    refine ⟨enumerated (commutatorWitness i).1, enumerated (commutatorWitness i).2, ?_⟩
    rw [witness_eq i (hgi.symm ▸ hg), hgi]

/-- The given canonical character has exactly the commutator kernel. -/
theorem commutator_eq_ker : commutator Group = cubicCharacter.ker := by
  apply le_antisymm (Abelianization.commutator_subset_ker cubicCharacter)
  intro g hg
  obtain ⟨a, b, rfl⟩ := (exists_commutator_iff g).mpr hg
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- The actual abelianization, with its fixed character normalization. -/
noncomputable def abelianizationEquiv :
    Abelianization Group ≃* Multiplicative (ZMod 3) :=
  QuotientGroup.liftEquiv _ cubicCharacter_surjective commutator_eq_ker

/-- The abelianization equivalence sends the canonical class to the given character. -/
@[simp] theorem abelianizationEquiv_of (g : Group) :
    abelianizationEquiv (Abelianization.of g) = cubicCharacter g := rfl

/-- Every character into any commutative group factors uniquely through the
actual normalized quotient character, including characters with proper image. -/
theorem existsUnique_character_factor {A : Type*} [CommGroup A] (f : Group →* A) :
    ∃! ψ : Multiplicative (ZMod 3) →* A, ψ.comp cubicCharacter = f :=
  MonoidHom.existsUnique_factor_of_ker_eq_commutator cubicCharacter cubicCharacter_surjective
    commutator_eq_ker.symm f

end BinaryTetrahedral
