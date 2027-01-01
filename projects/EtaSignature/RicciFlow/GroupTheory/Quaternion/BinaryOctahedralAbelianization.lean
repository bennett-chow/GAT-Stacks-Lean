/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.BinaryOctahedralParity
import RicciFlow.GroupTheory.Quotient.Abelianization

/-! # Abelianization of the actual octahedral quaternion model -/

namespace BinaryOctahedral

open scoped commutatorElement

private def enumerated (i : Fin 48) : Group := ⟨unit i, ⟨i, rfl⟩⟩

private def commutatorWitness (i : Fin 48) : Fin 48 × Fin 48 :=
  (#[
    ⟨0, 0⟩, ⟨2, 4⟩, ⟨4, 13⟩, ⟨4, 8⟩, ⟨2, 10⟩, ⟨2, 9⟩,
    ⟨2, 11⟩, ⟨2, 8⟩, ⟨9, 25⟩, ⟨8, 29⟩, ⟨8, 25⟩, ⟨9, 28⟩,
    ⟨8, 24⟩, ⟨9, 24⟩, ⟨10, 24⟩, ⟨11, 24⟩, ⟨8, 37⟩, ⟨9, 37⟩,
    ⟨10, 36⟩, ⟨11, 36⟩, ⟨12, 36⟩, ⟨13, 36⟩, ⟨14, 37⟩, ⟨15, 37⟩,
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩,
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩,
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩,
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩] : Array (Fin 48 × Fin 48))[i.val]'(by simp)

private theorem witness_eq : ∀ i : Fin 48, parity (enumerated i) = 1 →
    ⁅enumerated (commutatorWitness i).1, enumerated (commutatorWitness i).2⁆ =
      enumerated i := by
  decide +kernel

/-- The kernel elements are exactly the single commutators in the actual model. -/
theorem exists_commutator_iff (g : Group) :
    (∃ a b : Group, ⁅a, b⁆ = g) ↔ parity g = 1 := by
  constructor
  · rintro ⟨a, b, rfl⟩
    simp [commutatorElement_def]
  · intro hg
    obtain ⟨i, hi⟩ := g.property
    have hgi : enumerated i = g := Subtype.ext hi
    refine ⟨enumerated (commutatorWitness i).1, enumerated (commutatorWitness i).2, ?_⟩
    rw [witness_eq i (hgi.symm ▸ hg), hgi]

/-- The given canonical character has exactly the commutator kernel. -/
theorem commutator_eq_ker : commutator Group = parity.ker := by
  apply le_antisymm (Abelianization.commutator_subset_ker parity)
  intro g hg
  obtain ⟨a, b, rfl⟩ := (exists_commutator_iff g).mpr hg
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- The actual abelianization, with its fixed character normalization. -/
noncomputable def abelianizationEquiv :
    Abelianization Group ≃* Multiplicative (ZMod 2) :=
  QuotientGroup.liftEquiv _ parity_surjective commutator_eq_ker

/-- The abelianization equivalence sends the canonical class to the given character. -/
@[simp] theorem abelianizationEquiv_of (g : Group) :
    abelianizationEquiv (Abelianization.of g) = parity g := rfl

/-- Every character into any commutative group factors uniquely through the
actual normalized quotient character, including characters with proper image. -/
theorem existsUnique_character_factor {A : Type*} [CommGroup A] (f : Group →* A) :
    ∃! ψ : Multiplicative (ZMod 2) →* A, ψ.comp parity = f :=
  MonoidHom.existsUnique_factor_of_ker_eq_commutator parity parity_surjective
    commutator_eq_ker.symm f

end BinaryOctahedral
