/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.BinaryIcosahedral
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.IsPerfect

/-! # Perfectness of the actual binary icosahedral quaternion model -/

namespace BinaryIcosahedral

open scoped commutatorElement

private def enumerated (i : Fin 120) : Group := ⟨unit i, ⟨i, rfl⟩⟩

private def commutatorWitness (i : Fin 120) : Fin 120 × Fin 120 :=
  (#[
    ⟨45, 58⟩, ⟨41, 46⟩, ⟨42, 47⟩, ⟨34, 48⟩, ⟨33, 46⟩, ⟨38, 45⟩,
    ⟨37, 45⟩, ⟨40, 45⟩, ⟨39, 45⟩, ⟨44, 46⟩, ⟨43, 48⟩, ⟨35, 47⟩,
    ⟨36, 46⟩, ⟨32, 49⟩, ⟨31, 48⟩, ⟨30, 47⟩, ⟨29, 46⟩, ⟨28, 56⟩,
    ⟨27, 54⟩, ⟨26, 51⟩, ⟨25, 50⟩, ⟨24, 45⟩, ⟨23, 45⟩, ⟨22, 45⟩,
    ⟨21, 45⟩, ⟨20, 50⟩, ⟨19, 51⟩, ⟨18, 54⟩, ⟨17, 56⟩, ⟨16, 46⟩,
    ⟨15, 47⟩, ⟨14, 48⟩, ⟨13, 49⟩, ⟨23, 35⟩, ⟨21, 36⟩, ⟨20, 34⟩,
    ⟨19, 33⟩, ⟨16, 35⟩, ⟨15, 33⟩, ⟨14, 34⟩, ⟨13, 36⟩, ⟨14, 37⟩,
    ⟨13, 41⟩, ⟨15, 37⟩, ⟨13, 34⟩, ⟨29, 13⟩, ⟨21, 13⟩, ⟨22, 14⟩,
    ⟨23, 15⟩, ⟨24, 16⟩, ⟨19, 13⟩, ⟨20, 14⟩, ⟨19, 15⟩, ⟨20, 16⟩,
    ⟨17, 13⟩, ⟨17, 14⟩, ⟨18, 15⟩, ⟨18, 16⟩, ⟨15, 13⟩, ⟨14, 13⟩,
    ⟨13, 14⟩, ⟨13, 15⟩, ⟨16, 18⟩, ⟨15, 18⟩, ⟨14, 17⟩, ⟨13, 17⟩,
    ⟨16, 20⟩, ⟨15, 19⟩, ⟨14, 20⟩, ⟨13, 19⟩, ⟨16, 24⟩, ⟨15, 23⟩,
    ⟨14, 22⟩, ⟨13, 21⟩, ⟨13, 29⟩, ⟨4, 46⟩, ⟨3, 48⟩, ⟨11, 47⟩,
    ⟨12, 46⟩, ⟨6, 45⟩, ⟨5, 45⟩, ⟨8, 45⟩, ⟨7, 45⟩, ⟨1, 46⟩,
    ⟨2, 47⟩, ⟨10, 48⟩, ⟨9, 46⟩, ⟨4, 19⟩, ⟨4, 16⟩, ⟨3, 13⟩,
    ⟨3, 20⟩, ⟨3, 14⟩, ⟨4, 15⟩, ⟨1, 15⟩, ⟨2, 14⟩, ⟨4, 20⟩,
    ⟨4, 28⟩, ⟨3, 27⟩, ⟨3, 19⟩, ⟨6, 24⟩, ⟨5, 17⟩, ⟨1, 20⟩,
    ⟨1, 21⟩, ⟨1, 13⟩, ⟨2, 22⟩, ⟨1, 23⟩, ⟨2, 16⟩, ⟨3, 6⟩,
    ⟨3, 1⟩, ⟨1, 7⟩, ⟨1, 6⟩, ⟨1, 4⟩, ⟨2, 1⟩, ⟨1, 2⟩,
    ⟨2, 3⟩, ⟨5, 3⟩, ⟨7, 1⟩, ⟨1, 3⟩, ⟨2, 4⟩, ⟨0, 0⟩] : Array (Fin 120 × Fin 120))[i.val]'(by simp)

private theorem witness_eq : ∀ i : Fin 120,
    ⁅enumerated (commutatorWitness i).1, enumerated (commutatorWitness i).2⁆ =
      enumerated i := by
  decide +kernel

/-- Every actual icosian group element is a single commutator. -/
theorem exists_commutator (g : Group) : ∃ a b : Group, ⁅a, b⁆ = g := by
  obtain ⟨i, hi⟩ := g.property
  refine ⟨enumerated (commutatorWitness i).1, enumerated (commutatorWitness i).2, ?_⟩
  exact (witness_eq i).trans (Subtype.ext hi)

/-- The actual binary icosahedral group is perfect. -/
instance isPerfect : _root_.Group.IsPerfect Group where
  commutator_eq_top := by
    apply top_unique
    intro g _
    obtain ⟨a, b, rfl⟩ := exists_commutator g
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- Every homomorphism from this model into a commutative group is trivial. -/
theorem character_eq_one {A : Type*} [CommGroup A] (f : Group →* A) : f = 1 := by
  ext g
  obtain ⟨a, b, rfl⟩ := exists_commutator g
  simp [commutatorElement_def]

end BinaryIcosahedral
