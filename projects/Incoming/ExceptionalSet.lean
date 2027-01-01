/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted construction of the exceptional set and its components.
-/
import TransverseResolution

/-! # The full exceptional set of the given map

Index components by their generic points as a subspace of the scheme.
The index type may be empty. No list of divisors is chosen.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Set TopologicalSpace
namespace MMPCheck.Projective

variable {M X : Scheme.{0}}

/-- The complement of the inverse image of the largest isomorphism open. -/
def exceptionalSet (p : M ⟶ X) : Set M :=
  {x | ¬ ∃ U : X.Opens, p x ∈ U ∧ IsIso (p ∣_ U)}

/-- Being over an isomorphism open is open on the source. -/
theorem exceptional_set_closed (p : M ⟶ X) : IsClosed (exceptionalSet p) := by
  apply isOpen_compl_iff.mp
  refine isOpen_iff_forall_mem_open.mpr ?_
  intro x hx
  obtain ⟨U, hu, hi⟩ := not_not.mp hx
  refine ⟨p ⁻¹' (U : Set X), ?_, U.isOpen.preimage p.continuous, hu⟩
  exact fun y hy hn => hn ⟨U, hy, hi⟩

/-- One index for each irreducible component of the exceptional set. -/
abbrev ExceptionalIndex (p : M ⟶ X) := ↥(genericPoints (exceptionalSet p))

/-- The same generic point in the ambient scheme. -/
def exceptionalPrime (p : M ⟶ X) (i : ExceptionalIndex p) : M := i.val.val

/-- On a Noetherian scheme the exceptional set has finitely many components. -/
theorem exceptional_finite [IsLocallyNoetherian M] [CompactSpace M] (p : M ⟶ X) :
    Finite (ExceptionalIndex p) := by
  have : AlgebraicGeometry.IsNoetherian M := AlgebraicGeometry.IsNoetherian.mk
  exact genericPoints.finite NoetherianSpace.finite_irreducibleComponents

/-- Finiteness is deduced from the source before forming the discrepancy sum. -/
abbrev exceptionalFintype [IsLocallyNoetherian M] [CompactSpace M] (p : M ⟶ X) :
    Fintype (ExceptionalIndex p) := by
  have := exceptional_finite p
  exact Fintype.ofFinite _

/-- No component occurs twice. -/
theorem exceptional_injective (p : M ⟶ X) : Function.Injective (exceptionalPrime p) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

/-- Every exceptional point is a specialization of a component generic
point, even when several components meet there. -/
theorem exceptional_iff (p : M ⟶ X) (x : M) :
    x ∈ exceptionalSet p ↔ ∃ i, exceptionalPrime p i ⤳ x := by
  constructor
  · intro hx
    have : QuasiSober (exceptionalSet p) :=
      (exceptional_set_closed p).isClosedEmbedding_subtypeVal.quasiSober
    let y : exceptionalSet p := ⟨x, hx⟩
    let C : irreducibleComponents (exceptionalSet p) :=
      ⟨_, irreducibleComponent_mem_irreducibleComponents y⟩
    refine ⟨genericPoints.ofComponent C, (subtype_specializes_iff _ y).mp ?_⟩
    rw [specializes_iff_mem_closure, (genericPoints.isGenericPoint_ofComponent C).def]
    exact mem_irreducibleComponent
  rintro ⟨i, hi⟩
  exact hi.mem_closed (exceptional_set_closed p) i.val.property

/-- The open in the original coordinates is exactly the complement of
these components. -/
theorem exceptional_support (p : M ⟶ X) (x : M) :
    (∀ i, ¬ exceptionalPrime p i ⤳ x) ↔ ∃ U : X.Opens, p x ∈ U ∧ IsIso (p ∣_ U) := by
  rw [← not_exists, ← exceptional_iff]
  exact not_not

end MMPCheck.Projective
end
