import IndexTheory.SpinCIndex.FiniteCoverPatching
import Mathlib.Data.Fintype.EquivFin

/-! A fixed enumeration of a supplied finite cover, with empty unused sets.
No distinguished element of the center type or nonempty cover is selected.
The same index function can be used for every coefficient and chirality. -/

noncomputable section
open Set

namespace IndexTheory.SpinCIndex.ProFiniteCoverEnumerationConsumer

variable {X α : Type*}

/-- Enumerate only actual members of the supplied finite set. Unused natural
indices return `none`, including every index when the finite set is empty. -/
def finiteCoverIndex (centers : Finset α) (n : ℕ) : Option centers := by
  classical
  exact if hn : n < centers.card then some (centers.equivFin.symm ⟨n, hn⟩) else none

/-- Retain the original sets at actual indices and use the empty set elsewhere. -/
def finiteCoverSet (centers : Finset α) (K : α → Set X) (n : ℕ) : Set X :=
  match finiteCoverIndex centers n with
  | some c => K c
  | none => ∅

/-- Enumeration preserves the supplied cover, without any nonempty premise. -/
theorem finiteCoverSet_covers (centers : Finset α) (K : α → Set X)
    (hcover : ∀ x, ∃ c ∈ centers, x ∈ K c) :
    ∀ x, ∃ n, x ∈ finiteCoverSet centers K n := by
  classical
  intro x
  obtain ⟨c, hc, hx⟩ := hcover x
  let j := centers.equivFin ⟨c, hc⟩
  refine ⟨j.val, ?_⟩
  have hj : finiteCoverIndex centers j.val = some ⟨c, hc⟩ := by
    simp only [finiteCoverIndex, j.isLt, dite_true]
    exact congrArg some (centers.equivFin.symm_apply_apply ⟨c, hc⟩)
  simpa only [finiteCoverSet, hj] using hx

/-- Compactness survives enumeration; unused indices contribute empty sets. -/
theorem finiteCoverSet_isCompact [TopologicalSpace X]
    (centers : Finset α) (K : α → Set X)
    (hK : ∀ c ∈ centers, IsCompact (K c)) (n : ℕ) :
    IsCompact (finiteCoverSet centers K n) := by
  cases h : finiteCoverIndex centers n with
  | none => simpa only [finiteCoverSet, h] using isCompact_empty (X := X)
  | some c => simpa only [finiteCoverSet, h] using hK c c.property

#check @finiteCoverIndex
#print finiteCoverIndex
#print axioms finiteCoverIndex
#check @finiteCoverSet
#print finiteCoverSet
#print axioms finiteCoverSet
#check @finiteCoverSet_covers
#print axioms finiteCoverSet_covers
#check @finiteCoverSet_isCompact
#print axioms finiteCoverSet_isCompact

end IndexTheory.SpinCIndex.ProFiniteCoverEnumerationConsumer
