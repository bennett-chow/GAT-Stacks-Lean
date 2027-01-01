import Continuation.KirbySiebenmannCosetKan.All
import IndexTheory.Donaldson.Model4

/-! Extend any prescribed three-dimensional horn of stable original four-model cosets. -/
noncomputable section
open CategoryTheory SSet Smoothability.TopologicalHomeomorphismFamily IndexTheory.Donaldson
open scoped Simplicial

example (i : Fin 4) (h : (horn 3 i : SSet) ⟶ stableTopPLCosetSSet Model4) :
    ∃ f : Δ[3] ⟶ stableTopPLCosetSSet Model4, h = (horn 3 i).ι ≫ f := by
  have : KanComplex (stableTopPLCosetSSet Model4) := stableTopPLCosetSSet_kanComplex Model4
  exact KanComplex.hornFilling h
