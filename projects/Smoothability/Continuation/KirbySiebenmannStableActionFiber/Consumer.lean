import Continuation.KirbySiebenmannStableActionFiber.All
import IndexTheory.Donaldson.Model4

/-! The stable four-model cosets identify with the actual strict and mapping-path fibers. -/
noncomputable section
open CategoryTheory SSet Smoothability.SimplicialPathFiber
open Smoothability.TopologicalHomeomorphismFamily IndexTheory.Donaldson

example :
    let p := stableActionBarProjection Model4
    let b := stableTopBarBaseVertex Model4
    ∃ (e : stableTopPLCosetSSet Model4 ≅ strictFiber p b)
      (r : mappingPathFiber p b ⟶ strictFiber p b),
      e.hom ≫ Limits.equalizer.ι _ _ = stableCosetToActionBar Model4 ∧
      Nonempty (SSet.Homotopy (𝟙 _) (strictToPath p b ≫ r)) ∧
      Nonempty (SSet.Homotopy (𝟙 _) (r ≫ strictToPath p b)) := by
  obtain ⟨r, hr, hl⟩ := stableAction_strictToPath_homotopyEquivalence Model4
  exact ⟨stableActionCosetStrictFiberIso Model4, r, stableActionCosetStrictFiberIso_hom_ι Model4,
    hr, hl⟩
