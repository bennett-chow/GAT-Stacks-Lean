import Continuation.KirbySiebenmannMappingPathFiber.All
import IndexTheory.Donaldson.Model4

/-! The original Model4 cosets and the genuine mapping-path fiber of the action projection. -/
noncomputable section
open CategoryTheory SSet Smoothability.SimplicialPathFiber
open Smoothability.TopologicalHomeomorphismFamily
open IndexTheory.Donaldson

example :
    let p := actionBarProjection Model4
    let b := topBarBaseVertex Model4
    ∃ (e : topPLCosetSSet Model4 ≅ strictFiber p b) (r : mappingPathFiber p b ⟶ strictFiber p b),
      e.hom ≫ Limits.equalizer.ι _ _ = cosetToActionBar Model4 ∧
      Nonempty (SSet.Homotopy (𝟙 _) (strictToPath p b ≫ r)) ∧
      Nonempty (SSet.Homotopy (𝟙 _) (r ≫ strictToPath p b)) := by
  obtain ⟨r, hr, hl⟩ := strictToPath_homotopyEquivalence _ (topBarBaseVertex Model4)
    (actionBarProjection_fibration Model4)
  exact ⟨actionCosetStrictFiberIso Model4, r, actionCosetStrictFiberIso_hom_ι Model4, hr, hl⟩
