import Continuation.KirbySiebenmannOrbitComparisonHomotopy.All
import Continuation.KirbySiebenmannBarFiberFibration.Fibration
import IndexTheory.Donaldson.Model4

/-! The original PL bar inclusion factors as a homotopy equivalence and a Kan fibration. -/
noncomputable section
open CategoryTheory SSet HomotopicalAlgebra Smoothability.TopologicalHomeomorphismFamily
open IndexTheory.Donaldson SSet.modelCategoryQuillen

example : plBarToActionBar Model4 ≫ actionBarProjection Model4 = plBarInclusion Model4 ∧
    Fibration (actionBarProjection Model4) ∧
    ∃ r : topPLActionBar Model4 ⟶ plBar Model4, plBarToActionBar Model4 ≫ r = 𝟙 _ ∧
      Nonempty (SSet.Homotopy (r ≫ plBarToActionBar Model4) (𝟙 _)) :=
  ⟨plBarToActionBar_projection Model4, actionBarProjection_fibration Model4,
    plBarToActionBar_homotopyEquivalence Model4⟩
