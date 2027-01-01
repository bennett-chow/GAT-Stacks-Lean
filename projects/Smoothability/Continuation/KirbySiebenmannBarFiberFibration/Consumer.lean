import Continuation.KirbySiebenmannBarFiberFibration.All
import IndexTheory.Donaldson.Model4

/-! A three-dimensional coset-action horn extends above its prescribed TOP bar simplex. -/
noncomputable section
open CategoryTheory SSet HomotopicalAlgebra Smoothability.TopologicalHomeomorphismFamily
open IndexTheory.Donaldson SSet.modelCategoryQuillen
open scoped Simplicial

example (i : Fin 4) (a : (horn 3 i : SSet) ⟶ topPLActionBar Model4) (b : Δ[3] ⟶ topBar Model4)
    (h : a ≫ actionBarProjection Model4 = (horn 3 i).ι ≫ b) :
    ∃ t : Δ[3] ⟶ topPLActionBar Model4, (horn 3 i).ι ≫ t = a ∧
      t ≫ actionBarProjection Model4 = b := by
  have sq : CommSq a (horn 3 i).ι (actionBarProjection Model4) b := ⟨h⟩
  have hp := (SSet.modelCategoryQuillen.fibration_iff _).mp (actionBarProjection_fibration Model4)
  have : sq.HasLift := (hp _ (horn_ι_mem_J _ i)).sq_hasLift sq
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
