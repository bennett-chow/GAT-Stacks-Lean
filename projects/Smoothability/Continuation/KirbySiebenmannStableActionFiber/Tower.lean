import Continuation.KirbySiebenmannStableBarPair.Tower
import Continuation.KirbySiebenmannActionGroupoid.Stabilization
import Continuation.KirbySiebenmannBarFiberFibration.Fibration

/-! Factor the original stable bar inclusion using the genuine finite action-bar stabilizations. -/
noncomputable section
open CategoryTheory Limits
namespace Smoothability.TopologicalHomeomorphismFamily
variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The genuine action bars under the original product-with-a-fixed-real-axis maps. -/
def actionBarTower : ℕ ⥤ SSet :=
  Functor.ofSequence (X := fun n => topPLActionBar (realAxisModel F n))
    fun n => actionBarStabilization (realAxisModel F n) ℝ

private theorem actionBarTower_succ (k : ℕ) :
    (actionBarTower F).map (homOfLE (k.le_add_right 1)) =
      actionBarStabilization (realAxisModel F k) ℝ :=
  Functor.ofSequence_map_homOfLE_succ (X := fun n => topPLActionBar (realAxisModel F n))
    (fun n => actionBarStabilization (realAxisModel F n) ℝ) k

def actionBarTowerProjection : actionBarTower F ⟶ topBarTower F :=
  NatTrans.ofSequence (fun k => actionBarProjection (realAxisModel F k)) fun k => by
    rw [actionBarTower_succ, topBarTower_succ]
    exact actionBarStabilization_projection _ _

def plToActionTower : plBarTower F ⟶ actionBarTower F :=
  NatTrans.ofSequence (fun k => plBarToActionBar (realAxisModel F k)) fun k => by
    rw [plBarTower_succ, actionBarTower_succ]
    exact (plBarToActionBar_stabilization _ _).symm

def cosetToActionTower : topPLCosetTower F ⟶ actionBarTower F :=
  NatTrans.ofSequence (fun k => cosetToActionBar (realAxisModel F k)) fun k => by
    rw [topPLCosetTower_succ, actionBarTower_succ]
    exact (actionBarStabilization_on_cosets _ _).symm

abbrev stableActionBar := colimit (actionBarTower F)

def stableActionBarProjection : stableActionBar F ⟶ stableTopBar F :=
  colimMap (actionBarTowerProjection F)

def stablePLToActionBar : stablePLBar F ⟶ stableActionBar F := colimMap (plToActionTower F)

def stableCosetToActionBar : stableTopPLCosetSSet F ⟶ stableActionBar F :=
  colimMap (cosetToActionTower F)

/-- The original stable PL-to-TOP bar map factors through the stable action bar. -/
theorem stablePLToActionBar_projection :
    stablePLToActionBar F ≫ stableActionBarProjection F = stableBarInclusion F := by
  apply colimit.hom_ext
  intro k
  change colimit.ι (plBarTower F) k ≫ colimMap (plToActionTower F) ≫
    colimMap (actionBarTowerProjection F) = colimit.ι _ _ ≫ colimMap (barTowerInclusion F)
  rw [← Category.assoc, ι_colimMap, Category.assoc, ι_colimMap, ← Category.assoc, ι_colimMap]
  exact congrArg (· ≫ colimit.ι (topBarTower F) k) (plBarToActionBar_projection (realAxisModel F k))

end Smoothability.TopologicalHomeomorphismFamily
