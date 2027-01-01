import Continuation.KirbySiebenmannStableCosets.Tower
import Continuation.KirbySiebenmannClassifyingPair.Inclusion

/-! The stable PL and TOP classifying bars of the original fixed-real-axis sequence. -/
noncomputable section
open CategoryTheory Limits
namespace Smoothability.TopologicalHomeomorphismFamily
variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]

def topBarTower : ℕ ⥤ SSet :=
  Functor.ofSequence (X := fun n => topBar (realAxisModel F n))
    fun n => topBarStabilization (realAxisModel F n) ℝ

def plBarTower : ℕ ⥤ SSet :=
  Functor.ofSequence (X := fun n => plBar (realAxisModel F n))
    fun n => plBarStabilization (realAxisModel F n) ℝ

omit [NormedSpace ℝ F] in
theorem topBarTower_succ (k : ℕ) :
    (topBarTower F).map (homOfLE (k.le_add_right 1)) =
      topBarStabilization (realAxisModel F k) ℝ :=
  Functor.ofSequence_map_homOfLE_succ (X := fun n => topBar (realAxisModel F n))
    (fun n => topBarStabilization (realAxisModel F n) ℝ) k

theorem plBarTower_succ (k : ℕ) :
    (plBarTower F).map (homOfLE (k.le_add_right 1)) =
      plBarStabilization (realAxisModel F k) ℝ :=
  Functor.ofSequence_map_homOfLE_succ (X := fun n => plBar (realAxisModel F n))
    (fun n => plBarStabilization (realAxisModel F n) ℝ) k

def barTowerInclusion : plBarTower F ⟶ topBarTower F :=
  NatTrans.ofSequence (fun n => plBarInclusion (realAxisModel F n)) fun n => by
    rw [plBarTower_succ, topBarTower_succ]
    exact plBarStabilization_inclusion _ _

def stableTopBar : SSet := colimit (topBarTower F)

def stablePLBar : SSet := colimit (plBarTower F)

/-- The stable inclusion uses the same finite block inclusion in each degree and stage. -/
def stableBarInclusion : stablePLBar F ⟶ stableTopBar F := colimMap (barTowerInclusion F)

theorem stableBarInclusion_stage (n : ℕ) :
    colimit.ι (plBarTower F) n ≫ stableBarInclusion F =
      plBarInclusion (realAxisModel F n) ≫ colimit.ι (topBarTower F) n :=
  ι_colimMap (barTowerInclusion F) n

end Smoothability.TopologicalHomeomorphismFamily
