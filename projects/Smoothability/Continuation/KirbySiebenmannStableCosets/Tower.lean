import Continuation.KirbySiebenmannCosets.Reflection
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-! The genuine sequential colimit formed by adjoining one fixed real coordinate at each step. -/
noncomputable section
open CategoryTheory Limits
open scoped Simplicial
namespace Smoothability.TopologicalHomeomorphismFamily

/-- The model after adding n real axes, using the same ordered products as the original
finite stabilization. In particular stage zero may be the original four-dimensional model. -/
def realAxisModel (F : Type) : ℕ → Type
  | 0 => F
  | n + 1 => realAxisModel F n × ℝ

variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]

instance realAxisModelNormedAddCommGroup (n : ℕ) : NormedAddCommGroup (realAxisModel F n) := by
  induction n with
  | zero => exact inferInstanceAs (NormedAddCommGroup F)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (NormedAddCommGroup (realAxisModel F n × ℝ))

instance realAxisModelNormedSpace (n : ℕ) : NormedSpace ℝ (realAxisModel F n) := by
  induction n with
  | zero => exact inferInstanceAs (NormedSpace ℝ F)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (NormedSpace ℝ (realAxisModel F n × ℝ))

/-- The diagram of original TOP simplicial sets and literal real-axis stabilizations. -/
def topFamilyTower : ℕ ⥤ SSet :=
  Functor.ofSequence (X := fun n => simplicialSet (realAxisModel F n)) fun n =>
    Functor.whiskerRight (simplicialStabilization (realAxisModel F n) ℝ) (forget GrpCat)

/-- The corresponding diagram of genuine left-coset simplicial sets. -/
def topPLCosetTower : ℕ ⥤ SSet :=
  Functor.ofSequence (X := fun n => topPLCosetSSet (realAxisModel F n)) fun n =>
    topPLCosetStabilization (realAxisModel F n) ℝ

omit [NormedSpace ℝ F] in
/-- The successor arrow stabilizes the original whole-fiber topological family. -/
theorem topFamilyTower_succ (k : ℕ) :
    (topFamilyTower F).map (homOfLE (k.le_add_right 1)) =
      Functor.whiskerRight (simplicialStabilization (realAxisModel F k) ℝ) (forget GrpCat) :=
  Functor.ofSequence_map_homOfLE_succ (X := fun n => simplicialSet (realAxisModel F n))
    (fun n => Functor.whiskerRight (simplicialStabilization (realAxisModel F n) ℝ)
      (forget GrpCat)) k

/-- The successor arrow of the actual coset tower fixes precisely the new real axis. -/
theorem topPLCosetTower_succ (k : ℕ) :
    (topPLCosetTower F).map (homOfLE (k.le_add_right 1)) =
      topPLCosetStabilization (realAxisModel F k) ℝ :=
  Functor.ofSequence_map_homOfLE_succ (X := fun n => topPLCosetSSet (realAxisModel F n))
    (fun n => topPLCosetStabilization (realAxisModel F n) ℝ) k

/-- Projection from the original TOP simplex to its own PL coset commutes with every
arrow in the sequence. -/
def topPLTowerProjection : topFamilyTower F ⟶ topPLCosetTower F :=
  NatTrans.ofSequence (fun n => topPLProjection (realAxisModel F n)) fun n => by
    rw [topFamilyTower_succ F n, topPLCosetTower_succ F n]
    exact (topPLCosetStabilization_projection (realAxisModel F n) ℝ).symm

/-- The stabilized original topological family simplicial set. -/
def stableTopFamilySSet : SSet := colimit (topFamilyTower F)

/-- The sequentially stabilized simplicial set of actual left cosets. -/
def stableTopPLCosetSSet : SSet := colimit (topPLCosetTower F)

/-- The stable projection is induced by the projections of these same original families. -/
def stableTopPLProjection : stableTopFamilySSet F ⟶ stableTopPLCosetSSet F :=
  colimMap (topPLTowerProjection F)

/-- On every stage the stable projection takes the original representative to its own
finite-stage coset, followed by its canonical colimit inclusion. -/
theorem stableTopPLProjection_stage (n : ℕ) :
    colimit.ι (topFamilyTower F) n ≫ stableTopPLProjection F =
      topPLProjection (realAxisModel F n) ≫ colimit.ι (topPLCosetTower F) n :=
  ι_colimMap (topPLTowerProjection F) n

end Smoothability.TopologicalHomeomorphismFamily
