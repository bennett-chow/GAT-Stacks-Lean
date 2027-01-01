import Continuation.KirbySiebenmannCosetKan.Descent
import Continuation.KirbySiebenmannStableCosets.Lifting

/-! Kan structures on the actual finite and sequentially stabilized TOP/PL cosets. -/
noncomputable section
open CategoryTheory Limits SSet
open scoped Simplicial
namespace Smoothability.TopologicalHomeomorphismFamily
universe u

/-- Every horn of genuine finite-stage TOP/PL cosets has a filler. -/
theorem topPLCosetSSet_kanComplex (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    KanComplex (topPLCosetSSet F) :=
  HornTransport.kan_target_of_fibration_surjective_vertices
    (topPLProjection F) (topPLProjection_fibration F) (topPLProjection_surjective F ⦋0⦌)

/-- The actual sequential colimit of the fixed-axis stabilized TOP/PL cosets is Kan.
A horn factors through a single finite stage, where the preceding theorem fills it. -/
theorem stableTopPLCosetSSet_kanComplex (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    KanComplex (stableTopPLCosetSSet F) := by
  apply HornTransport.kan_of_horn_extensions
  intro n i f
  let Q := topPLCosetTower F
  obtain ⟨k, a, ha⟩ := IsFinitelyPresentable.exists_hom_of_isColimit (colimit.isColimit Q) f
  have : KanComplex (Q.obj k) := topPLCosetSSet_kanComplex (realAxisModel F k)
  obtain ⟨b, hb⟩ := KanComplex.hornFilling a
  exact ⟨b ≫ colimit.ι Q k, ha.symm.trans ((congrArg (· ≫ colimit.ι Q k) hb).trans
    (Category.assoc _ _ _))⟩

end Smoothability.TopologicalHomeomorphismFamily
