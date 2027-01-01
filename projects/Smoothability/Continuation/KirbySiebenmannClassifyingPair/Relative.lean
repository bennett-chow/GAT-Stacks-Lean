import Continuation.KirbySiebenmannClassifyingPair.Inclusion
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Smoothability.Topology.SupportedIntersection
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

/-! Degree-four relative singular classes for the realized PL-to-TOP diagonal bar map. -/
noncomputable section
open CategoryTheory Set
namespace Smoothability.TopologicalHomeomorphismFamily
variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "k" => ZMod 2
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)

/-- The relative pair uses the image of geometric realization of the original PL inclusion. -/
def barReductionPair : TopPair.{0} :=
  TopPair.ofSubset (X := SSet.toTop.obj (topBar F)) (range (SSet.toTop.map (plBarInclusion F)))

/-- The original realized map factors continuously through its image in this pair. -/
def realizedPLToImage : SSet.toTop.obj (plBar F) ⟶ (barReductionPair F).snd :=
  TopCat.ofHom ⟨fun x => ⟨(SSet.toTop.map (plBarInclusion F)) x, ⟨x, rfl⟩⟩,
    (SSet.toTop.map (plBarInclusion F)).hom.continuous.subtype_mk _⟩

theorem realizedPLToImage_comp :
    realizedPLToImage F ≫ (barReductionPair F).map = SSet.toTop.map (plBarInclusion F) := by
  ext x
  rfl

/-- The absolute image of every relative degree-four class vanishes after pullback
by an actual map homotopic to a PL lift followed by the realized inclusion. -/
theorem bar_relative_four_pullback_eq_zero_of_lift
    {X : TopCat.{0}} (g : X ⟶ SSet.toTop.obj (topBar F))
    (l : X ⟶ SSet.toTop.obj (plBar F))
    (H : TopCat.Homotopy g (l ≫ SSet.toTop.map (plBarInclusion F)))
    (a : (barReductionPair F).singularCohomology R₂ k R₂ 4) :
    TopCat.singularCohomologyMap g 4
      ((barReductionPair F).singularCohomologyπ R₂ k R₂ 4 a) = 0 := by
  rw [H.congr_singularCohomologyMap R₂ k R₂ 4]
  exact relativeCohomology_absolute_pullback_zero k (barReductionPair F) 4
    (l ≫ realizedPLToImage F) (l ≫ SSet.toTop.map (plBarInclusion F))
    (by rw [Category.assoc, realizedPLToImage_comp]) a

end Smoothability.TopologicalHomeomorphismFamily
