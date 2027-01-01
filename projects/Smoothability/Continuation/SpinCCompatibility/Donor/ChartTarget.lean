import Continuation.SpinCCompatibility.Donor.SpinorL2Space4
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! Selected donor chart data for the actual H1 graph. -/

noncomputable section
namespace DifferentialGeometry.Analysis.Sobolev.Chart
open Set
open scoped _root_.Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Literal donor Euclidean chart target. -/
def chartTargetEuclid (α : M) :
    Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  toEuclidean '' (extChartAt I α).target

theorem chartTargetEuclid_isOpen [I.Boundaryless] (α : M) :
    IsOpen (chartTargetEuclid (I := I) (M := M) α) := by
  unfold chartTargetEuclid
  exact toEuclidean.toHomeomorph.isOpenMap _ (isOpen_extChartAt_target α)

end DifferentialGeometry.Analysis.Sobolev.Chart
end
