import IndexTheory.Index.ActualExteriorChart4
import IndexTheory.Index.SmoothDPlus4
import IndexTheory.Index.SpinManifoldDiracSquare4
import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualExteriorOneChart4
open ActualExteriorChart4
open Bundle DifferentialGeometry DifferentialForm Filter Set
open Spin4
open scoped Manifold ContDiff Topology
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]


/-- In native coordinate directions the actual exterior derivative is exactly
antisymmetrization of the genuine chart derivatives. The metric moving-frame
connection terms have not been dropped: this theorem uses the commuting native
coordinate vectors, transported by the actual tangent trivialization. -/
theorem exteriorDerivative_one_chart [I.Boundaryless]
    (a : M) (γ : DifferentialForm I M 1) (x : M)
    (hx : x ∈ (extChartAt I a).source) (U V : R4) :
    exteriorDerivative γ x
      ![(trivializationAt R4 (TangentSpace I) a).symmL ℝ x U,
        (trivializationAt R4 (TangentSpace I) a).symmL ℝ x V] =
    fderiv ℝ (fun z => coordinateForm a γ z ![V]) (extChartAt I a x) U -
    fderiv ℝ (fun z => coordinateForm a γ z ![U]) (extChartAt I a x) V := by
  have he := exteriorDerivative_chart_apply a γ x hx ![U,V]
  have hd := extDeriv_apply
    (coordinateForm_differentiable a γ _ ((extChartAt I a).map_source hx)) ![U,V]
  have hremove : (1 : Fin 2).removeNth ![U,V] = ![U] := by
    funext j; fin_cases j; rfl
  have hvec : (fun j : Fin 2 =>
      (trivializationAt R4 (TangentSpace I) a).symmL ℝ x (![U,V] j)) =
      ![(trivializationAt R4 (TangentSpace I) a).symmL ℝ x U,
        (trivializationAt R4 (TangentSpace I) a).symmL ℝ x V] := by
    funext j; fin_cases j <;> rfl
  simpa [Fin.sum_univ_two,hvec,hremove,Fin.removeNth,sub_eq_add_neg] using he.trans hd


end IndexTheory.Index.ActualExteriorOneChart4
#print axioms IndexTheory.Index.ActualExteriorOneChart4.exteriorDerivative_one_chart
#lint- only unusedArguments simpNF synTaut
