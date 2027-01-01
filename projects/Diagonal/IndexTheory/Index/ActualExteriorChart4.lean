import IndexTheory.Index.ActualExteriorSquarePrimitive4
import IndexTheory.Index.SpinManifoldDiracSquare4
import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualExteriorChart4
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

/-- Actual alternating-form coordinates in a fixed tangent chart. -/
def coordinateForm {k : ℕ} (a : M) (γ : DifferentialForm I M k) :
    R4 → R4 [⋀^Fin k]→L[ℝ] ℝ :=
  fun z => (trivializationAt (R4 [⋀^Fin k]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin k) R4 (TangentSpace I) ℝ
      (Bundle.Trivial M ℝ)) a ⟨(extChartAt I a).symm z,γ ((extChartAt I a).symm z)⟩).2

omit [BoundarylessManifold I M] in
/-- Local differentiability is supplied by the actual smooth form. -/
theorem coordinateForm_differentiable [I.Boundaryless] {k : ℕ}
    (a : M) (γ : DifferentialForm I M k) (z : R4) (hz : z ∈ (extChartAt I a).target) :
    DifferentiableAt ℝ (coordinateForm a γ) z :=
  ((DifferentialForm.localRep_contDiffOn γ a).contDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hz)).differentiableAt (by simp)

/-- The actual derivative on transported tangent vectors is the genuine
Euclidean exterior derivative of the fixed-chart form representation. -/
theorem exteriorDerivative_chart_apply {k : ℕ}
    (a : M) (γ : DifferentialForm I M k) (x : M)
    (hx : x ∈ (extChartAt I a).source) (v : Fin (k+1) → R4) :
    exteriorDerivative γ x
      (fun j => (trivializationAt R4 (TangentSpace I) a).symmL ℝ x (v j)) =
    extDeriv (coordinateForm a γ) (extChartAt I a x) v := by
  change @Eq ℝ _ _
  unfold coordinateForm
  have h := congrArg (fun L : R4 [⋀^Fin (k+1)]→L[ℝ] ℝ => L v)
    (exteriorDerivative_localRepresentation γ hx
      (BoundarylessManifold.isInteriorPoint (I := I) (M := M) (x := x)))
  simpa only [exteriorDerivative_apply,exteriorDerivativeAt,
    continuousAlternatingMap_trivializationAt_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,Function.comp_def] using h

/-- The chart three-form has Cartan's full derivative formula. In particular,
all Lie-bracket corrections remain present for a variable moving frame. -/
theorem exteriorDerivative_three_chart_moving [I.Boundaryless]
    (a : M) (γ : DifferentialForm I M 3) (x : M)
    (hx : x ∈ (extChartAt I a).source)
    (V : Fin 4 → R4 → R4)
    (hV : ∀ j, DifferentiableAt ℝ (V j) (extChartAt I a x)) :
    exteriorDerivative γ x
      (fun j => (trivializationAt R4 (TangentSpace I) a).symmL ℝ x (V j (extChartAt I a x))) =
      (∑ i : Fin 4, (-1 : ℝ)^i.val *
        fderiv ℝ (fun z => coordinateForm a γ z (i.removeNth (V · z)))
          (extChartAt I a x) (V i (extChartAt I a x))) -
      ∑ i : Fin 3, ∑ j ≥ i, (-1 : ℝ)^(i.val+j.val) *
        coordinateForm a γ (extChartAt I a x)
          (Matrix.vecCons
            (VectorField.lieBracket ℝ (V i.castSucc) (V j.succ) (extChartAt I a x))
            (j.removeNth (i.castSucc.removeNth (V · (extChartAt I a x))))) := by
  rw [exteriorDerivative_chart_apply a γ x hx]
  simpa only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] using extDeriv_apply_vectorField
    (coordinateForm_differentiable a γ _ ((extChartAt I a).map_source hx)) hV
end IndexTheory.Index.ActualExteriorChart4
#print axioms IndexTheory.Index.ActualExteriorChart4.exteriorDerivative_three_chart_moving
#lint- only unusedArguments simpNF synTaut
