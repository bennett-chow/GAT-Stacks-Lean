import Continuation.DeterminantCurvature.Donor.PerturbedGeometricForms
import Continuation.DeterminantCurvature.Donor.DeterminantConnectionSmooth
import Continuation.DeterminantCurvature.Curvature.Sections
import Continuation.DeterminantCurvature.Donor.SmoothComplexTwoForm
import Continuation.DeterminantCurvature.Tensor.Alternating.Coordinates
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-! # Original perturbed determinant curvature values and alternating form -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.DeterminantCurvatureVariation4
open Bundle Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open Spin4 Spin4.VariationWeitzenbock4
open scoped Manifold ContDiff Topology
local notation "R4" => EuclideanSpace ℝ (Fin 4)
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}

variable [T2Space M] [SigmaCompactSpace M]
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))

private instance perturbed_smooth
    (α : SmoothRealOneForm (I := I) (M := M)) :
    CovariantDerivative.ContMDiffCovariantDerivative
      (perturbedGeometricForms g q hm hq α).determinantCovariantDerivative ∞ :=
  determinantCovariantDerivative_contMDiff _ g q
    (perturbedGeometricForms_regularity g q hm hq α)

/-- Scalar curvature evaluated on the unit of the actual determinant fiber. -/
def curvatureValue (α : SmoothRealOneForm (I := I) (M := M))
    (x : M) (X Y : TangentSpace I x) : ℂ :=
  show ℂ from riemannOp (perturbedGeometricForms g q hm hq α).determinantCovariantDerivative
    x X Y (show C.determinantCore.Fiber x from (1 : ℂ))

omit [I.Boundaryless] in
private theorem curvatureValue_self (α : SmoothRealOneForm (I := I) (M := M))
    (x : M) (X : TangentSpace I x) : curvatureValue g q hm hq α x X X = 0 := by
  apply CharZero.eq_neg_self_iff.mp
  exact riemannOp_swap (perturbedGeometricForms g q hm hq α).determinantCovariantDerivative
    x X X (show C.determinantCore.Fiber x from (1 : ℂ))

private def curvatureMultilinear (α : SmoothRealOneForm (I := I) (M := M)) (x : M) :
    MultilinearMap ℝ (fun _ : Fin 2 => TangentSpace I x) ℂ where
  toFun v := curvatureValue g q hm hq α x (v 0) (v 1)
  map_update_add' v i a b := by
    fin_cases i <;> simp [curvatureValue, map_add, add_apply]
  map_update_smul' v i r a := by
    fin_cases i <;> simp [curvatureValue, map_smul, smul_apply] <;> rfl

omit [I.Boundaryless] in
private theorem curvatureValue_continuous (α : SmoothRealOneForm (I := I) (M := M))
    (x : M) : Continuous (fun v : Fin 2 → TangentSpace I x =>
      curvatureValue g q hm hq α x (v 0) (v 1)) :=
  (curvatureMultilinear g q hm hq α x).continuous_of_finiteDimensional

/-- Intrinsic alternating curvature, defined from the genuine Riemann operator. -/
def curvatureForm (α : SmoothRealOneForm (I := I) (M := M)) (x : M) :
    TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ where
  toFun v := curvatureValue g q hm hq α x (v 0) (v 1)
  map_update_add' v i a b := by
    fin_cases i <;> simp [curvatureValue,map_add,add_apply]
  map_update_smul' v i r a := by
    fin_cases i <;> simp [curvatureValue,map_smul,smul_apply] <;> rfl
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · change v 0 = v 1 at hv
      rw [hv]
      exact curvatureValue_self g q hm hq α x _
    · change v 1 = v 0 at hv
      rw [hv]
      exact curvatureValue_self g q hm hq α x _
    · exact False.elim (hij rfl)
  cont := curvatureValue_continuous g q hm hq α x

end IndexTheory.Index.DeterminantCurvatureVariation4
