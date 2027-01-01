/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.Codifferential
import RicciFlow.Geometry.Operator.DifferentialLaplacian

/-!
# Scalar compatibility of the exterior Hodge Laplacian

The degree-zero Hodge Laplacian is the scalar Laplacian, and differentiation
intertwines the scalar and one-form operators. Both sides use the actual
exterior derivative, codifferentials, and Levi-Civita connection.
-/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.DifferentialForm
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.RSTensor
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Hodge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

private local instance : FiberBundle E (TangentSpace I : M → Type _) :=
  TangentSpace.fiberBundle (I := I) (M := M)
private local instance : VectorBundle ℝ E (TangentSpace I : M → Type _) :=
  TangentSpace.vectorBundle (I := I) (M := M)

local notation "𝕋" => (AlternatingSection.toMultilinearSection
  (F := E) (E := (TangentSpace I : M → Type _)))

omit [T2Space M] in
/-- Exterior differentiation of a function agrees with the smooth covector
tensor used in the scalar and one-form heat equations. -/
theorem exteriorDerivative_ofFunction_tensor_eq_duSec
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    𝕋 (exteriorDerivative (ofFunction f hf)) = duSec f hf := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousMultilinearMap.ext
  intro z
  have hz : z = fun _ : Fin 1 => z 0 := by
    funext i
    fin_cases i
    rfl
  change exteriorDerivative (ofFunction f hf) x z = duSec f hf x z
  rw [hz, duSec_apply, differential1FormFun_apply_eq_mvfderiv]
  exact exteriorDerivative_ofFunction_apply f hf x (z 0)

/-- The nonpositive exterior Hodge Laplacian on zero-forms. -/
def hodgeLaplacianZero (g : SmoothRiemannianMetric I M)
    (f : DifferentialForm I M 0) : DifferentialForm I M 0 :=
  -codifferentialOne g (exteriorDerivative f)

/-- The zero-form Hodge Laplacian agrees with the scalar Laplacian. -/
theorem hodgeLaplacianZero_eq_scalar (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    toFunction (hodgeLaplacianZero g (ofFunction f hf)) x =
      laplacian (LeviCivita g) g f x := by
  let A : DifferentialForm I M 1 := exteriorDerivative (ofFunction f hf)
  have hd := congrArg (fun T : Tensor0SField (I := I) (M := M) ∞ 0 =>
    T x (0 : Fin 0 → TangentSpace I x)) (codifferentialOne_tensor g A)
  rw [← neg_one_smul ℝ (covDiv0SField g (𝕋 A))] at hd
  change toFunction (codifferentialOne g A) x =
    (-1 : ℝ) * covDiv0SField g (𝕋 A) x (0 : Fin 0 → TangentSpace I x) at hd
  have hA : 𝕋 A = duSec f hf := exteriorDerivative_ofFunction_tensor_eq_duSec f hf
  rw [hA] at hd
  rw [hodgeLaplacianZero, ← neg_one_smul ℝ, toFunction_smul]
  change (-1 : ℝ) * toFunction (codifferentialOne g A) x = _
  rw [hd]
  have ht := scalarLap_smooth (metricCov g) (metricCov_smooth g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) f hf (x := x)
  change laplacian (LeviCivita g) g f x =
    metricTraceFirstTwo0SAt g (hessianSec (metricCov g) (metricCov_smooth g) f hf x)
      Fin.elim0 at ht
  rw [ht]
  rw [covDiv0SField, metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply]
  change (-1 : ℝ) * (-1 * metricTraceFirstTwo0SAt g
    (hessianSec (metricCov g) (metricCov_smooth g) f hf x) 0) = _
  have hz : (0 : Fin 0 → TangentSpace I x) = Fin.elim0 := Subsingleton.elim _ _
  rw [hz]
  ring

/-- Differentiation commutes with the scalar and one-form Hodge operators. -/
theorem hodgeLaplacianOne_differential (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    𝕋 (hodgeLaplacianOne g (exteriorDerivative (ofFunction f f.contMDiff))) x =
      differential1FormFun (laplacian (LeviCivita g) g f) x := by
  rw [hodgeLaplacianOne_eq_rough_sub_ricci, exteriorDerivative_ofFunction_tensor_eq_duSec]
  exact roughLap_differential_sub_ricci g f x

end RicciFlow.Geometry.Hodge
