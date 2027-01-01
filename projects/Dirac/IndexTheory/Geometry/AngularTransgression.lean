import IndexTheory.Geometry.AngularForm
import IndexTheory.Geometry.AngularZeroCurvatureContraction
import IndexTheory.Geometry.AngularNumeratorOneDerivative
import IndexTheory.Geometry.CurvatureNormalPfaffian

/-! # Chern transgression for the actual four-dimensional metric angular form -/
noncomputable section
open Bundle Manifold Module DifferentialGeometry
open DifferentialGeometry.MetricUnitTangent
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace IndexTheory.AngularForm
variable {M : Type} [TopologicalSpace M]
  [ChartedSpace Euclidean4 M] [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
local notation "SModel" => 𝓘(ℝ, Fin (finrank ℝ (Euclidean4 × Euclidean4) - finrank ℝ ℝ) → ℝ)

private theorem exteriorDerivative_four_apply
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : MetricUnitTangent g)
    (X Y Z T : TangentSpace SModel p) :
    DifferentialForm.exteriorDerivative (four g o) p ![X,Y,Z,T] =
      -EulerForm.four g o (base p)
        ![mfderiv SModel 𝓘(ℝ, Euclidean4) (projection g) p X,
          mfderiv SModel 𝓘(ℝ, Euclidean4) (projection g) p Y,
          mfderiv SModel 𝓘(ℝ, Euclidean4) (projection g) p Z,
          mfderiv SModel 𝓘(ℝ, Euclidean4) (projection g) p T] := by
  let P := mfderiv SModel 𝓘(ℝ, Euclidean4) (projection g) p
  let θ := tautologicalCovariantDerivative g p
  let A := volumeCurvatureTensor g o (base p)
  let R := fun U W => riemannOp (LeviCivita g) (base p) (P U) (P W) (vec p)
  let S := A ![θ X,θ Y,P Z,P T] - A ![θ X,θ Z,P Y,P T] +
    A ![θ X,θ T,P Y,P Z] + A ![θ Y,θ Z,P X,P T] -
    A ![θ Y,θ T,P X,P Z] + A ![θ Z,θ T,P X,P Y]
  let Q := A ![vec p,R X Y,P Z,P T] - A ![vec p,R X Z,P Y,P T] +
    A ![vec p,R X T,P Y,P Z] + A ![vec p,R Y Z,P X,P T] -
    A ![vec p,R Y T,P X,P Z] + A ![vec p,R Z T,P X,P Y]
  have h0 : DifferentialForm.exteriorDerivative (zeroNumerator g o) p ![X,Y,Z,T] = -3 * S := by
    rw [exteriorDerivative_zeroNumerator_eq_volumeCurvature]
    dsimp only [S,A,θ,P]
    ring
  have h1 : DifferentialForm.exteriorDerivative (oneNumerator g o) p ![X,Y,Z,T] = 2 * S + Q := by
    rw [exteriorDerivative_oneNumerator_apply]
    dsimp only [S,Q,A,θ,P,R]
    ring
  have hQ : Q = -(8 * Real.pi^2) * EulerForm.four g o (base p) ![P X,P Y,P Z,P T] :=
    volumeCurvatureTensor_curvature_alternation g o (base p) (vec p) p.property (P X) (P Y) (P Z) (P T)
  rw [four,combineAngularNumerators4,DifferentialForm.exteriorDerivative_add,
    DifferentialForm.exteriorDerivative_smul,DifferentialForm.exteriorDerivative_smul]
  change (1/(12*Real.pi^2)) *
    DifferentialForm.exteriorDerivative (zeroNumerator g o) p ![X,Y,Z,T] +
    (1/(8*Real.pi^2)) * DifferentialForm.exteriorDerivative (oneNumerator g o) p ![X,Y,Z,T] = _
  rw [h0,h1,hQ]
  field_simp
  ring

/-- The angular form constructed from the actual Levi–Civita connection has
exterior derivative minus the pullback of the actual Euler form. No curvature,
derivative, or transgression identity is an additional input. -/
theorem exteriorDerivative_four
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) :
    DifferentialForm.exteriorDerivative (four g o) =
      -DifferentialForm.pullback (projection g) (projection g).contMDiff (EulerForm.four g o) := by
  apply ContMDiffSection.ext
  intro p
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : ![v 0,v 1,v 2,v 3] = v := by funext i; fin_cases i <;> rfl
  rw [← hv]
  rw [DifferentialForm.neg_apply]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, neg_one_mul]
  rw [DifferentialForm.pullback_apply,exteriorDerivative_four_apply]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 2
  funext i
  fin_cases i <;> rfl

end IndexTheory.AngularForm
