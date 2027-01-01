import IndexTheory.Geometry.AngularNumeratorZeroDerivative
import IndexTheory.Geometry.VolumeCurvatureNormalContraction

/-! # The first angular derivative in volume-curvature form -/
noncomputable section
open Bundle Manifold Module DifferentialGeometry
open DifferentialGeometry.MetricUnitTangent
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators
namespace IndexTheory.AngularForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
local notation "SModel" => 𝓘(ℝ, Fin (finrank ℝ (E × E) - finrank ℝ ℝ) → ℝ)

/-- The first angular derivative equals minus three times the six-term
volume-curvature contraction. This is the intrinsic form of the rank-four
Cartan cancellation, for the actual unit section and Levi–Civita connection. -/
theorem exteriorDerivative_zeroNumerator_eq_volumeCurvature
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (p : MetricUnitTangent g) (X Y Z T : TangentSpace SModel p) :
    let θ := tautologicalCovariantDerivative g p
    let P := mfderiv SModel I (projection g) p
    let V := volumeCurvatureTensor g o (base p)
    DifferentialForm.exteriorDerivative (zeroNumerator g o) p ![X,Y,Z,T] =
      -3 * (V ![θ Z,θ T,P X,P Y] - V ![θ Y,θ T,P X,P Z] +
        V ![θ Y,θ Z,P X,P T] + V ![θ X,θ T,P Y,P Z] -
        V ![θ X,θ Z,P Y,P T] + V ![θ X,θ Y,P Z,P T]) := by
  intro θ P V
  rw [exteriorDerivative_zeroNumerator_apply]
  dsimp only
  have hv (U W A B : TangentSpace SModel p) :
      metricVolumeFormAt g o (base p)
        ![vec p,riemannOp (LeviCivita g) (base p) (P U) (P W) (vec p),θ A,θ B] =
      -(1/2 : ℝ) * V ![θ A,θ B,P U,P W] := by
    have h := volumeCurvatureTensor_eq_normal_contraction g o (base p) (vec p)
      (θ A) (θ B) (P U) (P W) p.property
      (tautologicalCovariantDerivative_orthogonal g p A)
      (tautologicalCovariantDerivative_orthogonal g p B)
    change V ![θ A,θ B,P U,P W] = -2 * metricVolumeFormAt g o (base p)
      ![vec p,riemannOp (LeviCivita g) (base p) (P U) (P W) (vec p),θ A,θ B] at h
    linarith
  rw [hv X Y Z T,hv X Z Y T,hv X T Y Z,hv Y Z X T,hv Y T X Z,hv Z T X Y]
  ring

end IndexTheory.AngularForm
