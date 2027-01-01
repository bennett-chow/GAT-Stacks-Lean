import SpinCIndex.evidence.ProCurvatureMatrixConsumer
import IndexTheory.Index.SpinManifoldDiracSquare4
import IndexTheory.Index.SpinCLeviCivita4
import IndexTheory.SpinCIndex.ConnectionColumnCurvature

/-! Check the next original-curvature interfaces and their exact row/column sign.
The new comparisons are about actual LC coefficients and original two-forms.
They do not identify the descended global spinor curvature or its radial frame. -/

noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open IndexTheory.Index IndexTheory.Index.Spin4 IndexTheory.Index.TwoFormRepresentation4
open scoped Manifold ContDiff BigOperators
namespace IndexTheory.SpinCIndex.ProCurvatureCoordinatesConsumer

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ M] [T2Space M]

/-- The increasing-pair matrix in the local square is exactly the matrix of
actual metric curvature two-forms. Row and column order, including sign, agree.
No orthonormality is needed for this tensor-entry comparison. -/
theorem original_curvatureCoordinates_eq_metricCoefficients
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x)) :
    curvatureCoordinates (metricCurvatureTwoFormMatrixAt g b) b =
      IndexTheory.CurvatureCoordinates4.matrix (MetricSignatureCurvature4.coefficients g x b) := by
  ext p q
  simp only [curvatureCoordinates, TwoFormWedge4.coordinates,
    metricCurvatureTwoFormMatrixAt, metricCurvatureTwoFormAt_apply,
    MetricSignatureCurvature4.matrix_coefficients,
    metricRm04StandardAt_apply, metricRm04At_inner]
  change g.inner x
    (riemannOp (LeviCivita g) x (b (pairFirst q)) (b (pairSecond q)) (b (pairSecond p)))
    (b (pairFirst p)) = -g.inner x
      (riemannOp (LeviCivita g) x (b (pairFirst p)) (b (pairSecond p)) (b (pairFirst q)))
      (b (pairSecond q))
  rw [riemannOp_inner_pair_symm g x, riemannOp_swap]
  simp only [neg_apply, map_neg]

/-- The existing inverse-chart LC curvature is the SAME matrix used in the
finite spin-curvature normalization, evaluated in the original tangent coframe. -/
theorem original_chartMetric_rotationCurvature
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M)
    (q : ∀ y, MetricTangentCoframe g y) (a : M) {U : Set M} (hU : IsOpen U)
    (hq : ∀ u : EuclideanSpace ℝ (Fin 4),
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (𝓘(ℝ, EuclideanSpace ℝ (Fin 4))).tangent ∞
        (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ :
          TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M)) U)
    {z : EuclideanSpace ℝ (Fin 4)}
    (hz : z ∈ metricChartFrameDomain (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) a U)
    (p r : Fin 6) :
    rotationCoefficients (connectionFormCurvatureEnd (chartMetricTangentConnection4 g q a)
      z (chartMetricDirections4 g q a z (pairFirst p))
        (chartMetricDirections4 g q a z (pairSecond p))) r =
      curvatureCoordinates
        (metricCurvatureTwoFormMatrixAt g
          (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g
            (q ((extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) a).symm z))))
        (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g
          (q ((extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) a).symm z))) r p := by
  rw [original_curvatureCoordinates_eq_metricCoefficients]
  exact chartMetric_rotationCurvature g q a hU hq hz p r

#check @original_curvatureCoordinates_eq_metricCoefficients
#print axioms original_curvatureCoordinates_eq_metricCoefficients
#check @original_chartMetric_rotationCurvature
#print axioms original_chartMetric_rotationCurvature

#check @SpinCConnectionForms4.matrixForm
#print axioms SpinCConnectionForms4.matrixForm
#check @SpinCConnectionForms4.positiveCovariantDerivative_localFormula
#print axioms SpinCConnectionForms4.positiveCovariantDerivative_localFormula
#check @SpinCConnectionForms4.negativeCovariantDerivative_localFormula
#print axioms SpinCConnectionForms4.negativeCovariantDerivative_localFormula
#check @spinCMatrix_lie
#print axioms spinCMatrix_lie
#check @tangentSpinConnection_curvature
#print axioms tangentSpinConnection_curvature
#check @modelSpinConnection_curvature
#print axioms modelSpinConnection_curvature
#check @leviCivitaSpinCConnectionForms_regularity
#print axioms leviCivitaSpinCConnectionForms_regularity
#check @chartMetricDirac4_sq_expanded
#print axioms chartMetricDirac4_sq_expanded
#check @column_curvature_constFrame
#print axioms column_curvature_constFrame
#check @column_curvature_pullback_constFrame
#print axioms column_curvature_pullback_constFrame
#check @radial_columnConnection_first_jet
#print axioms radial_columnConnection_first_jet

end IndexTheory.SpinCIndex.ProCurvatureCoordinatesConsumer
