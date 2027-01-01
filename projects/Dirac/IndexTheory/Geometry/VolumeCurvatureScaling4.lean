import IndexTheory.Geometry.CurvatureScaling4
import IndexTheory.Geometry.AngularBoundaryTensorCoordinates4

/-! # Metric scaling of the actual four-dimensional angular contraction -/
noncomputable section
open Bundle Manifold Module
open scoped Manifold ContDiff BigOperators Topology
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.MetricUnitTangent
namespace IndexTheory.AngularForm
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ M] [T2Space M]

/-- The actual volume-curvature contraction has metric weight one in dimension
four, including both inverse metric traces. -/
theorem volumeCurvatureTensor_scaleMetric (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric 𝓘(ℝ,Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ,Euclidean4) M 4) (x : M) :
    volumeCurvatureTensor (scaleMetric c hc g) o x = c • volumeCurvatureTensor g o x := by
  classical
  obtain ⟨b,hb,_⟩ := exists_pos_metricOrthonormalBasis g o x (by decide)
  have hi := metricInverseInBasis_of_orthonormal g b hb
  have hs := metricInvBasis_scale c hc g b _ hi
  apply ContinuousMultilinearMap.ext
  intro v
  change volumeCurvatureTensor (scaleMetric c hc g) o x v =
    c * volumeCurvatureTensor g o x v
  rw [volumeCurvatureTensor_apply_basis (scaleMetric c hc g) o x b _ hs,
    volumeCurvatureTensor_apply_basis g o x b _ hi]
  simp_rw [metricVolumeFormAt_scaleMetric_four]
  have hRm : metricRm04At (scaleMetric c hc g) x = c • metricRm04At g x :=
    metricRm_scale c hc g x
  rw [hRm]
  simp only [ContinuousAlternatingMap.smul_apply,smul_apply,
    smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro d _
  field_simp [hc.ne']

end IndexTheory.AngularForm
