import DifferentialGeometry.Geometry.Comparison.Volume.Segment.Ball.EuclideanUpper

/-! The Bishop upper bound with the actual minimizing tangent domain retained. -/
noncomputable section
open Set Bundle Manifold MeasureTheory Metric
open scoped Topology Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
  Exponential BonnetMyers NormalCoordinates Variation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

omit [T2Space M] [SigmaCompactSpace M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The model ball volume is the positive central exponential density times the
coordinate Haar measure of the full tangent ellipsoid. -/
theorem euclidean_ball_eq_normal_density_measure (g : SmoothRiemannianMetric I M)
    (x : M) {R : ℝ} (hR : 0 < R) :
    (volume : Measure E) (ball 0 R) = ENNReal.ofReal (normalChartDensity g x 0) *
      modelHaar (closedGBall g x R) := by
  have hmodel := (gBall_model_int (I := I) g x 0 R (by positivity) hR).trans
    (gBall_model_eucl (I := I) g x hR)
  simpa [hyperbolicDensity, hyperbolicSn, setLIntegral_const] using hmodel.symm


attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Under nonnegative Ricci curvature, the measure of a metric ball is bounded by the
central density times the Haar measure of just the minimizing velocities. -/
theorem volume_ball_le_measure_minimizing_velocities [ConnectedSpace M] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hN : IsMetricNorm g) (x : M) (R : ℝ)
    (hd : 0 < Module.finrank ℝ E - 1) (hRic : RicciBoundedBelow g 0) :
    riemannianVolumeMeasure I M g {y | riemannianEDist I x y < ENNReal.ofReal R} ≤
      ENNReal.ofReal (normalChartDensity g x 0) * modelHaar
        ({v : E | (show TangentSpace I x from v) ∈ SegmentDom g hN x} ∩ closedGBall g x R) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E)))
  let : Measure.IsAddHaarMeasure (modelHaar (E := E)) := modelHaar_isAddHaarMeasure
  let K : Set E := {v : E | (show TangentSpace I x from v) ∈ SegmentDom g hN x} ∩ closedGBall g x R
  have hK : IsCompact K := by
    have hS : IsClosed {v : E | (show TangentSpace I x from v) ∈ SegmentDom g hN x} := by
      with_unfolding_all exact ((isClosed_segmentDom g hN x).preimage
        (continuous_id : Continuous (fun v : E => v)))
    exact (isCompact_closedGBall g x R).of_isClosed_subset
      (hS.inter (isClosed_closedGBall g x R)) inter_subset_right
  refine (segmentBall_vol_le_int g hN x R).trans ?_
  change (∫⁻ v in K, ENNReal.ofReal (expJacobianDensity g hN x v) ∂modelHaar) ≤ _
  rw [← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hK.measurableSet,
    ae_restrict_of_ae (Measure.ae_ne (modelHaar (E := E)) (0 : E))] with v hv hv0
  apply ENNReal.ofReal_le_ofReal
  simpa [hyperbolicDensity, hyperbolicSn] using
    expJacobianDensity_le (I := I) g hN x hv.1 hv0 0 (by positivity) hd (by simpa using hRic)

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
