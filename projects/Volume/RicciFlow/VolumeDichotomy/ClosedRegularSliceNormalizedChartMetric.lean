/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Metric.EuclideanChart
import DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear
import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram
import DifferentialGeometry.Geometry.Metric.Pullback.Local

/-! # Normalized coordinates for the prescribed physical changes of charts

For the overlap argument in Bamler II, claim `Cl_psi_x1_psi_x2_smooth_conv`,
the chart normalization uses the limiting metric. Every closed-row metric
is then written in this same chart. The physical isometry gives the exact
identity between its coefficients and the derivative of the change of charts.
-/
noncomputable section
open Bundle Set Filter Metric DifferentialGeometry
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.TensorMetric
open DifferentialGeometry.Tensor.Tensor0SRiemannian
open scoped Manifold ContDiff Topology InnerProductSpace
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private abbrev Vec (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The coefficients of the varying metric `G` in the fixed chart normalized
by `g` at `p`. The argument is a point of the Euclidean chart. -/
def closedRegularSliceNormalizedMetric (g G : SmoothRiemannianMetric I M)
    (p : M) (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ :=
  let A := (metricChartEuclideanEquiv g p).symm
  (chartGramBilin G p ((extChartAt I p).symm (A z))).bilinearComp
    A.toContinuousLinearMap A.toContinuousLinearMap

omit [I.Boundaryless] in
private theorem normalized_apply (g G : SmoothRiemannianMetric I M) (p x : M)
    (hx : x ∈ (extChartAt I p).source) (u v : Vec E) :
    closedRegularSliceNormalizedMetric g G p
        (metricChartEuclideanEquiv g p (extChartAt I p x)) u v =
      G.inner x
        ((trivializationAt E (TangentSpace I) p).symmL ℝ x ((metricChartEuclideanEquiv g p).symm u))
        ((trivializationAt E (TangentSpace I) p).symmL ℝ x
          ((metricChartEuclideanEquiv g p).symm v)) := by
  simp only [closedRegularSliceNormalizedMetric, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
    (extChartAt I p).left_inv hx,
    chartGramBilin_eq_innerJinv, modelInnerAt_apply, chartJinv_apply]

omit [I.Boundaryless] in
/-- At the center the limiting metric in its normalized chart is the ordinary
Euclidean inner product. -/
theorem closedRegularSlice_normalized_metric_at_center (g : SmoothRiemannianMetric I M) (p : M) :
    closedRegularSliceNormalizedMetric g g p (metricChartEuclideanEquiv g p (extChartAt I p p)) =
      innerSL ℝ := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [normalized_apply g g p p (mem_extChartAt_source p),
    metricChartEuclideanEquiv_symm_apply, metricChartEuclideanEquiv_symm_apply]
  simp only [Trivialization.symmL_continuousLinearMapAt _
    (FiberBundle.mem_baseSet_trivializationAt' p)]
  exact metricEuclideanFrame_inner g p u v

omit [I.Boundaryless] in
/-- The full bilinear form is smooth in the fixed normalized coordinates. -/
theorem closedRegularSlice_normalized_metric_smooth (g G : SmoothRiemannianMetric I M) (p : M) :
    ContDiffOn ℝ ∞ (closedRegularSliceNormalizedMetric g G p)
      ((metricChartEuclideanEquiv g p).symm ⁻¹' (extChartAt I p).target) := by
  let A := (metricChartEuclideanEquiv g p).symm
  rw [contDiffOn_clm_apply]
  intro u
  rw [contDiffOn_clm_apply]
  intro v
  have entry (i j : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ ∞ (fun z : Vec E => chartGramOnE G p i j (A z))
        (A ⁻¹' (extChartAt I p).target) :=
    (chartGramOnE_contDiffOn G p i j).comp A.contDiff.contDiffOn (fun _ hz => hz)
  have regular := ContDiffOn.sum (s := Finset.univ) fun i _ => ContDiffOn.sum (s := Finset.univ)
    fun j _ => ((entry i j).mul (contDiffOn_const (c := (chartModelBasis E).equivFun (A u) i))).mul
      (contDiffOn_const (c := (chartModelBasis E).equivFun (A v) j))
  simpa only [closedRegularSliceNormalizedMetric, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearEquiv.coe_coe, chartGramBilin_apply, chartGramOnE_def, A] using regular

set_option synthInstance.maxHeartbeats 120000 in
-- The neighborhood is taken in the normed space of bilinear forms in a varying finite rank.
set_option maxHeartbeats 800000 in
-- Official elaboration must resolve this metric and both normalized chart frames.
/-- A single precompact ball around the center meets the ellipticity
normalization for every later comparison in the chart. -/
theorem closedRegularSlice_exists_normalized_metric_ball (g : SmoothRiemannianMetric I M) (p : M) :
    let A := metricChartEuclideanEquiv g p
    let ref : Vec E →L[ℝ] Vec E →L[ℝ] ℝ := innerSL ℝ
    ∃ r > 0, ∀ z ∈ closedBall (A (extChartAt I p p)) r,
      A.symm z ∈ (extChartAt I p).target ∧
        ‖closedRegularSliceNormalizedMetric g g p z - ref‖ ≤ 1/4 := by
  intro A ref
  let z₀ := A (extChartAt I p p)
  let U := A.symm ⁻¹' (extChartAt I p).target
  have hU : IsOpen U := (isOpen_extChartAt_target p).preimage A.symm.continuous
  have h₀ : z₀ ∈ U := by
    simpa only [U,z₀,mem_preimage,ContinuousLinearEquiv.symm_apply_apply] using
      (extChartAt I p).map_source (mem_extChartAt_source p)
  have hc := ((closedRegularSlice_normalized_metric_smooth g g p).continuousOn z₀ h₀).continuousAt
    (hU.mem_nhds h₀)
  have near := hc (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ) < 1/4))
  obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem (hU.mem_nhds h₀) near)
  refine ⟨r, hr, fun z hz => ⟨(sub hz).1, ?_⟩⟩
  have bound := (Metric.mem_ball.mp (sub hz).2).le
  simpa only [dist_eq_norm, z₀, A, ref, closedRegularSlice_normalized_metric_at_center] using bound

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- A physical local isometry between the row metrics induces the exact
pullback identity for their coefficients in the two limiting gauges. -/
theorem closedRegularSlice_normalized_metric_transition [T2Space M]
    (g G : SmoothRiemannianMetric I M) (h Hrow : SmoothRiemannianMetric J N)
    (φ : M → N) (hφ : IsLocalDiffeomorph I J ∞ φ) (pull : localPullMetric Hrow φ hφ = G)
    (p : M) (q : N) (x : M) (hx : x ∈ (extChartAt I p).source)
    (hy : φ x ∈ (extChartAt J q).source)
    (u v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    let z := metricChartEuclideanEquiv g p (extChartAt I p x)
    let y := metricChartEuclideanEquiv h q (extChartAt J q (φ x))
    let Φ := euclideanChartExpression g h φ p q
    closedRegularSliceNormalizedMetric g G p z u v =
      closedRegularSliceNormalizedMetric h Hrow q y (fderiv ℝ Φ z u) (fderiv ℝ Φ z v) := by
  intro z y Φ
  dsimp only [z,y,Φ]
  rw [normalized_apply _ _ _ _ hx, normalized_apply _ _ _ _ hy,
    fderiv_euclideanChartExpression_apply g h φ p q x hx hy hφ.contMDiff.continuous.continuousAt,
    fderiv_euclideanChartExpression_apply g h φ p q x hx hy hφ.contMDiff.continuous.continuousAt]
  have hbase : φ x ∈ (trivializationAt F (TangentSpace J) q).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet,extChartAt_source] using hy
  simp only [ContinuousLinearEquiv.symm_apply_apply,
    Trivialization.symmL_continuousLinearMapAt _ hbase, metricChartEuclideanEquiv_symm_apply]
  rw [← pull, localPullMetric_inner]

end RicciFlow.VolumeDichotomy
