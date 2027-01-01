import RicciFlow.CheegerNaber2015.CodimensionTwo.MaximalVolume.SegmentBound

/-! Maximal ball volume excludes every interior nonminimizing tangent vector. -/
noncomputable section
open Set Bundle Manifold MeasureTheory Metric
open scoped Topology Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
  Exponential BonnetMyers NormalCoordinates
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- Equality in the Euclidean volume upper bound forces every shorter geodesic
from this center to minimize up to its endpoint. -/
theorem mem_segmentDom_of_maximal_ball_volume (g : SmoothRiemannianMetric I M)
    (hN : IsMetricNorm g) (x : M) {R : ℝ} (hR : 0 < R)
    (hd : 0 < Module.finrank ℝ E - 1) (hRic : RicciBoundedBelow g 0)
    (hvol : (volume : Measure E) (ball 0 R) ≤
      riemannianVolumeMeasure I M g {y | riemannianEDist I x y < ENNReal.ofReal R})
    {v : TangentSpace I x} (hv : Real.sqrt (g.inner x v v) < R) : v ∈ SegmentDom g hN x := by
  let S : Set E := {w | (show TangentSpace I x from w) ∈ SegmentDom g hN x}
  let D := closedGBall g x R
  let K := S ∩ D
  let O := gBall g x R \ S
  let μ := modelHaar (E := E)
  let : Measure.IsAddHaarMeasure μ := modelHaar_isAddHaarMeasure
  have hS : IsClosed S := by
    with_unfolding_all exact ((isClosed_segmentDom g hN x).preimage
      (continuous_id : Continuous (fun w : E => w)))
  have hO : IsOpen O := (isOpen_gBall g x R).sdiff hS
  have hJ : 0 < normalChartDensity g x 0 := by
    simpa only [normalChartDensity] using
      paramDensity_pos g (expMapDiffeo g x) (zero_mem_expMapDiffeo_source g x)
  have he := euclidean_ball_eq_normal_density_measure g x hR
  rw [he] at hvol
  have hDK : μ D ≤ μ K := (ENNReal.mul_le_mul_iff_right
    (ENNReal.ofReal_pos.mpr hJ).ne' ENNReal.ofReal_ne_top).mp
    (hvol.trans (volume_ball_le_measure_minimizing_velocities g hN x R hd hRic))
  have hfin : μ D ≠ ⊤ := (isCompact_closedGBall g x R).measure_lt_top.ne
  have hKfin : μ K ≠ ⊤ := ((measure_mono inter_subset_right).trans_lt hfin.lt_top).ne
  have hdis : Disjoint K O := Set.disjoint_left.mpr fun _ hk ho => ho.2 hk.1
  have hsub : K ∪ O ⊆ D := by
    apply union_subset inter_subset_right
    intro w hw
    change Real.sqrt (g.inner x w w) ≤ R
    exact (show Real.sqrt (g.inner x w w) < R from hw.1).le
  have hsum := measure_mono (μ := μ) hsub
  rw [measure_union (μ := μ) hdis hO.measurableSet] at hsum
  by_contra hn
  have hOpos : μ O ≠ 0 :=
    (modelHaar_isAddHaarMeasure (E := E)).toIsOpenPosMeasure.open_pos _ hO ⟨v, hv, hn⟩
  exact (not_lt_of_ge (hsum.trans hDK)) (ENNReal.lt_add_right hKfin hOpos)

/-- Maximal volumes at all radii give a pole in the metric sense that every velocity
minimizes for all positive time. -/
theorem segmentDom_eq_univ_of_maximal_ball_volumes (g : SmoothRiemannianMetric I M)
    (hN : IsMetricNorm g) (x : M) (hd : 0 < Module.finrank ℝ E - 1)
    (hRic : RicciBoundedBelow g 0) (hvol : ∀ R : ℝ, 0 < R → (volume : Measure E) (ball 0 R) ≤
      riemannianVolumeMeasure I M g {y | riemannianEDist I x y < ENNReal.ofReal R}) :
    SegmentDom g hN x = univ := by
  apply eq_univ_of_forall
  intro v
  let R := Real.sqrt (g.inner x v v) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  exact mem_segmentDom_of_maximal_ball_volume g hN x hR hd hRic (hvol R hR)
    (lt_add_one _)

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
