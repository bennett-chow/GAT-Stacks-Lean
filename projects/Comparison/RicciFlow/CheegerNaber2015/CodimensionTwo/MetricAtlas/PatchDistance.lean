import RicciFlow.CheegerNaber2015.CodimensionTwo.MetricAtlas.Patch

/-! Local equality of the patch distances with the original metric-space distances. -/
noncomputable section
open Set Manifold Metric Filter IsManifold
open scoped Manifold Topology ContDiff
namespace DifferentialGeometry.RiemannianModelChart
open DifferentialGeometry.Geometry Geometry.Curvature Geometry.Riemannian
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {Z : Type*} [MetricSpace Z] [ChartedSpace (Euc n) Z] [IsManifold (𝓡 n) ∞ Z]
  {p : Z} (C : RiemannianModelChart n p)

theorem exists_patchMetric_distance_eq (hC : C.chart ∈ maximalAtlas (𝓡 n) ∞ Z) (p : C.domain) :
    ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U,
      riemannianEDistOf (C.patchMetric hC) x y = edist (x : Z) (y : Z) := by
  let hf := C.parameterMap_localDiffeomorph hC
  have hinj : Function.Injective C.parameterMap := fun x y he =>
    Subtype.ext (C.chart.injOn x.property y.property he)
  let Φ := DifferentialGeometry.Topology.Manifold.diffeomorphOntoImage C.parameterMap hf hinj
  have hmet : C.patchMetric hC =
      Geometry.Metric.pullbackMetricOfInjectiveLocalDiffeomorph C.modelMetric C.parameterMap hf
        hinj := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [patchMetric, localPullMetric_inner,
      Geometry.Metric.pullbackMetricOfInjectiveLocalDiffeomorph_inner]
  obtain ⟨V, hV, hd⟩ := Geometry.Metric.exists_mem_nhds_riemannianEDistOf_restrictOpen_eq
    C.modelMetric hf.image (Φ p)
  have hcv := hf.contMDiff.continuous.tendsto p
  refine ⟨C.parameterMap ⁻¹' V, hcv.eventually hV, fun x hx y hy => ?_⟩
  rw [hmet, Geometry.Metric.pullbackMetricOfInjectiveLocalDiffeomorph,
    Geometry.Metric.edistOf_pullbackMetricCross, hd (Φ x) (Φ y) hx hy]
  exact C.distance x x.property y y.property

end DifferentialGeometry.RiemannianModelChart
