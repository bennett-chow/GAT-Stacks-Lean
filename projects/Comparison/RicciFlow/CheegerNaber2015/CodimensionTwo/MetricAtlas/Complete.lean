import RicciFlow.CheegerNaber2015.CodimensionTwo.MetricAtlas.GlobalDistance
import DifferentialGeometry.Geometry.Metric.Completeness.ConnectedComponent

/-! The smooth complete Ricci-flat manifold realizing a geodesic metric limit. -/
noncomputable section
open Set Metric Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open DifferentialGeometry.Geometry Geometry.Curvature
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- A proper geodesic metric space with smooth, Ricci-flat, distance-realizing local
models is globally a complete Ricci-flat Riemannian manifold with its original distance. -/
theorem exists_complete_ricciFlat_metric_of_model_charts {n : ℕ} {Z : Type*} [MetricSpace Z]
    [ProperSpace Z] [NeZero (Module.finrank ℝ (Euc n))]
    (A : ∀ p : Z, RiemannianModelChart n p)
    (hR : ∀ p z, z ∈ (A p).chart.target → ricciTensor (A p).modelMetric z = 0)
    (hgeo : ∀ x y : Z, ∃ γ : Path x y, ∀ s t, dist (γ s) (γ t) = dist s t * dist x y) :
    letI := riemannianModelChartedSpace A
    letI := riemannianModelChartedSpace_isManifold A
    ∃ g : SmoothRiemannianMetric (𝓡 n) Z, RiemannianMetricComplete g ∧
      (∀ z, ricciTensor g z = 0) ∧ ∀ z w : Z, riemannianEDistOf g z w = edist z w := by
  let := riemannianModelChartedSpace A
  let := riemannianModelChartedSpace_isManifold A
  obtain ⟨g, hRic, hloc⟩ := exists_ricciFlat_metric_of_model_charts A hR
  have hd := riemannianEDistOf_eq_edist_of_local_of_geodesic g hloc hgeo
  have hc := riemannianMetricComplete_of_emetricSpace g inferInstance (fun x y => (hd x y).symm)
    inferInstance
  exact ⟨g, hc.to_canonical g, hRic, hd⟩

end DifferentialGeometry
