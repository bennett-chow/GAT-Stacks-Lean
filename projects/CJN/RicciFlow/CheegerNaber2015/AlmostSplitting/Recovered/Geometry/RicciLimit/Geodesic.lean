/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.Geodesic
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedGeodesic
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedProper

/-! Complete metric pointed limits of complete connected Riemannian sources are proper
and geodesic. No Ricci bound is needed. Source: BBI Exercise8.1.8, Theorem8.1.9. -/

noncomputable section
namespace DifferentialGeometry
open Bundle Manifold Set Filter
open scoped ContDiff ENNReal Manifold _root_.Topology
variable {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Every complete metric pointed limit of complete connected Riemannian sources is proper. -/
theorem properSpace_of_complete_riemannian_pointed_limit
    (M : ℕ → Type*) [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
    [∀ n, IsManifold I ∞ (M n)] [∀ n, T2Space (M n)]
    [∀ n, T2Space (TangentBundle I (M n))] [∀ n, SigmaCompactSpace (M n)]
    [∀ n, ConnectedSpace (M n)]
    (g : ∀ n, SmoothRiemannianMetric I (M n)) (hg : ∀ n, RiemannianMetricComplete (g n))
    (o : ∀ n, M n) {Y : Type*} [MetricSpace Y] [CompleteSpace Y] (p : Y)
    (h :
      let : ∀ n, TopologicalSpace.MetrizableSpace (M n) := fun n => Manifold.metrizableSpace I (M n)
      let : ∀ n, PseudoMetricSpace (M n) := fun n => (g n).toPseudoMetricSpace
      Metric.TendstoPointedGromovHausdorff M o p) : ProperSpace Y := by
  let : ∀ n, TopologicalSpace.MetrizableSpace (M n) := fun n => Manifold.metrizableSpace I (M n)
  let : ∀ n, PseudoMetricSpace (M n) := fun n => (g n).toPseudoMetricSpace
  let : ∀ n, ProperSpace (M n) := fun n => (hg n).properSpace_toPseudoMetricSpace
  exact h.properSpace

/-- Every two points in a complete pointed limit of complete connected Riemannian
sources are joined by a constant-speed geodesic. No Ricci bound is needed. -/
theorem exists_geodesic_of_complete_riemannian_pointed_limit
    (M : ℕ → Type*) [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
    [∀ n, IsManifold I ∞ (M n)] [∀ n, T2Space (M n)]
    [∀ n, T2Space (TangentBundle I (M n))] [∀ n, SigmaCompactSpace (M n)]
    [∀ n, ConnectedSpace (M n)]
    (g : ∀ n, SmoothRiemannianMetric I (M n)) (hg : ∀ n, RiemannianMetricComplete (g n))
    (o : ∀ n, M n) {Y : Type*} [MetricSpace Y] [CompleteSpace Y] (p : Y)
    (h :
      let : ∀ n, TopologicalSpace.MetrizableSpace (M n) := fun n => Manifold.metrizableSpace I (M n)
      let : ∀ n, PseudoMetricSpace (M n) := fun n => (g n).toPseudoMetricSpace
      Metric.TendstoPointedGromovHausdorff M o p) (a b : Y) :
    ∃ γ : Path a b, ∀ s t, dist (γ s) (γ t) = dist s t * dist a b := by
  let : ∀ n, TopologicalSpace.MetrizableSpace (M n) := fun n => Manifold.metrizableSpace I (M n)
  let : ∀ n, PseudoMetricSpace (M n) := fun n => (g n).toPseudoMetricSpace
  let : ProperSpace Y := properSpace_of_complete_riemannian_pointed_limit M g hg o p h
  exact h.exists_geodesic
    (fun n x y => Geometry.Riemannian.exists_constant_speed_path (g n) (hg n) x y) a b
end DifferentialGeometry
