import RicciFlow.CheegerNaber2015.CodimensionTwo.SmoothProduct.EventualRicci
import RicciFlow.CheegerNaber2015.CodimensionTwo.MetricAtlas.Complete
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.RicciLimit.Geodesic

/-! The metric fiber blowup is itself the complete Ricci-flat Riemannian manifold. -/
noncomputable section
open Manifold Metric Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open HarmonicRadius Geometry.Curvature Tensor0SBundle
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- The complete smooth Ricci-flat manifold structure is constructed on the metric
pointed limit, with its preexisting topology and distances. -/
theorem exists_ricciFlat_structure_of_exact_fiber_charts {n k : ℕ}
    [NeZero (Module.finrank ℝ (Euc n))] (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i) (u : ∀ i, M i → Euc k)
    {Z : Type*} [MetricSpace Z] [ProperSpace Z] (b : Z) {η : ℕ → ℝ}
    (hη : Tendsto η atTop (𝓝 0)) {r s m L a : ℝ} (hs : 0 < s)
    (hsr : s < r) (hm : 0 < m) (hL : 0 ≤ L)
    (H : ∀ z : Z, HasExactFiberCoefficientChartAt (m := m) (L := L) (a := a) hsr.le g o u z) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M o b →
    (∀ B : ℝ, ∀ᶠ i in atTop, ∀ x ∈ ball (o i) B,
      Real.sqrt (normSq0S (g i) x 2 (metricRicciAt (g i) x)) ≤ η i) →
    ∃ (_ : ChartedSpace (Euc n) Z) (_ : IsManifold (𝓡 n) ∞ Z)
      (G : SmoothRiemannianMetric (𝓡 n) Z), RiemannianMetricComplete G ∧
        (∀ z, ricciTensor G z = 0) ∧ ∀ z w, riemannianEDistOf G z w = edist z w := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hlim hR
  choose A _ hA using fun z => (H z).exists_ricciFlat_modelChart hs hsr hm hL u hη hR
  have hgeo := exists_geodesic_of_complete_riemannian_pointed_limit M g hg o b hlim
  let := riemannianModelChartedSpace A
  let := riemannianModelChartedSpace_isManifold A
  obtain ⟨G, hG, hRic, hd⟩ := exists_complete_ricciFlat_metric_of_model_charts A hA hgeo
  exact ⟨inferInstance, inferInstance, G, hG, hRic, hd⟩

end DifferentialGeometry
