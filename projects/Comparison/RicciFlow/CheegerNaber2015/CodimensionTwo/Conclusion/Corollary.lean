import RicciFlow.CheegerNaber2015.CodimensionTwo.Conclusion.EuclideanPoint
import RicciFlow.CheegerNaber2015.CodimensionTwo.Conclusion.Tangent
import RicciFlow.CheegerNaber2015.RicciLimits.Dimension.ClassicalDimension

/-! Cheeger–Naber (2015), Corollary 5.8 on the actual codimension-three stratum. -/
noncomputable section
open Manifold Metric Set Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Curvature
  Tensor0SBundle Integral.Measure HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- Corollary 5.8 in dimension n≥3. The canonical stratum Sⁿ⁻³ has Hausdorff
dimension at most n−3, and its complement has positive metric harmonic radius
in genuine C¹,α coordinates for each α < 1. Every tangent there is Euclidean. -/
theorem harmonic_regularity_off_codimension_three_stratum {n : ℕ} (hn : 3 ≤ n)
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i) {v : ℝ} (hv : 0 < v)
    (hRic : ∀ i z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ ((n - 1 : ℕ) : ℝ))
    {X : Type u} [MetricSpace X] [ProperSpace X] (p : X) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ i, ENNReal.ofReal v ≤
      riemannianVolumeMeasure (𝓡 n) (M i) (g i) (riemannianBallOf (g i) (o i) 1)) →
    TendstoPointedGromovHausdorff M o p →
      dimH (singularStratum (n - 3) X) ≤ (n - 3 : ℕ) ∧ ∀ x ∉ singularStratum (n - 3) X,
        0 < holderHarmonicRadius n x ∧ IsEuclideanRegularPoint n x := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol hlim
  have hl (i : ℕ) := ricciBoundedBelow_of_metricRicci_norm_le (g i) _ (hRic i)
  refine ⟨dimH_singularStratum_limit_le (by omega) hv _ M g hg o hl hvol p hlim, ?_⟩
  intro x hx
  have ht := exists_euclidean_tangent_off_codimension_three_stratum hn M g hg o hv hRic
    p x hx hvol hlim
  exact holderHarmonicRadius_pos_and_regular_of_euclidean_tangent (by omega) M g hg o hRic
    p x ht hlim

end DifferentialGeometry
