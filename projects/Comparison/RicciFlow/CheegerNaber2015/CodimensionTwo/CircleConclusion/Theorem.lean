import RicciFlow.CheegerNaber2015.CodimensionTwo.Conclusion.SplitRigidity
import RicciFlow.CheegerNaber2015.CodimensionTwo.CircleConclusion.Angle

/-! Cheeger–Naber (2015), Theorem 5.2. -/
noncomputable section
open Manifold Metric Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Curvature
  Tensor0SBundle Integral.Measure HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- Theorem 5.2. If complete noncollapsed n-manifolds have Ricci tensor norm
tending uniformly to zero and converge to a split surface cone, its circle
has circumference 2π, and the pointed limit is Euclidean n-space. -/
theorem circle_cone_rigidity_of_ricci_norm_decay
    {n : ℕ} (hn : 2 ≤ n) {β : ℝ} [Fact (0 < β)]
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ᶠ i in atTop, ∀ z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ δ i)
    {v₀ : ℝ} (hv : 0 < v₀) (b : SplitCone (n - 2) (AddCircle β)) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ᶠ i in atTop, ENNReal.ofReal v₀ ≤
      riemannianVolumeMeasure (𝓡 n) (M i) (g i) (riemannianBallOf (g i) (p i) 1)) →
    TendstoPointedGromovHausdorff M p b →
    β = 2 * Real.pi ∧ ∃ e : SplitCone (n - 2) (AddCircle β) ≃ᵢ Euc n, e b = 0 := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol hGH
  obtain ⟨e, he⟩ := exists_based_isometry_euclidean_of_codimension_two_split_limit
    hn M g hg p hδ hRic hv b hvol hGH
  exact ⟨SplitCone.period_eq_two_pi_of_euclidean_isometry e, e, he⟩

end DifferentialGeometry
