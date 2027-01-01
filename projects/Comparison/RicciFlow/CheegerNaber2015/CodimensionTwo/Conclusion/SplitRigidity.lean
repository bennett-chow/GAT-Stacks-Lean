import RicciFlow.CheegerNaber2015.CodimensionTwo.SplitLimit.ArbitraryLink
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.UnitLimit

/-! Rigidity of every compact-link codimension-two product cone. -/
noncomputable section
open Manifold Metric Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Curvature
  Tensor0SBundle Integral.Measure HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u v

/-- An arbitrary (n−2)-split cone limit over a compact metric link is pointed-isometric
to Euclidean n-space under the original Ricci-decay and noncollapse hypotheses. -/
theorem exists_based_isometry_euclidean_of_codimension_two_split_limit
    {n : ℕ} (hn : 2 ≤ n) {Z : Type v} [MetricSpace Z] [CompactSpace Z]
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ᶠ i in atTop, ∀ z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ δ i)
    {v₀ : ℝ} (hv : 0 < v₀) (b : SplitCone (n - 2) Z) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ᶠ i in atTop, ENNReal.ofReal v₀ ≤
      riemannianVolumeMeasure (𝓡 n) (M i) (g i) (riemannianBallOf (g i) (p i) 1)) →
    TendstoPointedGromovHausdorff M p b →
    ∃ e : SplitCone (n - 2) Z ≃ᵢ Euc n, e b = 0 := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol hGH
  have he : Nonempty (SplitCone (n - 2) Z ≃ᵢ Euc n) := by
    by_contra hne
    obtain ⟨σ, G, x, _, _, H, Hreg⟩ := exists_regular_euclidean_blowup_of_nonEuclidean_splitCone
      hn hne M g hg p hδ hRic hv b hvol hGH 6
    exact H.false_of_uniformCharts hn Hreg
  obtain ⟨J⟩ := he
  exact ⟨J.trans (IsometryEquiv.addRight (-(J b))), by simp⟩

end DifferentialGeometry
