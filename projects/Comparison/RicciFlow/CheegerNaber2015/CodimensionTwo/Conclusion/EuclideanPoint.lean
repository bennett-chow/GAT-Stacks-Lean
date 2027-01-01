import RicciFlow.CheegerNaber2015.CodimensionTwo.Conclusion.FiniteRegularity
import RicciFlow.CheegerNaber2015.CodimensionTwo.EuclideanRegularity.LimitRadius
import RicciFlow.CheegerNaber2015.CodimensionTwo.SplitLimit.EuclideanTangents

/-! Regularity, in genuine harmonic coordinates and for all tangents, at a Euclidean tangent. -/
noncomputable section
open Manifold Metric Filter
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Curvature Tensor0SBundle HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- Any single Euclidean tangent of a noncollapsed-size, uniformly Ricci-bounded
smooth sequence gives a positive harmonic radius and Euclideanity of every tangent
at the limit point. Euclidean approximation itself supplies the required noncollapse. -/
theorem holderHarmonicRadius_pos_and_regular_of_euclidean_tangent
    {n : ℕ} (hn : 2 ≤ n) (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
    [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) {C : ℝ}
    (hRic : ∀ i z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ C)
    {X : Type*} [MetricSpace X] [ProperSpace X] (b x : X) (ht : IsTangentCone x (0 : Euc n)) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M p b →
      0 < holderHarmonicRadius n x ∧ IsEuclideanRegularPoint n x := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  intro hlim
  obtain ⟨R, hR, ε, hε, hε1, H⟩ := exists_euclidean_harmonic_chart_criterion.{u} hn
  obtain ⟨φ, _, q, _, hrec⟩ := hlim.exists_recentered_subsequence x
  obtain ⟨s, hs, hs1, hchart⟩ := eventually_hasEllipticChart_of_euclidean_tangent_and_criterion
    hR hε hε hε1 H (fun i => M (φ i)) (fun i => g (φ i)) (fun i => hg (φ i)) q
    (fun i => hRic (φ i)) x ht hrec
  have hH := exists_holderHarmonicMetricChart_of_eventually_hasEllipticChart
    (fun i => M (φ i)) (fun i => g (φ i)) q (fun i => hRic (φ i)) hs hs1 hchart x hrec
  refine ⟨holderHarmonicRadius_pos_iff.mpr hH, ?_⟩
  intro Y _ _ y hY
  obtain ⟨J, _⟩ := exists_based_euclidean_tangent_of_frequently_harmonic_charts
    (fun i => M (φ i)) (fun i => g (φ i)) q hs hchart.frequently x y hY hrec
  exact ⟨J⟩

end DifferentialGeometry
