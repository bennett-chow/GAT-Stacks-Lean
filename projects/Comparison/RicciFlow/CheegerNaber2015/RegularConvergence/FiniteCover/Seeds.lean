import RicciFlow.CheegerNaber2015.RegularConvergence.FiniteCover.Comparisons
import RicciFlow.CheegerNaber2015.CodimensionTwo.Conclusion.FiniteRegularity
import RicciFlow.CheegerNaber2015.CodimensionTwo.EuclideanRegularity.TangentCharts

/-! Fixed positive original harmonic chart radii before the compact-cover subsequence is chosen. -/
noncomputable section
open Manifold Metric Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
open Geometry.Curvature Tensor0SBundle
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u
variable {n : ℕ} {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] {Y : Type*} [MetricSpace Y]

/-- A regular limit point fixes one positive original radius and a sequence of chart
centers acquired through the prescribed comparisons. -/
structure MovingChartSeed (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (p : ∀ i, M i) (b y : Y) (U : Set Y) (F : ∀ i, M i → Y) (δ : ℕ → ℝ) where
  radius : ℝ
  radius_pos : 0 < radius
  radius_le : radius ≤ 1
  ball_regular : closedBall y radius ⊆ U
  center : ∀ i, M i
  center_bounded : ∀ᶠ i in atTop,
    (riemannianEDistOf (g i) (center i) (p i)).toReal ≤ dist y b + 2
  center_close : ∀ᶠ i in atTop, dist (F i (center i)) y ≤ δ i
  charts : ∀ᶠ i in atTop, HasEllipticChart (g i) (1/2) 2 (center i) radius

/-- Euclidean tangency supplies the fixed chart radius on the original approximating
sequence, with its entire buffered target neighborhood in the given open regular region. -/
theorem nonempty_movingChartSeed_of_euclidean_tangent (hn : 2 ≤ n)
    [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i)
    (hRic : ∀ i z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ 1)
    (b y : Y) (U : TopologicalSpace.Opens Y) (hy : y ∈ U) (ht : IsTangentCone y (0 : Euc n)) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    ∀ C : ExpandingPointedComparisons p b, Nonempty (MovingChartSeed g p b y U C.map C.error) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro C
  obtain ⟨q, hqb, hqd, hlim⟩ := C.exists_recentered_lifts y
  obtain ⟨R, hR, ε, hε, hε₁, hcrit⟩ := exists_euclidean_harmonic_chart_criterion.{u} hn
  obtain ⟨r, hr, hr₁, hch⟩ := eventually_hasEllipticChart_of_euclidean_tangent_and_criterion
    hR hε hε hε₁ hcrit M g hg q hRic y ht hlim
  obtain ⟨s, hs, hsU⟩ := Metric.mem_nhds_iff.mp (U.isOpen.mem_nhds hy)
  let a := min r (s / 2)
  have ha : 0 < a := lt_min hr (half_pos hs)
  have har : a ≤ r := min_le_left ..
  have haU : closedBall y a ⊆ U := (closedBall_subset_ball (lt_of_le_of_lt
    (min_le_right ..) (half_lt_self hs))).trans hsU
  refine ⟨⟨a, ha, har.trans hr₁, haU, q, hqb, hqd, hch.mono (fun i hi => ?_)⟩⟩
  obtain ⟨φ, hφ⟩ := hi
  exact ⟨φ, hφ.mono ha har⟩

end DifferentialGeometry.HarmonicRadius
