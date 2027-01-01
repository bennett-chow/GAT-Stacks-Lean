import RicciFlow.CheegerNaber2015.CodimensionTwo.EuclideanRegularity.TangentCharts
import RicciFlow.CheegerNaber2015.CodimensionTwo.EuclideanRegularity.PrintedBounds
import RicciFlow.CheegerNaber2015.CodimensionTwo.LimitCoordinates.Realization
import RicciFlow.CheegerNaber2015.HarmonicRadius.LimitEquation.HarmonicSystem
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Topology.MetricSpace.PointedRecenter

/-! Genuine harmonic C¹,α metric coordinates on a neighborhood in the pointed limit. -/
noncomputable section
open Manifold Metric Filter Set
open scoped ContDiff Manifold Topology ENNReal NNReal
namespace DifferentialGeometry.HarmonicRadius
open Geometry.Riemannian Geometry.Curvature Tensor0SBundle
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- A harmonic coefficient metric of class C¹,α for every 0 < α < 1 on an ambient
metric neighborhood. The ball distances are the length distances of its coefficients.
Harmonicity is expressed by vanishing of the contracted Christoffel symbols. -/
structure HolderHarmonicMetricChart (n : ℕ) {X : Type*} [MetricSpace X] (x : X) where
  radius : ℝ
  radius_pos : 0 < radius
  inner : ℝ
  inner_pos : 0 < inner
  inner_lt : inner < radius
  ambient : ℝ
  ambient_pos : 0 < ambient
  metric : C(coordinateBall n radius, MetricCoefficients n)
  chart : MetricCoefficientChart metric inner_lt.le x ambient
  symmetric : ∀ z v w, metric z v w = metric z w v
  elliptic : ∀ z v, (1 / 2 : ℝ) ^ 2 * ‖v‖ ^ 2 ≤ metric z v v ∧
    metric z v v ≤ (2 : ℝ) ^ 2 * ‖v‖ ^ 2
  contDiff : ∀ i j, ContDiffOn ℝ 1 (limitEntry metric i j) (ball 0 radius)
  holder : ∀ K : Set (Coordinates n), IsCompact K → K ⊆ ball 0 radius → ∀ α : ℝ≥0,
    0 < α → α < 1 → ∀ i j, ∃ C, HolderOnWith C α (fderiv ℝ (limitEntry metric i j)) K
  harmonic : ∀ z ∈ ball 0 radius, ∀ k, ∑ i, ∑ j,
    limitInverseEntry metric i j z * limitConnection metric i j k z = 0
  normalized : ∀ i j k : Fin n,
    uniformNormOn (ball 0 radius)
        (fun z => standardMetricEntry metric i j z - if i = j then 1 else 0) +
      ENNReal.ofReal radius * uniformNormOn (ball 0 radius)
        (fun z => fderiv ℝ (standardMetricEntry metric i j) z (EuclideanSpace.single k 1)) ≤
        ENNReal.ofReal (1 / 1000)


/-- Fixed genuine coordinate radii on a subsequence of the original smooth manifolds
give a coefficient metric on an open *ambient* ball of the proper limit. -/
theorem exists_holderHarmonicMetricChart_of_eventually_hasEllipticChart
    {n : ℕ} [NeZero (Module.finrank ℝ (Euc n))] (M : ℕ → Type u)
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (p : ∀ i, M i)
    {C : ℝ} (hRic : ∀ i z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ C)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hc : ∀ᶠ i in atTop, HasEllipticChart (g i) (1 / 2) 2 (p i) r)
    {X : Type*} [MetricSpace X] [ProperSpace X] (x : X) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M p x → Nonempty (HolderHarmonicMetricChart n x) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hlim
  obtain ⟨ψ, hψ, hφ⟩ := extraction_forall_of_eventually (fun _ : ℕ => hc)
  choose φ h using hφ
  obtain ⟨σ, G, H⟩ := exists_holder_chartLimit hr1 h (fun i z => hRic (ψ i) (φ i z))
  let a := r / 48
  let s := r / 2
  obtain ⟨J⟩ := H.toIsSobolevChartLimit.exists_metricCoefficientChart
    (show 0 < a by dsimp [a]; positivity) (show a < s by dsimp [a, s]; linarith)
    (show s < r by dsimp [s]; linarith) (show 2 * a < s * (1 / 2) / 3 by dsimp [a, s]; linarith)
    x (hlim.comp hψ.tendsto_atTop)
  exact ⟨⟨r, hr, s, by dsimp [s]; positivity, by dsimp [s]; linarith, a * (1 / 2),
    by dsimp [a]; positivity, G, J, H.symmetric, H.elliptic, H.contDiff, H.holder,
    (fun _ hz => H.contracted_connection hz), H.standard_metric_bound⟩⟩

/-- The finite Euclidean chart theorem applies to any single Euclidean tangent.
A full neighborhood of the specified point in the proper pointed limit has genuine
harmonic metric coordinates with locally Hölder first derivatives. -/
theorem exists_holderHarmonicMetricChart_of_tangent_and_criterion
    {n : ℕ} [NeZero (Module.finrank ℝ (Euc n))] {R ε r : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hr : 0 < r) (hr1 : r ≤ 1)
    (hcrit : EuclideanHarmonicChartCriterion.{u} n R ε r) (M : ℕ → Type u)
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i) {C : ℝ}
    (hRic : ∀ i z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ C)
    {X : Type*} [MetricSpace X] [ProperSpace X] (b x : X) (ht : IsTangentCone x (0 : Euc n)) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M p b → Nonempty (HolderHarmonicMetricChart n x) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hlim
  obtain ⟨φ, _, q, _, hrec⟩ := hlim.exists_recentered_subsequence x
  obtain ⟨a, ha, ha1, hchart⟩ := eventually_hasEllipticChart_of_euclidean_tangent_and_criterion
    hR hε hr hr1 hcrit (fun i => M (φ i)) (fun i => g (φ i)) (fun i => hg (φ i)) q
    (fun i => hRic (φ i)) x ht hrec
  exact exists_holderHarmonicMetricChart_of_eventually_hasEllipticChart
    (fun i => M (φ i)) (fun i => g (φ i)) q (fun i => hRic (φ i)) ha ha1 hchart x hrec

end DifferentialGeometry.HarmonicRadius
