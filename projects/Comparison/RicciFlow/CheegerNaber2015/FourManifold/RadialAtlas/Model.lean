import RicciFlow.CheegerNaber2015.FourManifold.RadialAtlas.Realization
import RicciFlow.CheegerNaber2015.FourManifold.RadialEikonal.Native

/-! A smooth coefficient model for an actual metric ball, including its marked radial potential. -/
noncomputable section
open Manifold Metric Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.FourManifold
open HarmonicRadius Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Integral.Measure
local notation "E" => Coordinates 4

/-- An ambient ball represented in an actual smooth radial model on an open Euclidean disk.
The same identification records local metric distances and the square of the ambient
distance from the fixed volume mark. -/
structure MarkedRadialModel {Y : Type*} [MetricSpace Y] (b y : Y) where
  radius : ℝ
  radius_pos : 0 < radius
  parameterRadius : ℝ
  domain : Opens E
  within_disk : (domain : Set E) ⊆ ball 0 parameterRadius
  chart : domain ≃ₜ ball y radius
  zero_mem : (0 : E) ∈ domain
  center : (chart ⟨0,zero_mem⟩ : Y) = y
  metric : SmoothRiemannianMetric (𝓡 4) (coordinateBall 4 parameterRadius)
  potential : coordinateBall 4 parameterRadius → ℝ
  smooth : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ potential
  ricci : ∀ z, ricciTensor metric z = 0
  laplacian_eq : ∀ z, laplacian (LeviCivita metric) metric potential z = 8
  gradient_eq : ∀ z, normGradSqFun metric potential z = 4 * potential z
  hessian_eq : ∀ z, hessTensorAt metric potential z = (2 : ℝ) • metricTensor0S metric z
  flat : ∀ z, 0 < potential z → riemannOp (LeviCivita metric) z = 0
  marked : ∀ z : domain, potential ⟨z,within_disk z.property⟩ = dist (chart z : Y) b ^ 2
  distance : ∀ z w : domain, edist (chart z : Y) (chart w : Y) =
    riemannianEDistOf metric ⟨z,within_disk z.property⟩ ⟨w,within_disk w.property⟩

variable {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, ConnectedSpace (M i)]

/-- A uniformly charted moving center under the fixed volume window yields a marked model
of a genuine positive-radius neighborhood of its prescribed ambient limit point. -/
theorem nonempty_markedRadialModel_of_charts
    (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) {δ : ℕ → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hδ₀ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ 3 * δ i)
    (hpin : Tendsto (fun i => logVolumeRatio (g i) (δ i) (p i) 4 -
      logVolumeRatio (g i) (δ i) (p i) (1 / 4)) atTop (𝓝 0))
    {r : ℝ} (hr : r ≤ 1) {o : ∀ i, M i} {φ : ∀ i, OpenPartialHomeomorph E (M i)}
    (H : ∀ i, IsEllipticChart (g i) (1 / 2) 2 (o i) r (φ i)) {B : ℝ} (hB₄ : B < 4)
    (hB : ∀ i, (riemannianEDistOf (g i) (p i) (o i)).toReal ≤ B)
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] (b y : Y) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    ∀ C : ExpandingPointedComparisons p b, Tendsto (fun i => C.map i (o i)) atTop (𝓝 y) →
      Nonempty (MarkedRadialModel b y) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro C hC
  let s := min (r/2) ((4-B)/4)
  let a := s/32
  have hrpos := (H 0).chart.radius_pos
  have hs : 0 < s := lt_min (half_pos hrpos) (by linarith)
  have hsr : s < r := (min_le_left ..).trans_lt (half_lt_self hrpos)
  have ha : 0 < a := by dsimp [a]; positivity
  have has : a < s := by dsimp [a]; linarith
  have hbuf : B+2*s < 4 := by
    have h := min_le_right (r/2) ((4-B)/4)
    dsimp only [s]
    linarith
  obtain ⟨σ,G,d,hG,_,_,_,hconv,q,_,hRq,hqd,hb,hΔ,hgrad,hH,hflat⟩ :=
    exists_flat_radial_chart_of_fixed_window g hg p hδ hδ₀ hRic hpin hr H hs hsr hB hbuf
  obtain ⟨P,hmark⟩ := hG.toIsSobolevChartLimit.exists_marked_metricCoefficientChart
    ha has hsr (by dsimp only [a]; linarith) p hB
    (fun z hz => hconv.tendsto_at (closedBall_subset_closedBall has.le hz)) b y C hC
  refine ⟨⟨a*(1/2),by positivity,s,P.source,P.source_subset,P.chart,P.zero_mem,P.center,q,
    fun z => d z ^ 2,hb,hRq,hΔ,hgrad,hH,hflat,?_,?_⟩⟩
  · intro z
    exact congrArg (· ^ 2) (hmark z)
  · intro z w
    exact (P.distance z w).trans (hqd _ _).symm

end DifferentialGeometry.FourManifold
