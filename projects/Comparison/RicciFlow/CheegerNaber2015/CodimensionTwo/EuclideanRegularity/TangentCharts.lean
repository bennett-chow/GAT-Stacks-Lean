import RicciFlow.CheegerNaber2015.CodimensionTwo.EuclideanRegularity.TangentScale
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.Metric.Rescaling

/-! A single Euclidean tangent supplies harmonic coordinates at one fixed original radius. -/
noncomputable section
open Manifold Metric Filter Set
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Curvature Tensor0SBundle HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- Use the finite Euclidean chart criterion at one fixed tangent-approximation
scale, then undo that homothety. The charts occur eventually on the original
sequence at a single positive original radius. -/
theorem eventually_hasEllipticChart_of_euclidean_tangent_and_criterion
    {n : ℕ} {R ε r : ℝ} (hR : 0 < R) (hε : 0 < ε) (hr : 0 < r) (hr1 : r ≤ 1)
    (hcrit : EuclideanHarmonicChartCriterion.{u} n R ε r) (M : ℕ → Type u)
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i) {C : ℝ}
    (hRic : ∀ i z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ C)
    {X : Type*} [MetricSpace X] (x : X) (ht : IsTangentCone x (0 : Euc n)) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M p x →
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ᶠ i in atTop, HasEllipticChart (g i) (1 / 2) 2 (p i) a := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hlim
  obtain ⟨a, ha, ha1, haC, hA⟩ :=
    hlim.exists_scale_eventually_approximate_tangent ht hR hε C
  let G (i : ℕ) := scaleMetric (a⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr ha)) (g i)
  have hRc (i : ℕ) (z : M i) : Real.sqrt (normSq0S (G i) z 2 (metricRicciAt (G i) z)) ≤ ε := by
    dsimp only [G]; rw [metricRicci_norm_scale]
    simpa using (mul_le_mul_of_nonneg_left (hRic i z) (sq_nonneg a)).trans haC
  refine ⟨a * r, mul_pos ha hr,
    (mul_le_mul_of_nonneg_right ha1 hr.le).trans (by simpa using hr1), ?_⟩
  filter_upwards [hA] with i hi
  have hf : letI := (G i).toPseudoMetricSpace
      HasOpenBallApproximation (p i) (0 : Euc n) R ε := by
    change @HasOpenBallApproximation _ _ ((scaleMetric (a⁻¹ ^ 2) _ (g i)).toPseudoMetricSpace) _
      (p i) (0 : Euc n) R ε
    rw [SmoothRiemannianMetric.toPseudoMetricSpace_tangent_scale (g i) a ha]; exact hi
  have hc := hcrit (M i) (G i) ((hg i).scaleMetric _ _) (p i) (hRc i) hf
  have he : scaleMetric (a ^ 2) (sq_pos_of_pos ha) (G i) = g i := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    dsimp only [G]; rw [scaleMetric_inner, scaleMetric_inner]
    field_simp
  exact he ▸ hc.scaleMetric a ha

end DifferentialGeometry
