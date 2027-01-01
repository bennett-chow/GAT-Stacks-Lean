import RicciFlow.CheegerNaber2015.CodimensionTwo.Conclusion.FiniteRegularity
import RicciFlow.CheegerNaber2015.CodimensionTwo.SplitLimit.EuclideanTangents
import RicciFlow.CheegerNaber2015.CodimensionTwo.EuclideanRegularity.TangentCharts

/-! The dependence on observation and chart radii in the Euclidean regularity criterion. -/
noncomputable section
open Manifold Metric Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Curvature Tensor0SBundle HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- A dimension-dependent finite observation ball gives a genuine radius-one harmonic
chart, with the ellipticity and first-derivative bounds of Definition 2.9. -/
theorem exists_unit_euclidean_harmonic_chart_criterion {n : ℕ} (hn : 2 ≤ n) :
    ∃ R > 0, ∃ δ > 0, EuclideanHarmonicChartCriterion.{u} n R δ 1 := by
  obtain ⟨R, hR, ε, hε, _, H⟩ := exists_euclidean_harmonic_chart_criterion.{u} hn
  let δ := min (ε / ε) (ε ^ 2 * ε)
  have hδ : 0 < δ := lt_min (div_pos hε hε) (mul_pos (sq_pos_of_pos hε) hε)
  refine ⟨R / ε, div_pos hR hε, δ, hδ, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic
  let := Manifold.metrizableSpace (𝓡 n) M
  let := g.toPseudoMetricSpace
  intro hA
  let G := scaleMetric (ε ^ 2) (sq_pos_of_pos hε) g
  have hRc (z : M) : Real.sqrt (normSq0S G z 2 (metricRicciAt G z)) ≤ ε := by
    dsimp only [G]; rw [metricRicci_norm_scale, ← div_eq_inv_mul]
    exact (div_le_iff₀ (sq_pos_of_pos hε)).mpr (by
      simpa only [mul_comm ε] using (hRic z).trans (min_le_right _ _))
  have hA' : letI := G.toPseudoMetricSpace
      HasOpenBallApproximation p (0 : Euc n) R ε := by
    change @HasOpenBallApproximation M _ ((scaleMetric (ε ^ 2) _ g).toPseudoMetricSpace) _ p 0 R ε
    have hm : (scaleMetric (ε ^ 2) (sq_pos_of_pos hε) g).toPseudoMetricSpace =
        g.toPseudoMetricSpace.rescale ε hε := by
      rw [SmoothRiemannianMetric.toPseudoMetricSpace_scaleMetric]; congr 1; exact Real.sqrt_sq hε.le
    rw [hm]
    exact (hA.mono_error (show δ ≤ ε / ε from min_le_left _ _)).rescale_euclidean hε
  have hchart := (H M G (hg.scaleMetric _ _) p hRc hA').scaleMetric ε⁻¹ (inv_pos.mpr hε)
  have he : scaleMetric (ε⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hε)) G = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    dsimp only [G]; rw [scaleMetric_inner, scaleMetric_inner]; field_simp
  simpa only [he, inv_mul_cancel₀ hε.ne'] using hchart

/-- If some tangent is Euclidean, centers tending to that point on the original
approximants eventually have harmonic charts at one common positive radius. -/
theorem eventually_hasEllipticChart_of_euclidean_tangent {n : ℕ} (hn : 2 ≤ n)
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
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
  obtain ⟨R, hR, ε, hε, hε1, H⟩ := exists_euclidean_harmonic_chart_criterion.{u} hn
  exact eventually_hasEllipticChart_of_euclidean_tangent_and_criterion hR hε hε hε1 H M g hg p
    hRic x ht

end DifferentialGeometry
