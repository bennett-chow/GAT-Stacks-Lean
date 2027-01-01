import RicciFlow.CheegerNaber2015.EffectiveRegularity.EuclideanTolerance
import RicciFlow.CheegerNaber2015.CodimensionTwo.LocalRegularity.InteriorCharts
import RicciFlow.CheegerNaber2015.CodimensionTwo.LocalRegularity.MovingCenters

/-! Uniform positive harmonic radius under the original split-cone two-ball test. -/
noncomputable section
open Manifold Metric MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Curvature Tensor0SBundle HarmonicRadius Integral.Measure
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- Positive-radius version of (6.3), on the entire closed interior 3/2-ball.
Both constants depend only on dimension, splitting rank and unit noncollapse. -/
theorem exists_interior_harmonic_radius_of_codimension_three_ball {n k : ℕ} (hn : 3 ≤ n)
    (hk : n - 3 ≤ k + 1) {v : ℝ} (hv : 0 < v) :
    ∃ δ > 0, ∃ r > 0, r ≤ 1 ∧ ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)]
      [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 n) M)
      (hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ (n - 1 : ℕ)) →
      letI : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
      letI := Manifold.metrizableSpace (𝓡 n) M
      letI := g.toPseudoMetricSpace
      letI := MetricSpace.ofT0PseudoMetricSpace M
      letI := hg.properSpace_toPseudoMetricSpace
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 n) M g (riemannianBallOf g p 1) →
      IsQuantitativelySymmetric (k+1) δ 2 p →
      ∀ q ∈ closedBall p (3/2 : ℝ), HasEllipticChart g (1/2) 2 q r := by
  obtain ⟨a, ha, r, hr, hr1, H⟩ := exists_uniform_interior_chart_radius_of_euclidean_ball.{0}
    (by omega : 2 ≤ n) ((n - 1 : ℕ) : ℝ)
  obtain ⟨δ, hδ, D⟩ := exists_euclidean_closedBall_tolerance_of_codimension_three_model hn hk hv ha
  refine ⟨δ, hδ, r, hr, hr1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic hV hC
  exact H M g hg p hRic (D M g hg p hRic hV hC)

end DifferentialGeometry
