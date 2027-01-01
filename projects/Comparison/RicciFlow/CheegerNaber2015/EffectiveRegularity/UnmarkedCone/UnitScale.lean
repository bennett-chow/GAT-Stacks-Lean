import RicciFlow.CheegerNaber2015.EffectiveRegularity.UnmarkedCone.Recognition
import RicciFlow.CheegerNaber2015.EffectiveRegularity.UnitScale.Euclidean
import RicciFlow.CheegerNaber2015.RegularityScale.SectionSeven.LowDimension

/-! # The sharp unit chart and curvature scale from the unmarked rank-zero test -/
noncomputable section
open Manifold Metric MeasureTheory Set
open scoped ContDiff Manifold ENNReal NNReal
namespace DifferentialGeometry
open HarmonicRadius Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Curvature Tensor0SBundle Integral.Measure
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- The rank-zero cases of the unit harmonic-radius criterion in dimensions two and three.
In these dimensions the small Ricci assumption bounds the full curvature tensor. -/
theorem exists_low_dimensional_unit_chart_of_unmarked_cone {n : ℕ} (hn : 2 ≤ n) (hn₃ : n ≤ 3)
    {v : ℝ} (hv : 0 < v) :
    ∃ ε > 0, ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ ε) →
      letI : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
      letI := Manifold.metrizableSpace (𝓡 n) M
      letI := g.toPseudoMetricSpace
      letI := MetricSpace.ofT0PseudoMetricSpace M
      letI := hg.properSpace_toPseudoMetricSpace
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 n) M g (riemannianBallOf g p 1) →
      ∀ (Z : Type) [MetricSpace Z] [CompactSpace Z],
        ghDistClosedBalls p (SplitCone.vertex : SplitCone 0 Z) 2 < ε →
        HasEllipticChart g (1 / 2) 2 p 1 ∧ 1 ≤ harmonicRadius g p ∧ regularityScale g p = 1 := by
  obtain ⟨d, hd, H⟩ := exists_unit_elliptic_chart_of_euclidean_twoBall.{0} hn
  obtain ⟨a, ha, HA⟩ := exists_euclidean_closedBall_tolerance_of_low_dimensional_unmarked_cone
    hn hn₃ hv hd
  let ε := min (1 / 100) (min d a)
  have he : 0 < ε := lt_min (by norm_num) (lt_min hd ha)
  have he₁ : ε ≤ 1 / 100 := min_le_left ..
  have hed : ε ≤ d := (min_le_right ..).trans (min_le_left ..)
  have hea : ε ≤ a := (min_le_right ..).trans (min_le_right ..)
  refine ⟨ε, he, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  let := Manifold.metrizableSpace (𝓡 n) M
  let := g.toPseudoMetricSpace
  let := MetricSpace.ofT0PseudoMetricSpace M
  let := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvol Z _ _ hgh
  have hsym : IsQuantitativelySymmetric 0 a 2 p :=
    ⟨Z, inferInstance, inferInstance, hgh.trans_le (by change ε ≤ a * (2 : ℝ); linarith)⟩
  have hdim : (1 : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast (show 1 ≤ n-1 by omega)
  have hB := HA M g hg p (fun z => (hRic z).trans (by linarith)) hvol hsym
  have hchart := H M g hg p (fun z => (hRic z).trans hed) hB
  refine ⟨hchart, ?_, le_antisymm (regularityScale_le_one ..)
    ((le_regularityScale_iff g p zero_lt_one).mpr ⟨le_rfl, ?_⟩)⟩
  · simpa only [ENNReal.ofReal_one] using hchart.le_radius.trans (ellipticHarmonicRadius_le ..)
  · intro y _
    have hR := hRic y
    by_cases h2 : n = 2
    · have hk := riemannCurvatureNorm_le_four_ricci_of_dim_two h2 g y
      norm_num
      linarith
    · have h3 : n = 3 := by omega
      have hT : Module.finrank ℝ (TangentSpace (𝓡 n) y) = 3 := finrank_euclideanSpace_fin.trans h3
      apply (sqrt_normSq_metricRm04_le_ricci_three g y hT).trans
      change 63 * Real.sqrt (normSq0S g y 2 (metricRicciAt g y)) ≤ 1 / (1 : ℝ) ^ 2
      rw [one_pow, div_one]
      linarith

end DifferentialGeometry
