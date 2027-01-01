/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.EffectiveRegularity.LowDimension.UniformCharts
import RicciFlow.CheegerNaber2015.EffectiveRegularity.LowDimension.LineChart
import RicciFlow.CheegerNaber2015.CodimensionTwo.LocalRegularity.InteriorCharts

/-! A uniform harmonic coordinate scale at every point of a noncollapsed two- or three-ball. -/
noncomputable section
open Manifold Metric MeasureTheory Set
open scoped ContDiff Manifold ENNReal NNReal
namespace DifferentialGeometry
open HarmonicRadius Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Curvature Tensor0SBundle Integral.Measure
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- In positive dimensions up to three, every point has a positive
dimension- and volume-dependent harmonic radius on the unit observation ball. -/
theorem exists_uniform_harmonic_chart_of_dimension_le_three {n : ℕ} (hn : 0 < n) (hn₃ : n ≤ 3)
    {v : ℝ} (hv : 0 < v) : ∃ r > 0, r ≤ 1 ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (_hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ ((n - 1 : ℕ) : ℝ)) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v ≤ (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g p 1) →
      ∀ x ∈ riemannianBallOf g p 1, HasEllipticChart g (1 / 2) 2 x r := by
  by_cases h : 2 ≤ n
  · exact exists_uniform_harmonic_chart_low_dimension h hn₃ hv
  obtain rfl : n = 1 := by omega
  let L := v / Geometry.Riemannian.VolumeComparison.euclideanUnitBallVolume 1
  have hL : 0 < L := div_pos hv (Geometry.Riemannian.VolumeComparison.euclideanUnitBallVolume_pos _)
  let r := min 1 (L / 8)
  have hr : 0 < r := lt_min zero_lt_one (by positivity)
  refine ⟨r, hr, min_le_left .., ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvol x _
  apply hasEllipticChart_of_line_volume g hg _ p x hr _ hvol
  · simpa using ricciBoundedBelow_of_metricRicci_norm_le g _ hRic
  · change 4 * r < L
    linarith [show r ≤ L / 8 from min_le_right ..]

end DifferentialGeometry
