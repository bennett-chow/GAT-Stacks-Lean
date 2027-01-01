import RicciFlow.CheegerNaber2015.EffectiveRegularity.HarmonicTubes
import RicciFlow.CheegerNaber2015.EffectiveRegularity.LowDimension.RadiusTubes

/-! # Remark 1.11 for the harmonic radius of Definition 2.9 -/
noncomputable section
open Set Manifold MeasureTheory Metric
open scoped Topology ContDiff Manifold ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Curvature Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Integral.Measure Tensor0SBundle HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)


/-- The printed entrywise harmonic radius satisfies all subcritical tube estimates under
a two-sided Ricci bound, in every positive dimension. -/
theorem exists_harmonic_radius_tube_bound {n : ℕ} (hn : 0 < n)
    {v s : ℝ} (hv : 0 < v) (hs : 0 < s) (hs4 : s < 4) :
    ∃ B > 0, ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)]
      [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 n) M)
      (_hg : RiemannianMetricComplete g) (p : M),
      (∀ y, Real.sqrt (normSq0S g y 2 (metricRicciAt g y)) ≤ ((n - 1 : ℕ) : ℝ)) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v ≤ (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g p 1) →
      ∀ r : ℝ, 0 < r → r ≤ 1 → riemannianVolumeMeasure (𝓡 n) M g (riemannianTube g r
        (riemannianBallOf g p 1 ∩ {x | harmonicRadius g x ≤ ENNReal.ofReal r})) ≤
        ENNReal.ofReal B * ENNReal.ofReal (r ^ s) := by
  have H := if hn4 : 4 ≤ n then exists_elliptic_harmonic_radius_tube_bound hn4 hv hs hs4
    else exists_low_dimensional_harmonic_radius_tubes hn (by omega) hv hs
  obtain ⟨B, hB, H⟩ := H
  refine ⟨B, hB, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvB r hr hr1
  apply (measure_mono ?_).trans (H M g hg p hRic hvB r hr hr1)
  rintro y ⟨x, ⟨hx, hρ⟩, hy⟩
  exact ⟨x, ⟨hx, (ellipticHarmonicRadius_le g (1 / 2) 2 x).trans hρ⟩, hy⟩

end DifferentialGeometry
