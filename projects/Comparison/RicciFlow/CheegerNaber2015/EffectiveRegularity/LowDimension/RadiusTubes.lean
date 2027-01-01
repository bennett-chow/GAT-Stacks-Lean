/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.EffectiveRegularity.LowDimension.AllCharts
import RicciFlow.CheegerNaber2015.RegularityScale.Einstein.StratifiedTube
import RicciFlow.CheegerNaber2015.RegularityScale.SectionSeven.RescaledTube

/-! Uniform subcritical bounds for tubes of the original harmonic-radius sublevel sets. -/
noncomputable section
open Set Manifold MeasureTheory Metric
open scoped Topology ContDiff Manifold ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Curvature Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Integral.Measure Tensor0SBundle HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- The positive uniform chart radius gives a tube estimate with every finite
positive exponent in positive dimension at most three. -/
theorem exists_low_dimensional_harmonic_radius_tubes {n : ℕ} (hn : 0 < n) (hn₃ : n ≤ 3)
    {v s : ℝ} (hv : 0 < v) (hs : 0 < s) :
    ∃ B > 0, ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)]
      [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 n) M)
      (_hg : RiemannianMetricComplete g) (p : M),
      (∀ y, Real.sqrt (normSq0S g y 2 (metricRicciAt g y)) ≤ ((n - 1 : ℕ) : ℝ)) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v ≤ (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g p 1) →
      ∀ r : ℝ, 0 < r → r ≤ 1 → riemannianVolumeMeasure (𝓡 n) M g (riemannianTube g r
        (riemannianBallOf g p 1 ∩ {x | ellipticHarmonicRadius g (1 / 2) 2 x ≤ ENNReal.ofReal r})) ≤
        ENNReal.ofReal B * ENNReal.ofReal (r ^ s) := by
  obtain ⟨b, hb, _, H⟩ := exists_uniform_harmonic_chart_of_dimension_le_three hn hn₃ hv
  let V := max 1 (radiusTwoVolumeUpper n)
  have hV : 0 < V := zero_lt_one.trans_le (le_max_left ..)
  let A := V / b ^ s
  have hbs := Real.rpow_pos_of_pos hb s
  refine ⟨A, div_pos hV hbs, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvB r hr hr1
  let μ := riemannianVolumeMeasure (𝓡 n) M g
  let U := riemannianBallOf g p 1
  let S := U ∩ {x | ellipticHarmonicRadius g (1 / 2) 2 x ≤ ENNReal.ofReal r}
  change μ (riemannianTube g r S) ≤ _
  by_cases hrb : r < b
  · have hempty : riemannianTube g r S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro z ⟨x, hx, _⟩
      have h := (H M g hg p hRic hvB x hx.1).le_radius.trans hx.2
      exact ((ENNReal.ofReal_lt_ofReal_iff hb).mpr hrb).not_ge h
    simp [hempty]
  · have hunit : μ (riemannianTube g 1 U) ≤ ENNReal.ofReal (radiusTwoVolumeUpper n) := by
      let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
      let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
      let := g.toPseudoMetricSpace
      let := MetricSpace.ofT0PseudoMetricSpace M
      let := hg.properSpace_toPseudoMetricSpace
      apply volume_unitTube_unitBall_le (by omega) g hg p
      intro z
      simpa only [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] using hRic z
    have hBr : V ≤ A * r ^ s := calc
      _ = A * b ^ s := by dsimp [A]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb.le (le_of_not_gt hrb) hs.le)
        (div_pos hV hbs).le
    apply (measure_mono (show riemannianTube g r S ⊆ riemannianTube g 1 U by
      rintro y ⟨x, hx, hy⟩
      exact ⟨x, hx.1, riemannianBallOf_mono g x hr1 hy⟩)).trans (hunit.trans _)
    rw [← ENNReal.ofReal_mul (div_pos hV hbs).le]
    exact ENNReal.ofReal_le_ofReal ((le_max_right ..).trans hBr)

end DifferentialGeometry
