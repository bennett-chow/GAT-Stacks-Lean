/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.EffectiveRegularity.UnitScale.Euclidean
import RicciFlow.CheegerNaber2015.EffectiveRegularity.Einstein

/-! Unit harmonic and Einstein regularity scales at the original marked point. -/
noncomputable section
open Set Manifold Metric MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry
open Geometry.Curvature Geometry.Riemannian Integral.Measure Tensor0SBundle HarmonicRadius
universe u
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- Theorem 6.1 at positive splitting rank at least n−3. One tolerance gives both conclusions. -/
theorem exists_unit_harmonic_and_einstein_scales_of_codimension_three_ball {n k : ℕ} (hn : 3 ≤ n)
    (hk : n - 3 ≤ k + 1) {v : ℝ} (hv : 0 < v) :
    ∃ ε > 0, ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)]
      [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 n) M)
      (hg : RiemannianMetricComplete g) (p : M),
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
        ghDistClosedBalls p (SplitCone.vertex : SplitCone (k + 1) Z) 2 < ε →
        HasEllipticChart g (1 / 2) 2 p 1 ∧ 1 ≤ harmonicRadius g p ∧
          ∀ c : ℝ, HasEinsteinConstantOn g univ c → regularityScale g p = 1 := by
  obtain ⟨h, hh, hchart⟩ := exists_unit_elliptic_chart_of_euclidean_twoBall.{0} (by omega : 2 ≤ n)
  obtain ⟨a, ha, HA⟩ := exists_euclidean_closedBall_tolerance_of_codimension_three_model hn hk hv hh
  obtain ⟨d, hd, HD⟩ := exists_einstein_unit_regularityScale_of_codimension_three_ball hn hk hv
  let ε := min 1 (min a (min h d))
  have he : 0 < ε := lt_min zero_lt_one (lt_min ha (lt_min hh hd))
  have he1 : ε ≤ 1 := min_le_left ..
  have hea : ε ≤ a := (min_le_right ..).trans (min_le_left ..)
  have heh : ε ≤ h := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have hed : ε ≤ d := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  refine ⟨ε, he, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  let := Manifold.metrizableSpace (𝓡 n) M
  let := g.toPseudoMetricSpace
  let := MetricSpace.ofT0PseudoMetricSpace M
  let := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvol Z _ _ H
  have hs : IsQuantitativelySymmetric (k + 1) a 2 p :=
    ⟨Z, inferInstance, inferInstance, H.trans_le (by change ε ≤ a * (2 : ℝ); linarith)⟩
  have hdim : (1 : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast (show 1 ≤ n-1 by omega)
  have hB := HA M g hg p (fun z => (hRic z).trans (he1.trans hdim)) hvol hs
  have hc := hchart M g hg p (fun z => (hRic z).trans heh) hB
  exact ⟨hc, by simpa using hc.le_radius.trans (ellipticHarmonicRadius_le g (1 / 2) 2 p),
    fun c hE => HD M g hg p c hE (fun z => (hRic z).trans hed) hvol Z (H.trans_le hed)⟩

end DifferentialGeometry
