/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Einstein.EuclideanCriterion
import RicciFlow.CheegerNaber2015.EffectiveRegularity.EuclideanTolerance
import RicciFlow.CheegerNaber2015.RegularityScale.SectionSeven.LowDimension

/-! # Einstein curvature-scale conclusion in Theorem 6.1 and equation (6.4) -/

noncomputable section
open Set Filter Manifold Metric MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry
open Geometry.Curvature Geometry.Riemannian Integral.Measure Tensor0SBundle HarmonicRadius

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- The Einstein assertion of Theorem 6.1, for every positive splitting rank at least n−3.
The same tolerance controls the Ricci norm and the unnormalized GH distance at radius two.
The upper bound one is obtained on the whole original curvature ball. -/
theorem exists_einstein_unit_regularityScale_of_codimension_three_ball {n k : ℕ} (hn : 3 ≤ n)
    (hk : n - 3 ≤ k + 1) {v : ℝ} (hv : 0 < v) :
    ∃ ε > 0, ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)]
      [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 n) M)
      (hg : RiemannianMetricComplete g) (p : M) (c : ℝ), HasEinsteinConstantOn g univ c →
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
        regularityScale g p = 1 := by
  obtain ⟨d, hd, HC⟩ := exists_einstein_curvature_tolerance_of_euclidean_closedBall.{0}
    (by omega : 2 ≤ n)
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨a, ha, HA⟩ := exists_euclidean_closedBall_tolerance_of_codimension_three_model hn hk hv hd
  let ε := min 1 (min d a)
  have he : 0 < ε := lt_min zero_lt_one (lt_min hd ha)
  have he1 : ε ≤ 1 := min_le_left ..
  have hed : ε ≤ d := (min_le_right ..).trans (min_le_left ..)
  have hea : ε ≤ a := (min_le_right ..).trans (min_le_right ..)
  refine ⟨ε, he, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p c hE hRic
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  let := Manifold.metrizableSpace (𝓡 n) M
  let := g.toPseudoMetricSpace
  let := MetricSpace.ofT0PseudoMetricSpace M
  let := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvol Z _ _ hgh
  have hs : IsQuantitativelySymmetric (k + 1) a 2 p :=
    ⟨Z, inferInstance, inferInstance, hgh.trans_le (by change ε ≤ a * (2 : ℝ); linarith)⟩
  have hdim : (1 : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast (show 1 ≤ n-1 by omega)
  have hB := HA M g hg p (fun z => (hRic z).trans (he1.trans hdim)) hvol hs
  have hK := HC M g hg p c hE (fun z => (hRic z).trans hed) hB
  apply le_antisymm (regularityScale_le_one _ _) ((le_regularityScale_iff g p zero_lt_one).mpr ?_)
  refine ⟨le_rfl, fun y hy => ?_⟩
  rw [riemannianBallOf_eq_toPseudoMetricSpace_ball] at hy
  have hy' : y ∈ closedBall p (3 / 2 : ℝ) :=
    closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 3/2) (ball_subset_closedBall hy)
  simpa only [one_pow, div_one] using (hK y hy').le

end DifferentialGeometry
