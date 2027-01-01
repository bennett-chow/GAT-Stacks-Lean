/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.EffectiveRegularity.LowDimension.LongInterval
import RicciFlow.CheegerNaber2015.EffectiveRegularity.LowDimension.ConeDiameter
import RicciFlow.CheegerNaber2015.RegularityScale.Einstein.SplitConeCriterion

/-! The original rank-zero cone criterion at unit harmonic scale in dimension one. -/
noncomputable section
open Set Metric Function Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
open HarmonicRadius Geometry.Riemannian Geometry.Riemannian.VolumeComparison
  Geometry.Riemannian.BonnetMyers Geometry.Curvature Tensor0SBundle Integral.Measure
universe u
local notation "E₁" => EuclideanSpace ℝ (Fin 1)

theorem exists_one_dimensional_unit_chart_of_cone {v : ℝ} (hv : 0 < v) :
    ∃ ε > 0, ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E₁ M] [IsManifold (𝓡 1) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 1) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 1) M) (hg : RiemannianMetricComplete g) (p : M),
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v ≤ (riemannianVolumeMeasure (𝓡 1) M g).real (riemannianBallOf g p 1) →
      letI : NeZero (Module.finrank ℝ E₁) := ⟨by simp⟩
      letI := Manifold.metrizableSpace (𝓡 1) M
      letI := g.toPseudoMetricSpace
      letI := MetricSpace.ofT0PseudoMetricSpace M
      letI := hg.properSpace_toPseudoMetricSpace
      ∀ (Z : Type u) [MetricSpace Z] [CompactSpace Z],
        ghDistClosedBalls p (SplitCone.vertex : SplitCone 0 Z) 2 < ε →
          HasEllipticChart g (1 / 2) 2 p 1 ∧ 1 ≤ harmonicRadius g p ∧ regularityScale g p = 1 := by
  let L := v / euclideanUnitBallVolume 1
  have hL : 0 < L := div_pos hv (euclideanUnitBallVolume_pos _)
  let s : ℝ := min 1 (L / 8)
  have hs : 0 < s := lt_min zero_lt_one (by positivity)
  let ε := s / 16
  have he : 0 < ε := by dsimp [ε]; positivity
  refine ⟨ε, he, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p
  have hRic : RicciBoundedBelow g 0 := by
    simpa using (ricciLower_of_rm g (Rm := 0) (fun x => by
      rw [metricRm04At_eq_zero_of_finrank_le_one g (by simp) x,
        (normSq0S_eq_zero_iff ..).mpr rfl, Real.sqrt_zero]))
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvol
  let : NeZero (Module.finrank ℝ E₁) := ⟨by simp⟩
  let := Manifold.metrizableSpace (𝓡 1) M
  let := g.toPseudoMetricSpace
  let := MetricSpace.ofT0PseudoMetricSpace M
  let := hg.properSpace_toPseudoMetricSpace
  intro Z _ _ hgh
  obtain ⟨a, e, hea⟩ := exists_interval_isometry_of_volume g hg hRic p hvol p hs.le
    (show 4 * s < L by linarith [show s ≤ L / 8 from min_le_right ..])
  let z : closedBall a s := ⟨a + s, by rw [mem_closedBall, Real.dist_eq]; simp [abs_of_pos hs]⟩
  let o : closedBall a s := ⟨a, mem_closedBall_self hs.le⟩
  have hz : dist (e z).val p = s := calc
    _ = dist (e z) (e o) := by change dist (e z).val p = dist (e z).val (e o).val; rw [hea]
    _ = dist z o := e.dist_eq _ _
    _ = s := by change dist (a + s) a = s; simp [abs_of_pos hs]
  have hsym : IsQuantitativelySymmetric 0 ε 2 p :=
    ⟨Z, inferInstance, inferInstance, hgh.trans_le (by change ε ≤ ε * 2; linarith)⟩
  obtain ⟨x, y, hfar⟩ := exists_dist_one_lt_of_cone_twoBall p
    (show ε ≤ 1 / 8 by dsimp [ε]; linarith [show s ≤ 1 from min_le_left ..]) hsym
    ⟨(e z).val, mem_closedBall.mpr (hz.le.trans (by linarith [show s ≤ 1 from min_le_left ..])),
      by rw [hz]; dsimp [ε]; linarith⟩
  have hc := hasEllipticChart_of_one_dimensional_diameter g hg p x y zero_lt_one hfar
  refine ⟨hc, by simpa using hc.le_radius.trans (ellipticHarmonicRadius_le g (1 / 2) 2 p), ?_⟩
  apply le_antisymm (regularityScale_le_one _ _) ((le_regularityScale_iff g p zero_lt_one).mpr ?_)
  refine ⟨le_rfl, fun y _ => ?_⟩
  unfold riemannCurvatureNorm
  rw [metricRm04At_eq_zero_of_finrank_le_one g (by simp) y,
    (normSq0S_eq_zero_iff ..).mpr rfl, Real.sqrt_zero]
  norm_num

end DifferentialGeometry
