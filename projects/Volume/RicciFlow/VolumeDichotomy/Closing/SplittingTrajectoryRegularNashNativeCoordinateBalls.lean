/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashCoordinateBalls
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeBlowup
import RicciFlow.Bamler.MetricFlow.RegularPartDimensionBound

/-! # Uniform native coordinates for actual shrinking metric balls -/
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bamler Bamler.MetricFlow DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Analysis.Schauder
namespace RicciFlow.VolumeDichotomy.Closing
universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The coordinate-distance constant and radius are fixed before the
nearby earlier time and the shrinking metric-ball radius. Smoothness and
metric comparison are derived from the same genuine regular chart. -/
theorem regular_chart_exists_uniform_coordinate_ball_bound
    {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (φ : F.RegularChart) (p : φ.Carrier) {T : ℝ} (hT : T ∈ φ.openTimes) :
    ∃ a : ℝ, a < T ∧ a ∈ φ.times ∧
      ∃ C : ℝ, 0 < C ∧ ∃ R : ℝ, 0 < R ∧
        ∀ᶠ s in 𝓝[Icc a T] T, ∀ ρ : ℝ, 0 < ρ → ρ ≤ R →
          ∀ q ∈ riemannianBallOf (φ.metric s) p ρ,
            q ∈ (extChartAt (𝓡 φ.dim) p).source ∧
              ‖toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))
                ((extChartAt (𝓡 φ.dim) p) q) -
                regularNativeCoordinateCenter φ p‖ ≤ C * ρ := by
  obtain ⟨a, ha, haT⟩ := exists_lt_mem_times_of_mem_openTimes hI hIl φ hT
  have hfamily := φ.metricFamilySmoothOn_of_mem ha hT.1 a T haT.le le_rfl le_rfl
  have hc := hfamily.metricTensor_cont
  change Geometry.Curvature.tensor0SFamilyContinuousOnSet 2 (Icc a T)
    (fun s q => Tensor0SBundle.metricTensorField (I := 𝓡 φ.dim) (φ.metric s) q) at hc
  obtain ⟨C, hC, R, hR, hbound⟩ :=
    eventually_extChartAt_shrinking_ball_coordinate_bound φ.metric
      (show T ∈ Icc a T from ⟨haT.le, le_rfl⟩) hc p
  let e := toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))
  refine ⟨a, haT, ha, (‖e.toContinuousLinearMap‖ + 1) * C, by positivity,
    R, hR, ?_⟩
  filter_upwards [hbound] with s hs
  intro ρ hρ hρR q hq
  obtain ⟨hqsrc, hqbound⟩ := hs ρ hρ hρR q hq
  refine ⟨hqsrc, ?_⟩
  change ‖e ((extChartAt (𝓡 φ.dim) p) q) - e ((extChartAt (𝓡 φ.dim) p) p)‖ ≤ _
  rw [← map_sub]
  have hh := e.toContinuousLinearMap.le_opNorm
    ((extChartAt (𝓡 φ.dim) p) q - (extChartAt (𝓡 φ.dim) p) p)
  have hn : ‖(extChartAt (𝓡 φ.dim) p) q - (extChartAt (𝓡 φ.dim) p) p‖ ≤ C * ρ := by
    simpa only [dist_eq_norm] using hqbound
  apply hh.trans
  calc
    _ ≤ ‖e.toContinuousLinearMap‖ * (C * ρ) :=
      mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    _ ≤ (‖e.toContinuousLinearMap‖ + 1) * C * ρ := by
      nlinarith [mul_pos hC hρ]

end RicciFlow.VolumeDichotomy.Closing
