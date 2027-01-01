/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Integration.CompactBallVolume
import RicciFlow.Geometry.Metric.Family.CompactVolumeDomination
import RicciFlow.Analysis.Heat.GaussianMass
import DifferentialGeometry.Geometry.Metric.Distance.Topology

/-! # Uniform reference-distance Gaussian mass for actual evolving volume -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Bundle Manifold
open scoped ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Integration RicciFlow.Analysis.Integration HeatKernel
namespace RicciFlow.Geometry.Metric.Family
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The Gaussian uses the actual fixed reference Riemannian distance and the
original real dimension. It is independent of the evolving volume slice. -/
def riemannianGaussian (q : SmoothRiemannianMetric I M) (c h : ℝ) (x y : M) : ℝ :=
  h ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
    Real.exp (-(riemannianEDistOf q x y).toReal ^ 2 / (c * h))

/-- A compact locally smooth family has one finite mass bound for the actual
reference-distance Gaussian, uniform in pole, slice time and positive gap. -/
theorem LocallySmoothOn.exists_uniform_gaussian_mass_bound
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : LocallySmoothOn g J) (hJ : IsCompact J) (q : SmoothRiemannianMetric I M)
    {c T : ℝ} (hc : 0 < c) (_hT : 0 < T) :
    ∃ A ≥ 1, ∀ t ∈ J, ∀ h : ℝ, 0 < h → h ≤ T → ∀ p : M,
      (∫⁻ x, ENNReal.ofReal (riemannianGaussian q c h p x)
        ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) ≤ ENNReal.ofReal A ∧
      (∫⁻ x, ENNReal.ofReal (riemannianGaussian q c h x p)
        ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) ≤ ENNReal.ofReal A := by
  let : PseudoMetricSpace M := q.toPseudoMetricSpace
  obtain ⟨C, hC, hball⟩ := exists_uniform_ball_volume_upper_bound q
  obtain ⟨D, hD, hdom⟩ := hg.exists_volume_dominating_constant hJ q
  let B := gaussianGrowthBound (Module.finrank ℝ E) (D * C) 0 c (Real.sqrt T)
  refine ⟨max B 1, le_max_right _ _, fun t ht h hh hhT p => ?_⟩
  have hb (r : ℝ) (hr : 0 < r) :
      riemannianVolumeMeasure (I := I) (M := M) (g t) (Metric.ball p r) ≤
        ENNReal.ofReal (D * C * r ^ Module.finrank ℝ E) := by
    have he : Metric.ball p r = riemannianBallOf q p r := by
      ext x
      change dist x p < r ↔ edist p x < ENNReal.ofReal r
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg]
      rw [dist_comm]
    rw [he]
    calc
      _ ≤ ENNReal.ofReal D * riemannianVolumeMeasure (I := I) (M := M) q
          (riemannianBallOf q p r) := (hdom t ht) _
      _ ≤ ENNReal.ofReal D * ENNReal.ofReal (C * r ^ Module.finrank ℝ E) :=
        mul_le_mul le_rfl (hball p r hr) bot_le bot_le
      _ = _ := by rw [← ENNReal.ofReal_mul hD, mul_assoc]
  have hl := lintegral_metricGaussian_le_of_ball_growth
    (riemannianVolumeMeasure (I := I) (M := M) (g t)) p (Module.finrank ℝ E)
    (mul_nonneg hD hC) hc hh hhT hb
  have hr := lintegral_metricGaussian_right_le_of_ball_growth
    (riemannianVolumeMeasure (I := I) (M := M) (g t)) p (Module.finrank ℝ E)
    (mul_nonneg hD hC) hc hh hhT hb
  have hBA : ENNReal.ofReal B ≤ ENNReal.ofReal (max B 1) :=
    ENNReal.ofReal_le_ofReal (le_max_left _ _)
  exact ⟨hl.trans hBA, hr.trans hBA⟩

end RicciFlow.Geometry.Metric.Family
