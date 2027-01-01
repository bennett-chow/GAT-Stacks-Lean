/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.MeasureTheory.RelativeMassRatio
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalVolumeRatio
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability

/-! Restricting normalized measures under actual local Ricci comparison. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Vanishing mass normalized by actual Riemannian volume on a larger ball
passes to every smaller concentric positive-radius ball. The measures may be
singular with respect to volume; no noncollapse assumption is used. -/
theorem tendsto_normalized_ball_measure_zero_of_larger_ball
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q r R : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hrR : r ≤ R)
    (hRic : ∀ᶠ i in atTop, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) R)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    ∀ ν : ∀ i, Measure (M i),
      (∀ᶠ i in atTop, ν i (riemannianBallOf (g i) (o i) R) ≠ (⊤ : ℝ≥0∞)) →
      Tendsto (fun i => (ν i).real (riemannianBallOf (g i) (o i) R) /
        (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) R))
        atTop (𝓝 0) →
      Tendsto (fun i => (ν i).real (riemannianBallOf (g i) (o i) r) /
        (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) r))
        atTop (𝓝 0) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro ν hν hlim
  apply tendsto_measureReal_div_zero_of_larger_set ν
    (fun i => riemannianVolumeMeasure I (M i) (g i))
    (fun i => riemannianBallOf (g i) (o i) r)
    (fun i => riemannianBallOf (g i) (o i) R)
    (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) R /
      hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r) ?_ hlim
  filter_upwards [hRic, hν] with i hi hνi
  exact ⟨riemannianBallOf_mono (g i) (o i) hrR,
    (riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i) hr).1,
    (riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i) (hr.trans_le hrR)).2,
    hνi, riemannianBallOf_volume_le_hyperbolic_ratio (g i) (hg i) (o i) hq hr hrR hi⟩
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
