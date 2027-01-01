/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Comparison.MovingBallAverages
import DifferentialGeometry.Geometry.Metric.Distance.Topology

/-! Relative growth of actual metric closed balls on a complete smooth manifold. -/

noncomputable section
open Manifold MeasureTheory Set Metric
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Integral.Measure BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Canonical metric closed balls satisfy the explicit relative volume
bound. Positivity of the radii allows removal of their volume-null spheres. -/
theorem closedBall_volume_le_scaledRicci_power (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) {δ : ℝ} (hδ : 0 ≤ δ)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (x : M) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    letI : MeasurableSpace M := borel M
    riemannianVolumeMeasure I M g (closedBall x R) ≤
      ENNReal.ofReal (Real.exp (δ * ((Module.finrank ℝ E : ℝ) - 1) * R) *
        (R / r) ^ Module.finrank ℝ E) *
      riemannianVolumeMeasure I M g (closedBall x r) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : MeasurableSpace M := borel M
  have he (y z : M) : edist y z = riemannianEDistOf g y z := rfl
  have hclosed {t : ℝ} (ht : 0 ≤ t) :
      closedBall x t = riemannianClosedBallOf g x t := by
    ext y
    change dist y x ≤ t ↔ riemannianEDistOf g x y ≤ ENNReal.ofReal t
    rw [← he, edist_comm, edist_dist, ENNReal.ofReal_le_ofReal_iff ht]
  have hvol {t : ℝ} (ht : 0 < t) :
      riemannianVolumeMeasure I M g (closedBall x t) =
        riemannianVolumeMeasure I M g (riemannianBallOf g x t) := by
    rw [hclosed ht.le]
    exact riemannianClosedBallOf_volume_eq_ball g hg x ht
  rw [hvol (hr.trans_le hrR), hvol hr]
  exact ball_volume_le_scaledRicci_power g hg hδ hRic x hr hrR

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
