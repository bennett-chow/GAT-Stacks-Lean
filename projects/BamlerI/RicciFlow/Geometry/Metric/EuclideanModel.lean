/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Metric.PullbackCompleteness
import DifferentialGeometry.Geometry.Measure.Area.ManifoldEuclidean
import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Pullback
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# A genuine Euclidean metric model

The witness is a global smooth metric isometry to Euclidean space, not merely
vanishing curvature. This distinction is needed for Euclidean ball volumes.
The source manifold may have any finite-dimensional boundaryless model.
-/

set_option autoImplicit false
noncomputable section
open Bundle Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Geometry.Metric
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- A global metric identification with actual Euclidean space. -/
structure EuclideanMetricModel (g : SmoothRiemannianMetric I M) (n : ℕ) where
  /-- The actual global smooth identification with Euclidean space. -/
  equiv : M ≃ₘ⟮I, 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n)
  /-- The metric is the pullback of the standard Euclidean metric. -/
  metric_eq : Diffeomorph.pullbackMetricCross euclideanMetric equiv = g

namespace EuclideanMetricModel
variable {g : SmoothRiemannianMetric I M} {n : ℕ}

omit [I.Boundaryless] in
/-- The full curvature norm of a genuine Euclidean model vanishes. -/
theorem curvature_zero (h : EuclideanMetricModel g n) (x : M) :
    curvDerivNorm 0 g x = 0 := by
  rw [← h.metric_eq,
    PDE.RicciFlow.Perelman.KappaSolutions.curvDerivNorm_pullbackMetricCross]
  change Real.sqrt (normSq0S euclideanMetric (h.equiv x) 4
    (metricRm04At euclideanMetric (h.equiv x))) = 0
  rw [euclideanMetric_metricRm04At_eq_zero,
    (normSq0S_eq_zero_iff _ _ _ _).mpr rfl, Real.sqrt_zero]

omit [I.Boundaryless] in
/-- Completeness follows from the actual Euclidean metric isometry. -/
theorem complete [SigmaCompactSpace M] (h : EuclideanMetricModel g n) :
    RiemannianMetricComplete g := by
  rw [← h.metric_eq]
  exact RiemannianMetricComplete.pullbackCross _ h.equiv euclideanMetric_complete

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The ambient Riemannian ball has the actual Euclidean n-ball volume. -/
theorem volume_ball [SigmaCompactSpace M] [NeZero n]
    (h : EuclideanMetricModel g n) (p : M) {r : ℝ} (hr : 0 < r) :
    riemannianVolumeMeasure I M g (riemannianBallOf g p r) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) * ENNReal.ofReal r ^ n := by
  rw [EuclideanSpace.volume_ball]
  let : MeasurableSpace (EuclideanSpace ℝ (Fin n)) := borel _
  let : BorelSpace (EuclideanSpace ℝ (Fin n)) := ⟨rfl⟩
  have hm : MeasurableEmbedding (h.equiv.symm : EuclideanSpace ℝ (Fin n) → M) :=
    h.equiv.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [← h.metric_eq, riemannianVolumeMeasure_pullback_cross,
    riemannianVolumeMeasure_euclideanMetric]
  erw [hm.map_apply]
  have hset : (h.equiv.symm : EuclideanSpace ℝ (Fin n) → M) ⁻¹'
      riemannianBallOf (Diffeomorph.pullbackMetricCross euclideanMetric h.equiv) p r =
      Metric.ball (h.equiv p) r := by
    ext y
    change riemannianEDistOf (Diffeomorph.pullbackMetricCross euclideanMetric h.equiv)
      p (h.equiv.symm y) < ENNReal.ofReal r ↔ y ∈ Metric.ball (h.equiv p) r
    rw [DifferentialGeometry.riemannianEDistOf_pullbackMetricCross, h.equiv.apply_symm_apply]
    change riemannianEDistOf (standardEuclideanMetric (EuclideanSpace ℝ (Fin n)))
      (h.equiv p) y < ENNReal.ofReal r ↔ _
    rw [riemannianEDistOf_standardEuclideanMetric, edist_dist,
      ENNReal.ofReal_lt_ofReal_iff hr, Metric.mem_ball, dist_comm]
  rw [hset]
  rw [InnerProductSpace.volume_ball]
  simp only [finrank_euclideanSpace, Fintype.card_fin, ENNReal.ofReal_one,
    one_pow, one_mul, mul_comm]

end EuclideanMetricModel
end RicciFlow.Geometry.Metric
