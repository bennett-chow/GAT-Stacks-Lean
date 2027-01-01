/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Theorems.Statements

/-!
# Curvature-volume pseudolocality contracts

These propositions specify the additional theorem needed by Bamler. They do
not assert that it has been proved. Constants precede every geometric input;
the same initial radius is retained for shorter available durations.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure RicciFlow.Geometry.Flow
open scoped Manifold ContDiff ENNReal
universe u v w
namespace RicciFlow.Pseudolocality

section GeometricData
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Initial full curvature and almost Euclidean volume on one actual ball.
The volume inequality uses extended measures, without totalized `toReal`. -/
def InitialCurvatureVolume (g : SmoothRiemannianMetric I M) (p : M) (r δ : ℝ) : Prop :=
  (∀ x ∈ riemannianBallOf g p r, curvatureNorm g x ≤ 1 / r ^ 2) ∧
    ENNReal.ofReal (1 - δ) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1) *
        ENNReal.ofReal r ^ Module.finrank ℝ E ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g p r)

/-- Uniform curvature on the requested moving ball and full available time
window, including the initial slice and the included terminal slice. -/
def CurvatureVolumeEstimate (g : ℝ → SmoothRiemannianMetric I M)
    (p : M) (t₀ T r ε : ℝ) : Prop :=
  ∀ t ∈ Icc t₀ (t₀ + min T ((ε * r) ^ 2)),
    ∀ x ∈ riemannianBallOf (g t) p (ε * r),
      curvatureNorm (g t) x ≤ 1 / (ε * r) ^ 2
end GeometricData

/-- Complete curvature-volume target at dimension n, for arbitrary finite
dimensional normed models and boundaryless models with corners. -/
def CompleteCurvatureVolumePseudolocality (n : ℕ) : Prop :=
  ∃ ε δ : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < δ ∧ δ < 1 ∧
    ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (H : Type w) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
      (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M], Module.finrank ℝ E = n →
      ∀ (g : ℝ → SmoothRiemannianMetric I M) (p : M) (t₀ T r : ℝ),
        0 < T → 0 < r → IsRicciFlowOn g (Icc t₀ (t₀ + T)) →
        (∀ t ∈ Icc t₀ (t₀ + T), RiemannianMetricComplete (g t)) →
        UniformCurvatureBound g (Icc t₀ (t₀ + T)) →
        InitialCurvatureVolume (g t₀) p r δ → CurvatureVolumeEstimate g p t₀ T r ε

/-- Closed curvature-volume target. Completeness and bounded curvature must
be consequences of the actual compact smooth flow, not additional inputs. -/
def ClosedCurvatureVolumePseudolocality (n : ℕ) : Prop :=
  ∃ ε δ : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < δ ∧ δ < 1 ∧
    ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (H : Type w) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
      (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M], Module.finrank ℝ E = n →
      ∀ (g : ℝ → SmoothRiemannianMetric I M) (p : M) (t₀ T r : ℝ),
        0 < T → 0 < r → IsRicciFlowOn g (Icc t₀ (t₀ + T)) →
        InitialCurvatureVolume (g t₀) p r δ → CurvatureVolumeEstimate g p t₀ T r ε

end RicciFlow.Pseudolocality
