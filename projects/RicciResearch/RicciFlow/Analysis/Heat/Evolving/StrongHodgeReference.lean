/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.StrongHodgeSolution
import RicciFlow.Analysis.Heat.Evolving.StrongCovariantHeatReference

/-! Canonical reference change is invertible on strong solution pairs, and
therefore preserves unique solvability of the actual geometric equation. -/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open RicciFlow.Analysis.Sobolev RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private theorem metricChange_inverse (q q' : SmoothRiemannianMetric I M) (n : ℕ) (T : ℝ)
    (p : timeH1 (TensorHs q 0 1 (n : ℝ)) T ×
      timeL2 (TensorHs q 0 1 ((n + 2 : ℕ) : ℝ)) T) :
    strongHodgeMetricChange q' q n T (strongHodgeMetricChange q q' n T p) = p :=
  (strongCovariantMetricChangeEquiv q q' 1 n T).left_inv p

/-- The canonical change of reference metric is an equivalence on the pair
of strong representatives; its inverse is the reverse metric change. -/
def strongHodgeMetricChangeEquiv (q q' : SmoothRiemannianMetric I M) (n : ℕ) (T : ℝ) :
    (timeH1 (TensorHs q 0 1 (n : ℝ)) T × timeL2 (TensorHs q 0 1 ((n + 2 : ℕ) : ℝ)) T) ≃
      (timeH1 (TensorHs q' 0 1 (n : ℝ)) T × timeL2 (TensorHs q' 0 1 ((n + 2 : ℕ) : ℝ)) T) :=
  strongCovariantMetricChangeEquiv q q' 1 n T

/-- Unique solvability is independent of the smooth reference metric. The
initial datum is transported by identity on the underlying geometric field. -/
theorem existsUnique_strongHodgeSolution_changeReference_iff
    (q q' : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (n : ℕ) (T : ℝ) (u0 : TensorHs q 0 1 ((n + 1 : ℕ) : ℝ)) :
    (∃! p, IsStrongHodgeSolution q g n T u0 p) ↔
      ∃! p, IsStrongHodgeSolution q' g n T
        (covariantHsMetricEquiv q q' 1 (n + 1) u0) p := by
  apply (strongHodgeMetricChangeEquiv q q' n T).existsUnique_congr
  intro p
  constructor
  · exact fun hp => hp.changeReference q'
  · intro hp
    have h := hp.changeReference q
    change IsStrongHodgeSolution q g n T
      (covariantHsMetricEquiv q' q 1 (n + 1) (covariantHsMetricEquiv q q' 1 (n + 1) u0))
      (strongHodgeMetricChange q' q n T (strongHodgeMetricChange q q' n T p)) at h
    rw [metricChange_inverse, ← covariantHsMetricEquiv_symm,
      ContinuousLinearEquiv.symm_apply_apply] at h
    exact h

end RicciFlow.Analysis.Heat
