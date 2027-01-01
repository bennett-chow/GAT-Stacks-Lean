/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.StrongCovariantHeatSolution

/-! Canonical reference change is invertible on strong solution pairs, and
therefore preserves unique solvability of the actual geometric equation. -/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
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

private theorem metricChange_inverse (q q' : SmoothRiemannianMetric I M) (rank n : ℕ) (T : ℝ)
    (p : timeH1 (TensorHs q 0 rank (n : ℝ)) T ×
      timeL2 (TensorHs q 0 rank ((n + 2 : ℕ) : ℝ)) T) :
    strongCovariantMetricChange q' q rank n T
      (strongCovariantMetricChange q q' rank n T p) = p := by
  have hback (k : ℕ) (u : TensorHs q 0 rank (k : ℝ)) :
      covariantHsMetricEquiv q' q rank k (covariantHsMetricEquiv q q' rank k u) = u := by
    rw [← covariantHsMetricEquiv_symm]
    exact ContinuousLinearEquiv.symm_apply_apply _ _
  let J0 := (covariantHsMetricEquiv q q' rank n).toContinuousLinearMap
  let K0 := (covariantHsMetricEquiv q' q rank n).toContinuousLinearMap
  let J2 := (covariantHsMetricEquiv q q' rank (n + 2)).toContinuousLinearMap
  let K2 := (covariantHsMetricEquiv q' q rank (n + 2)).toContinuousLinearMap
  apply Prod.ext
  · apply timeH1.ext
    · exact hback n p.1.initial
    · apply Lp.ext
      filter_upwards [K0.coeFn_compLpL (p := 2) (μ := timeMeasure T)
          (J0.compLpL 2 (timeMeasure T) p.1.deriv),
        J0.coeFn_compLpL (p := 2) (μ := timeMeasure T) p.1.deriv] with t hK hJ
      change K0.compLpL 2 (timeMeasure T) (J0.compLpL 2 (timeMeasure T) p.1.deriv) t = _
      rw [hK, hJ]
      exact hback n (p.1.deriv t)
  · apply Lp.ext
    filter_upwards [K2.coeFn_compLpL (p := 2) (μ := timeMeasure T)
        (J2.compLpL 2 (timeMeasure T) p.2),
      J2.coeFn_compLpL (p := 2) (μ := timeMeasure T) p.2] with t hK hJ
    change K2.compLpL 2 (timeMeasure T) (J2.compLpL 2 (timeMeasure T) p.2) t = _
    rw [hK, hJ]
    exact hback (n + 2) (p.2 t)

/-- The canonical change of reference metric is an equivalence on the pair
of strong representatives; its inverse is the reverse metric change. -/
def strongCovariantMetricChangeEquiv (q q' : SmoothRiemannianMetric I M) (rank n : ℕ) (T : ℝ) :
    (timeH1 (TensorHs q 0 rank (n : ℝ)) T × timeL2 (TensorHs q 0 rank ((n + 2 : ℕ) : ℝ)) T) ≃
      (timeH1 (TensorHs q' 0 rank (n : ℝ)) T ×
        timeL2 (TensorHs q' 0 rank ((n + 2 : ℕ) : ℝ)) T) where
  toFun := strongCovariantMetricChange q q' rank n T
  invFun := strongCovariantMetricChange q' q rank n T
  left_inv := metricChange_inverse q q' rank n T
  right_inv := metricChange_inverse q' q rank n T

/-- Unique solvability is independent of the smooth reference metric. The
initial datum is transported by identity on the underlying geometric field. -/
theorem existsUnique_strongCovariantHeatSolution_changeReference_iff
    (q q' : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M) (rank : ℕ)
    (V : ℝ → TensorRSField (I := I) (M := M) ∞ rank rank)
    (n : ℕ) (T : ℝ) (u0 : TensorHs q 0 rank ((n + 1 : ℕ) : ℝ)) :
    (∃! p, IsStrongCovariantHeatSolution q g rank V n T u0 p) ↔
      ∃! p, IsStrongCovariantHeatSolution q' g rank V n T
        (covariantHsMetricEquiv q q' rank (n + 1) u0) p := by
  apply (strongCovariantMetricChangeEquiv q q' rank n T).existsUnique_congr
  intro p
  constructor
  · exact fun hp => hp.changeReference q'
  · intro hp
    have h := hp.changeReference q
    change IsStrongCovariantHeatSolution q g rank V n T
      (covariantHsMetricEquiv q' q rank (n + 1) (covariantHsMetricEquiv q q' rank (n + 1) u0))
      (strongCovariantMetricChange q' q rank n T (strongCovariantMetricChange q q' rank n T p)) at h
    rw [metricChange_inverse, ← covariantHsMetricEquiv_symm,
      ContinuousLinearEquiv.symm_apply_apply] at h
    exact h

end RicciFlow.Analysis.Heat
