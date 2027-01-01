/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CanonicalRebaseAtPole
import DifferentialGeometry.Geometry.Metric.Convergence.Scaling
import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCross
import DifferentialGeometry.Geometry.Metric.PullbackScaling

/-! # Fixed spatial and parabolic normalization of a comparison metric -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The fixed pole diffeomorphism is inverted before the metric is rescaled. -/
def closedMovingBallNormalizeMetric (c : ℝ) (hc : 0 < c) (Φ : M ≃ₘ⟮I, I⟯ M)
    (h : SmoothRiemannianMetric I M) : SmoothRiemannianMetric I M :=
  scaleMetric c⁻¹ (inv_pos.mpr hc) (Diffeomorph.pullbackMetricCross h Φ.symm)

omit [SigmaCompactSpace M] in
theorem closedMovingBall_normalize_scaled_pullback (c : ℝ) (hc : 0 < c)
    (Φ : M ≃ₘ⟮I, I⟯ M) (h : SmoothRiemannianMetric I M) :
    closedMovingBallNormalizeMetric c hc Φ
      (scaleMetric c hc (Diffeomorph.pullbackMetric h Φ)) = h := by
  unfold closedMovingBallNormalizeMetric
  rw [Diffeomorph.pullbackMetricCross_scaleMetric]
  simp only [Diffeomorph.pullbackMetricCross_eq_pullbackMetric,
    Diffeomorph.pullbackMetric_trans, Diffeomorph.symm_trans_self,
    Diffeomorph.pullbackMetric_refl]
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  simp only [scaleMetric_inner]
  rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

/-- Relative jets acquire only the explicit constant c^(k/2). This permits a
separate convergence tolerance for each of the finitely many strips. -/
theorem closedMovingBall_normalized_relative_jet
    (c : ℝ) (hc : 0 < c) (Φ : M ≃ₘ⟮I, I⟯ M)
    (h g : SmoothRiemannianMetric I M) (k : ℕ) (x : M) :
    metricDerivNorm k (closedMovingBallNormalizeMetric c hc Φ h)
      (closedMovingBallNormalizeMetric c hc Φ g)
      (closedMovingBallNormalizeMetric c hc Φ g) x =
      Real.sqrt (c ^ k) * metricDerivNorm k h g g (Φ.symm x) := by
  unfold closedMovingBallNormalizeMetric
  rw [metricDerivNorm_scale_all, metricDerivNorm_pullbackCross, inv_inv]

/-- Every dyadic strip has exactly the same normalized canonical metric. -/
theorem closedMovingBall_normalized_canonical_metric
    [I.Boundaryless] [T2Space (TangentBundle I M)] [ConnectedSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (c : ℝ) (hc : 0 < c)
    {s : ℝ} (hs : s < 1) :
    closedMovingBallNormalizeMetric c hc (canonicalPoleDiffeomorph hn (1-c))
      (scalarCanonicalMetric hn (1-c+c*s)) = scalarCanonicalMetric hn s := by
  have hm := scalarCanonicalMetric_rebase hn (a := 1-c) (b := s) (by linarith) hs
  have he : 1 - (1-c) = c := by ring
  simp only [he] at hm
  rw [hm, closedMovingBall_normalize_scaled_pullback]

end RicciFlow.VolumeDichotomy
