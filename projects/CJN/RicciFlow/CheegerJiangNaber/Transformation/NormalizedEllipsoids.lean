/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.LinearAlgebra.EuclideanMatrixVolume
import RicciFlow.CheegerJiangNaber.Transformation.InverseBounds

/-! Actual image ellipsoids of normalized splitting coordinates. -/

noncomputable section
open Set Manifold MeasureTheory Matrix
open scoped Manifold ContDiff ENNReal Matrix.Norms.Operator
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian.BonnetMyers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]

/-- Actual Euclidean image volume under any valid normalizer is bounded below
by the original differential budget. The set may be a ball or another set. -/
theorem PositiveNormalizedSplittingFamily.volume_image_lower
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {k : ℕ} {u : Fin k → M → ℝ} {p : M} {δ r ε R : ℝ}
    (h : IsHarmonicSplittingOnBall g u p 2 δ)
    (F : PositiveNormalizedSplittingFamily g u p r ε)
    (hrR : r ≤ R) (hR : R ≤ 1) (S : Set (EuclideanSpace ℝ (Fin k))) :
    ENNReal.ofReal (((1 + δ) ^ k)⁻¹) * volume S ≤
      volume ((F.matrix R).toEuclideanLin '' S) :=
  Matrix.volume_image_toEuclideanLin_lower _ (F.det_lower hg h hrR hR) S

/-- A scale-independent Euclidean ball lies inside each normalizer's image
ellipsoid. The constant remains positive also in rank zero. -/
theorem PositiveNormalizedSplittingFamily.ball_subset_image_ball
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {k : ℕ} {u : Fin k → M → ℝ} {p : M} {δ r ε R σ : ℝ}
    (h : IsHarmonicSplittingOnBall g u p 2 δ)
    (F : PositiveNormalizedSplittingFamily g u p r ε)
    (hrR : r ≤ R) (hR : R ≤ 1) :
    Metric.ball (0 : EuclideanSpace ℝ (Fin k))
        (σ / (((k : ℝ) + 1) ^ 2 * (1 + δ))) ⊆
      (F.matrix R).toEuclideanLin '' Metric.ball 0 σ := by
  have hδ : 0 < 1 + δ := by linarith [h.tolerance_pos]
  have hbound : ‖(F.matrix R)⁻¹‖ ≤ ((k : ℝ) + 1) * (1 + δ) :=
    (F.norm_inv_le hg h hrR hR).trans (by nlinarith)
  have hh := Matrix.ball_subset_image_ball_toEuclideanLin_of_inverse_norm
    (F.matrix R) (F.det_pos hrR hR).ne' (by positivity) hbound (r := σ)
  simpa only [pow_two, mul_assoc] using hh

end CheegerJiangNaber
