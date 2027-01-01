/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Transformation.CenteredNormalization
import RicciFlow.Analysis.LinearAlgebra.InverseEllipsoids

/-! Actual translated inverse ellipsoid bounds at buffered family centers. -/

noncomputable section
open Set Manifold MeasureTheory Matrix
open scoped Manifold ContDiff ENNReal Matrix.Norms.Operator
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Upper volume bound for the translated inverse ellipsoid at an arbitrary
buffered family center. The coordinate center and ellipsoid radius are explicit. -/
theorem PositiveNormalizedSplittingFamily.volume_inverseEllipsoid_le_of_center_buffer
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {k : ℕ} {u : Fin k → M → ℝ} {p x : M} {R₀ δ ρ ε R d : ℝ}
    (h : IsHarmonicSplittingOnBall g u p R₀ δ)
    (F : PositiveNormalizedSplittingFamily g u x ρ ε)
    (hρR : ρ ≤ R) (hR : R ≤ 1) (hd : 0 ≤ d)
    (hxp : riemannianEDistOf g x p ≤ ENNReal.ofReal d) (hbuffer : d + R < R₀)
    (z : EuclideanSpace ℝ (Fin k)) (σ : ℝ) :
    volume ((F.matrix R).inverseEllipsoid z σ) ≤
      ENNReal.ofReal ((1 + δ) ^ k) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) σ) := by
  have hL : 0 < 1 + δ := by linarith [h.tolerance_pos]
  simpa only [inv_inv] using Matrix.volume_inverseEllipsoid_le_of_det_lower
    (F.matrix R) (inv_pos.mpr (pow_pos hL k))
    (F.det_lower_of_center_buffer hg h hρR hR hd hxp hbuffer) z σ

/-- The actual translated inverse ellipsoid has the expected dimensional
radius power, uniformly in the chosen valid matrix scale and center. -/
theorem PositiveNormalizedSplittingFamily.volume_inverseEllipsoid_le_radius_power
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {k : ℕ} {u : Fin k → M → ℝ} {p x : M} {R₀ δ ρ ε R d σ : ℝ}
    (h : IsHarmonicSplittingOnBall g u p R₀ δ)
    (F : PositiveNormalizedSplittingFamily g u x ρ ε)
    (hρR : ρ ≤ R) (hR : R ≤ 1) (hd : 0 ≤ d)
    (hxp : riemannianEDistOf g x p ≤ ENNReal.ofReal d) (hbuffer : d + R < R₀)
    (z : EuclideanSpace ℝ (Fin k)) (hσ : 0 < σ) :
    volume ((F.matrix R).inverseEllipsoid z σ) ≤
      ENNReal.ofReal ((1 + δ) ^ k * σ ^ k) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) := by
  have hh := F.volume_inverseEllipsoid_le_of_center_buffer hg h hρR hR hd hxp hbuffer z σ
  rw [Measure.addHaar_ball_of_pos volume 0 hσ, finrank_euclideanSpace] at hh
  have hL : 0 ≤ 1 + δ := by linarith [h.tolerance_pos]
  simpa only [Fintype.card_fin, ENNReal.ofReal_mul (pow_nonneg hL k), mul_assoc] using hh

end CheegerJiangNaber
