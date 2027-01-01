/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Comparison.BallVolumeRatioBounds
import RicciFlow.MeasureTheory.IntegralAverageTransfer

/-! Normalized real energy comparison between concentric Ricci-controlled balls. -/

noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Integral.Measure BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The normalized energy loss is the proved volume ratio, with no absolute
noncollapse hypothesis and no assumed doubling constant. -/
theorem real_ball_average_le_of_curvature_scale (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) {δ : ℝ} (hδ : 0 ≤ δ)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (o : M) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hscale : δ * R ≤ 1)
    {F : M → ℝ} (hF0 : ∀ x, 0 ≤ F x)
    (hFi : IntegrableOn F (riemannianBallOf g o R) (riemannianVolumeMeasure I M g)) :
    (∫ x, F x ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]) ≤
      (Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (R / r) ^ Module.finrank ℝ E) *
        ∫ x, F x ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R] := by
  have hm := riemannianBall_volume_ne_zero_ne_top g hg o (hr.trans_le hrR)
  have hmass := ENNReal.toReal_pos hm.1 hm.2
  have hbound := setIntegral_mono_set hFi (Eventually.of_forall hF0)
    (Eventually.of_forall (riemannianBallOf_mono g o hrR))
  have hb := ProbabilityTheory.integral_cond_le_of_integral_le_of_volume_ratio hmass
    (by norm_num : (0 : ℝ) ≤ 1) (integral_nonneg hF0)
    (ball_volume_ratio_le_of_curvature_scale g hg hδ hRic o hr hrR hscale)
    (by simpa only [one_mul] using hbound)
  simpa only [mul_one] using hb

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
