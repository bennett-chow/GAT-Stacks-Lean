/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Comparison.MovingBallAverages

/-! Real relative-volume bounds for normalized energy comparisons. -/

noncomputable section
open Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Integral.Measure BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Bishop-Gromov supplies the actual finite real volume ratio. -/
theorem ball_volume_ratio_le_scaledRicci_power (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) {δ : ℝ} (hδ : 0 ≤ δ)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (o : M) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    (riemannianVolumeMeasure I M g).real (riemannianBallOf g o R) /
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g o r) ≤
      Real.exp (δ * ((Module.finrank ℝ E : ℝ) - 1) * R) *
        (R / r) ^ Module.finrank ℝ E := by
  have hR : 0 < R := hr.trans_le hrR
  have hsmall := riemannianBall_volume_ne_zero_ne_top g hg o hr
  have hsmall0 := ENNReal.toReal_pos hsmall.1 hsmall.2
  have hm := ball_volume_le_scaledRicci_power g hg hδ hRic o hr hrR
  have hfactor : 0 ≤ Real.exp (δ * ((Module.finrank ℝ E : ℝ) - 1) * R) *
      (R / r) ^ Module.finrank ℝ E := by positivity
  have hmR := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsmall.2) hm
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hfactor] at hmR
  exact (div_le_iff₀ hsmall0).mpr hmR

/-- On the curvature scale the exponential factor depends only on dimension;
the radius ratio remains explicit. -/
theorem ball_volume_ratio_le_of_curvature_scale (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) {δ : ℝ} (hδ : 0 ≤ δ)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (o : M) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hscale : δ * R ≤ 1) :
    (riemannianVolumeMeasure I M g).real (riemannianBallOf g o R) /
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g o r) ≤
      Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (R / r) ^ Module.finrank ℝ E := by
  have hR : 0 < R := hr.trans_le hrR
  have hn : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hN : 0 ≤ (Module.finrank ℝ E : ℝ) - 1 := by exact_mod_cast Nat.zero_le _
  have hexp : δ * ((Module.finrank ℝ E : ℝ) - 1) * R ≤
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]
    nlinarith only [mul_le_mul_of_nonneg_right hscale hN]
  exact (ball_volume_ratio_le_scaledRicci_power g hg hδ hRic o hr hrR).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp) (by positivity))

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
