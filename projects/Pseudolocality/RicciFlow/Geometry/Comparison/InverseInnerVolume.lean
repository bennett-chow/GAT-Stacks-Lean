/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.InnerBallVolume
import RicciFlow.Analysis.Parabolic.Moser.BallVolumeNormalization

/-! # Uniform inverse ball volume in the original reference ball -/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Geometry.Comparison
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The inner-center inverse volume is bounded by the original reference
volume. The exponent may be any integer d at least the geometric dimension. -/
theorem inverse_inner_ball_volume
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g)
    (o x : M) {q r ρ : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    (hρ : 0 < ρ) (hρr : ρ ≤ r) (hx : x ∈ riemannianBallOf g o r)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * r))
      (-(((Module.finrank ℝ E : ℝ) - 1) * q ^ 2)))
    (d : ℕ) (hd : Module.finrank ℝ E ≤ d) :
    1 / (riemannianVolumeMeasure I M g).real (riemannianBallOf g x ρ) ≤
      (Real.exp (q * ((Module.finrank ℝ E : ℝ) - 1) * (5 * r / 2)) *
        (12 * r) ^ d / (riemannianVolumeMeasure I M g).real (riemannianBallOf g o r)) /
          ρ ^ d := by
  let μ := riemannianVolumeMeasure I M g
  have hV : 0 < μ.real (riemannianBallOf g o r) :=
    RicciFlow.Analysis.Parabolic.riemannian_ball_volume_pos_of_compact_enclosure
      g o hr le_rfl (hc.closedEBall_isCompact o r)
  have hl := inner_ball_volume_lower g hc o x hq hr hρ hρr hx hRic
  have hpow : (ρ / (12 * r)) ^ d ≤ (ρ / (12 * r)) ^ Module.finrank ℝ E := by
    apply pow_le_pow_of_le_one (by positivity) _ hd
    apply (div_le_one (by positivity : 0 < 12 * r)).mpr
    linarith
  have hlow : Real.exp (-(q * ((Module.finrank ℝ E : ℝ) - 1) * (5 * r / 2))) *
      (ρ / (12 * r)) ^ d * μ.real (riemannianBallOf g o r) ≤
        μ.real (riemannianBallOf g x ρ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le)
      hV.le).trans hl
  have heq : 1 / (Real.exp (-(q * ((Module.finrank ℝ E : ℝ) - 1) * (5 * r / 2))) *
      (ρ / (12 * r)) ^ d * μ.real (riemannianBallOf g o r)) =
      (Real.exp (q * ((Module.finrank ℝ E : ℝ) - 1) * (5 * r / 2)) *
        (12 * r) ^ d / μ.real (riemannianBallOf g o r)) / ρ ^ d := by
    rw [Real.exp_neg, div_pow]
    field_simp
  rw [← heq]
  exact one_div_le_one_div_of_le (by positivity) hlow

end RicciFlow.Geometry.Comparison
