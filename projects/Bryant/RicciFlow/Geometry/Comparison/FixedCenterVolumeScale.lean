/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.LocalVolumeRatio
import RicciFlow.Analysis.Parabolic.Moser.BallVolumeNormalization

/-! # Actual fixed-center small-ball volume normalization -/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Geometry.Comparison
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual inverse small-ball volume is controlled by one fixed base-ball
volume. Positivity and finiteness are established from the geometry. -/
theorem inverse_ball_volume_at_small_radius
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (p : M) {q r R : ℝ}
    (hq : 0 ≤ q) (hr : 0 < r) (hrR : r ≤ R)
    (hRic : ∀ z ∈ riemannianBallOf g p R, ∀ v : TangentSpace I z,
      -(((Module.finrank ℝ E : ℝ) - 1) * q ^ 2) * g.inner z v v ≤ ricciTensor g z v v) :
    1 / (riemannianVolumeMeasure I M g).real (riemannianBallOf g p r) ≤
      (Real.exp (q * ((Module.finrank ℝ E : ℝ) - 1) * R) * (2 * R) ^ Module.finrank ℝ E /
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g p R)) /
          r ^ Module.finrank ℝ E := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hR : 0 < R := hr.trans_le hrR
  have hv (ρ : ℝ) (hρ : 0 < ρ) :
      0 < (riemannianVolumeMeasure I M g).real (riemannianBallOf g p ρ) :=
    RicciFlow.Analysis.Parabolic.riemannian_ball_volume_pos_of_compact_enclosure
      g p hρ le_rfl (hc.closedEBall_isCompact p ρ)
  have hVR := hv R hR
  have hl := (local_ball_volume_ratio_real g hc p hq hr hrR hRic).2.2
  have he : 1 / (Real.exp (-(q * ((Module.finrank ℝ E : ℝ) - 1) * R)) *
      (r / (2 * R)) ^ Module.finrank ℝ E *
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g p R)) =
      (Real.exp (q * ((Module.finrank ℝ E : ℝ) - 1) * R) * (2 * R) ^ Module.finrank ℝ E /
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g p R)) /
          r ^ Module.finrank ℝ E := by
    rw [Real.exp_neg, div_pow]
    field_simp
  rw [← he]
  exact one_div_le_one_div_of_le (by positivity) hl

/-- At parabolic radius sqrt(tau), the spatial dimension becomes precisely
the time exponent n/2, including odd dimensions. -/
theorem inverse_sqrt_radius_power (n : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    1 / (Real.sqrt τ) ^ n = τ ^ (-(n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hτ.le, one_div, ← Real.rpow_neg hτ.le]
  congr 1
  ring

end RicciFlow.Geometry.Comparison
