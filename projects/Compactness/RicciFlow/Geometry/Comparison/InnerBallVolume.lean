/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.LocalVolumeRatio
import DifferentialGeometry.Geometry.Comparison.Volume.LocalRicci
import RicciFlow.Geometry.Metric.Distance.Midpoint
import RicciFlow.Geometry.Metric.Distance.BallContainment

/-! # Uniform volume at inner centers using only the original Ricci ball -/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Integration
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Geometry.Comparison
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Local Bishop--Gromov at a midpoint and then at the inner center gives a
uniform lower volume. Every comparison ball stays in the original B(o,2r). -/
theorem inner_ball_volume_lower
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g)
    (o x : M) {q r ρ : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    (hρ : 0 < ρ) (hρr : ρ ≤ r) (hx : x ∈ riemannianBallOf g o r)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * r))
      (-(((Module.finrank ℝ E : ℝ) - 1) * q ^ 2))) :
    Real.exp (-(q * ((Module.finrank ℝ E : ℝ) - 1) * (5 * r / 2))) *
      (ρ / (12 * r)) ^ Module.finrank ℝ E *
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g o r) ≤
          (riemannianVolumeMeasure I M g).real (riemannianBallOf g x ρ) := by
  let μ := riemannianVolumeMeasure I M g
  obtain ⟨m, hm, hmx⟩ := exists_common_half_ball_point g hc o x hx
  have hmo : o ∈ riemannianBallOf g m (r / 2) := by
    change riemannianEDistOf g m o < ENNReal.ofReal (r / 2)
    rw [riemannianEDistOf_comm]
    exact hm
  have hbase : riemannianBallOf g o r ⊆ riemannianBallOf g m (3 * r / 2) := by
    simpa only [show r / 2 + r = 3 * r / 2 by ring] using
      ball_subset_of_center_mem g m o (by positivity) hr.le hmo
  have hsmall : riemannianBallOf g m (r / 2) ⊆ riemannianBallOf g x r := by
    simpa only [add_halves] using
      ball_subset_of_center_mem (r := r / 2) g x m (by positivity) (by positivity) hmx
  have houter : riemannianBallOf g m (3 * r / 2) ⊆ riemannianBallOf g o (2 * r) := by
    simpa only [show r / 2 + 3 * r / 2 = 2 * r by ring] using
      ball_subset_of_center_mem (r := 3 * r / 2) g o m (by positivity) (by positivity) hm
  have hxouter : riemannianBallOf g x r ⊆ riemannianBallOf g o (2 * r) := by
    simpa only [two_mul] using ball_subset_of_center_mem g o x hr.le hr.le hx
  have h1 := (local_ball_volume_ratio_real g hc m hq (by positivity : 0 < r / 2)
    (by linarith : r / 2 ≤ 3 * r / 2) (fun y hy => hRic y (houter hy))).2.2
  have h2 := (local_ball_volume_ratio_real g hc x hq hρ hρr
    (fun y hy => hRic y (hxouter hy))).2.2
  have hVbase : μ.real (riemannianBallOf g o r) ≤
      μ.real (riemannianBallOf g m (3 * r / 2)) :=
    ENNReal.toReal_mono (riemannianBall_volume_ne_top g hc m _) (measure_mono hbase)
  have hVsmall : μ.real (riemannianBallOf g m (r / 2)) ≤
      μ.real (riemannianBallOf g x r) :=
    ENNReal.toReal_mono (riemannianBall_volume_ne_top g hc x _) (measure_mono hsmall)
  have hmid : Real.exp (-(q * ((Module.finrank ℝ E : ℝ) - 1) * (3 * r / 2))) *
      (1 / 6 : ℝ) ^ Module.finrank ℝ E * μ.real (riemannianBallOf g o r) ≤
        μ.real (riemannianBallOf g x r) := by
    have heq : (r / 2) / (2 * (3 * r / 2)) = (1 / 6 : ℝ) := by field_simp; ring
    rw [heq] at h1
    exact (mul_le_mul_of_nonneg_left hVbase (by positivity)).trans (h1.trans hVsmall)
  have hh := (mul_le_mul_of_nonneg_left hmid
    (by positivity : 0 ≤ Real.exp (-(q * ((Module.finrank ℝ E : ℝ) - 1) * r)) *
      (ρ / (2 * r)) ^ Module.finrank ℝ E)).trans h2
  have heq :
      (Real.exp (-(q * ((Module.finrank ℝ E : ℝ) - 1) * r)) *
        (ρ / (2 * r)) ^ Module.finrank ℝ E) *
      (Real.exp (-(q * ((Module.finrank ℝ E : ℝ) - 1) * (3 * r / 2))) *
        (1 / 6 : ℝ) ^ Module.finrank ℝ E) =
      Real.exp (-(q * ((Module.finrank ℝ E : ℝ) - 1) * (5 * r / 2))) *
        (ρ / (12 * r)) ^ Module.finrank ℝ E := by
    rw [mul_mul_mul_comm, ← Real.exp_add, ← mul_pow]
    congr 1
    · congr 1
      ring
    · congr 1
      ring
  rw [← mul_assoc, heq] at hh
  exact hh

end RicciFlow.Geometry.Comparison
