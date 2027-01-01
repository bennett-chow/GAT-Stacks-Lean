/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.LocalVolumeRatio
import RicciFlow.Geometry.Metric.Distance.BallContainment
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness

/-! # Actual relative volumes at different centers -/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry.Metric
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Geometry.Comparison
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual equal-radius volumes at different centers satisfy the explicit
relative comparison from local Bishop--Gromov and actual ball containment.
Only the comparison ball around the second center needs the Ricci lower bound. -/
theorem cross_center_ball_volume_lower
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (x y : M) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    (hRic : ∀ z ∈ riemannianBallOf g y ((riemannianEDistOf g x y).toReal + 2 * r),
      ∀ v : TangentSpace I z, -(((Module.finrank ℝ E : ℝ) - 1) * q ^ 2) *
        g.inner z v v ≤ ricciTensor g z v v) :
    let d := (riemannianEDistOf g x y).toReal
    let μ := riemannianVolumeMeasure I M g
    Real.exp (-(q * ((Module.finrank ℝ E : ℝ) - 1) * (d + 2 * r))) *
      (r / (2 * (d + 2 * r))) ^ Module.finrank ℝ E *
      μ.real (riemannianBallOf g x r) ≤ μ.real (riemannianBallOf g y r) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  dsimp only
  let d := (riemannianEDistOf g x y).toReal
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hcenter : x ∈ riemannianBallOf g y (d + r) := by
    change riemannianEDistOf g y x < ENNReal.ofReal (d + r)
    rw [riemannianEDistOf_comm]
    rw [← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g x y)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by dsimp only [d]; linarith)
  have hsub : riemannianBallOf g x r ⊆ riemannianBallOf g y (d + 2 * r) := by
    have hh := ball_subset_of_center_mem g y x (by positivity : 0 ≤ d + r) hr.le hcenter
    simpa only [show d + r + r = d + 2 * r by ring] using hh
  have hvol : (riemannianVolumeMeasure I M g).real (riemannianBallOf g x r) ≤
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g y (d + 2 * r)) :=
    ENNReal.toReal_mono (RicciFlow.Geometry.Integration.riemannianBall_volume_ne_top
      g hc y (d + 2 * r)) (measure_mono hsub)
  have hh := (local_ball_volume_ratio_real g hc y hq hr (by linarith : r ≤ d + 2 * r)
    hRic).2.2
  exact (mul_le_mul_of_nonneg_left hvol (by positivity)).trans hh

/-- The same actual comparison in upper-bound form, with every ball volume
proved finite before passing to real values. -/
theorem cross_center_ball_volume_upper
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (x y : M) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    (hRic : ∀ z ∈ riemannianBallOf g y ((riemannianEDistOf g x y).toReal + 2 * r),
      ∀ v : TangentSpace I z, -(((Module.finrank ℝ E : ℝ) - 1) * q ^ 2) *
        g.inner z v v ≤ ricciTensor g z v v) :
    let d := (riemannianEDistOf g x y).toReal
    let μ := riemannianVolumeMeasure I M g
    μ.real (riemannianBallOf g x r) ≤
      Real.exp (q * ((Module.finrank ℝ E : ℝ) - 1) * (d + 2 * r)) *
      (2 * (d + 2 * r) / r) ^ Module.finrank ℝ E * μ.real (riemannianBallOf g y r) := by
  dsimp only
  let d := (riemannianEDistOf g x y).toReal
  have hR : 0 < d + 2 * r := by dsimp only [d]; positivity
  have hh := cross_center_ball_volume_lower g hc hn x y hq hr hRic
  dsimp only at hh
  have hm := mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ Real.exp (q * ((Module.finrank ℝ E : ℝ) - 1) * (d + 2 * r)) *
      (2 * (d + 2 * r) / r) ^ Module.finrank ℝ E)
  have hcancel : (Real.exp (q * ((Module.finrank ℝ E : ℝ) - 1) * (d + 2 * r)) *
      (2 * (d + 2 * r) / r) ^ Module.finrank ℝ E) *
      (Real.exp (-(q * ((Module.finrank ℝ E : ℝ) - 1) * (d + 2 * r))) *
      (r / (2 * (d + 2 * r))) ^ Module.finrank ℝ E) = 1 := by
    rw [mul_mul_mul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
      ← mul_pow]
    field_simp
    rw [one_pow]
  calc
    _ = (Real.exp (q * ((Module.finrank ℝ E : ℝ) - 1) * (d + 2 * r)) *
        (2 * (d + 2 * r) / r) ^ Module.finrank ℝ E) *
        (Real.exp (-(q * ((Module.finrank ℝ E : ℝ) - 1) * (d + 2 * r))) *
        (r / (2 * (d + 2 * r))) ^ Module.finrank ℝ E *
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g x r)) := by
      rw [← mul_assoc, hcancel, one_mul]
    _ ≤ _ := hm

end RicciFlow.Geometry.Comparison
