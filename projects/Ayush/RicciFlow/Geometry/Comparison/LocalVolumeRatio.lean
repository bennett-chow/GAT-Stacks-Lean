/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.LocalBallRatio
import RicciFlow.Geometry.Integration.BallVolume

/-! # Local relative ball volume with the exact real-dimensional coefficient -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry.Integration DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Comparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Exact local Ricci-lower-bound ball comparison, retaining extended
nonnegative volume and the real dimension n-1 in the stated coefficient.
The q=0 and equal-radius cases are included. -/
theorem local_ball_volume_ratio
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    (p : M) {q r R : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hrR : r ≤ R)
    (hRic : ∀ y ∈ riemannianBallOf g p R, ∀ v : TangentSpace I y,
      -(((Module.finrank ℝ E : ℝ) - 1) * q ^ 2) * g.inner y v v ≤
        ricciTensor (I := I) g y v v) :
    ENNReal.ofReal (Real.exp (-(q * ((Module.finrank ℝ E : ℝ) - 1) * R)) *
      (r / (2 * R)) ^ Module.finrank ℝ E) *
      riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p R) ≤
      riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r) := by
  have hn : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hdim : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) = (Module.finrank ℝ E : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have h := riemannianBallOf_volume_ratio_ge_of_ricci_lower g hcomplete p hq hr hrR
      (by simpa only [hdim] using hRic)
  simpa only [hdim] using h

/-- The same inequality for real ball volumes. Both volumes are proved
finite before applying toReal; no infinite volume is silently replaced by zero. -/
theorem local_ball_volume_ratio_real
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    (p : M) {q r R : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hrR : r ≤ R)
    (hRic : ∀ y ∈ riemannianBallOf g p R, ∀ v : TangentSpace I y,
      -(((Module.finrank ℝ E : ℝ) - 1) * q ^ 2) * g.inner y v v ≤
        ricciTensor (I := I) g y v v) :
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    μ (riemannianBallOf g p R) ≠ ⊤ ∧ μ (riemannianBallOf g p r) ≠ ⊤ ∧
      Real.exp (-(q * ((Module.finrank ℝ E : ℝ) - 1) * R)) *
        (r / (2 * R)) ^ Module.finrank ℝ E * (μ (riemannianBallOf g p R)).toReal ≤
        (μ (riemannianBallOf g p r)).toReal := by
  have hRf := riemannianBall_volume_ne_top g hcomplete p R
  have hrf := riemannianBall_volume_ne_top g hcomplete p r
  refine ⟨hRf, hrf, ?_⟩
  have h := ENNReal.toReal_mono hrf (local_ball_volume_ratio g hcomplete p hq hr hrR hRic)
  have hR : 0 < R := hr.trans_le hrR
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h

end RicciFlow.Geometry.Comparison
