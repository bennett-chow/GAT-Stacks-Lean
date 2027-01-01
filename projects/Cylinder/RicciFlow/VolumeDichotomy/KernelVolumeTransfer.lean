/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.LocalBallRatio
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness

/-! # Bishop--Gromov transport of a retained reference ball

On a complete good slice, bounded distance from a reference ball of positive
volume gives a uniform positive lower volume ratio at each smaller scale.
This is the geometric comparison in `lem:geometric-regular`. Convergence of
tangent balls and identification of singularity tangents are separate inputs.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]

/-- A fixed positive-volume reference ball controls small ball volume at
any center a bounded distance away on a complete nonnegative-Ricci slice.
The extra unit of radius avoids any boundary convention at the outer ball. -/
theorem ball_volume_lower_of_reference_ball
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g)
    (hRic : ∀ y, ∀ v : TangentSpace I y, 0 ≤ ricciTensor g y v v)
    (z w : M) {D r₀ r : ℝ} (hD : 0 ≤ D) (hr₀ : 0 < r₀)
    (hdist : riemannianEDistOf (I := I) g z w ≤ ENNReal.ofReal D)
    (hr : 0 < r) (houter : r ≤ D + r₀ + 1) :
    ENNReal.ofReal ((r / (D + r₀ + 1)) ^ Module.finrank ℝ E) *
      riemannianVolumeMeasure I M g (riemannianBallOf g w r₀) ≤
        riemannianVolumeMeasure I M g (riemannianBallOf g z r) := by
  have hball : riemannianBallOf g w r₀ ⊆ riemannianBallOf g z (D + r₀ + 1) := by
    intro y hy
    change riemannianEDistOf (I := I) g z y < ENNReal.ofReal (D + r₀ + 1)
    calc
      _ ≤ riemannianEDistOf (I := I) g z w + riemannianEDistOf (I := I) g w y :=
        riemannianEDistOf_triangle g z w y
      _ ≤ ENNReal.ofReal D + ENNReal.ofReal r₀ := add_le_add hdist hy.le
      _ = ENNReal.ofReal (D + r₀) := (ENNReal.ofReal_add hD hr₀.le).symm
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  calc
    _ ≤ ENNReal.ofReal ((r / (D + r₀ + 1)) ^ Module.finrank ℝ E) *
        riemannianVolumeMeasure I M g (riemannianBallOf g z (D + r₀ + 1)) :=
      mul_le_mul' le_rfl (measure_mono hball)
    _ ≤ _ := riemannianBallOf_volume_ratio_ge_of_ricci_nonneg g hc z hr houter
      (fun y _ v => hRic y v)

/-- The same lower bound in scale-invariant ratio form, with the actual
Riemannian volume measure and actual intrinsic balls. -/
theorem ball_volume_power_ratio_lower_of_reference_ball
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g)
    (hRic : ∀ y, ∀ v : TangentSpace I y, 0 ≤ ricciTensor g y v v)
    (z w : M) {D r₀ r : ℝ} (hD : 0 ≤ D) (hr₀ : 0 < r₀)
    (hdist : riemannianEDistOf (I := I) g z w ≤ ENNReal.ofReal D)
    (hr : 0 < r) (houter : r ≤ D + r₀ + 1) :
    riemannianVolumeMeasure I M g (riemannianBallOf g w r₀) /
        ENNReal.ofReal ((D + r₀ + 1) ^ Module.finrank ℝ E) ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g z r) /
        ENNReal.ofReal (r ^ Module.finrank ℝ E) := by
  have h := ball_volume_lower_of_reference_ball g hc hRic z w hD hr₀ hdist hr houter
  rw [div_pow, ENNReal.ofReal_div_of_pos (pow_pos (by linarith) _)] at h
  apply (ENNReal.le_div_iff_mul_le (Or.inl ((ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne'))
    (Or.inl ENNReal.ofReal_ne_top)).mpr
  simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h

end RicciFlow.VolumeDichotomy
