/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Comparison.ModelVolumeComparison
import RicciFlow.Geometry.Comparison.SmoothVolumeRatio

/-! Explicit model normalization for unit-ball noncollapse. -/

noncomputable section
open Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Integral.Measure

/-- A uniform upper model volume when `-δ²<=K<=0`. -/
theorem modelVolume_le_euclidean_mul_exp {n : ℕ} (hn : 1 ≤ n) {δ K r : ℝ}
    (hδ : 0 ≤ δ) (hKlo : -(δ ^ 2) ≤ K) (hK : K ≤ 0) (hr : 0 ≤ r) :
    modelVolume K n r ≤ modelVolume 0 n r * Real.exp (δ * ((n - 1 : ℕ) : ℝ) * r) := by
  have hq : Real.sqrt (-K) ≤ δ := by
    have hh := Real.sqrt_le_sqrt (show -K ≤ δ ^ 2 by linarith)
    simpa only [Real.sqrt_sq hδ] using hh
  have hm0 : 0 ≤ modelVolume 0 n r := by
    rw [modelVolume_zero n r hn]
    exact mul_nonneg (euclideanUnitBallVolume_pos n).le (pow_nonneg hr n)
  exact (modelVolume_euclidean_bounds n hK hr).2.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq
        (show (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) by positivity)) hr)) hm0)

/-- Dimension-only upper bound for the volume of a unit model ball with
sectional curvature between minus one and zero. -/
def unitModelVolumeUpper (n : ℕ) : ℝ :=
  euclideanUnitBallVolume n * Real.exp ((n - 1 : ℕ) : ℝ)

theorem unitModelVolumeUpper_pos (n : ℕ) : 0 < unitModelVolumeUpper n :=
  mul_pos (euclideanUnitBallVolume_pos n) (Real.exp_pos _)

theorem modelVolume_one_le_unitModelVolumeUpper {n : ℕ} (hn : 1 ≤ n) {K : ℝ}
    (hKlo : -1 ≤ K) (hK : K ≤ 0) : modelVolume K n 1 ≤ unitModelVolumeUpper n := by
  have hh := modelVolume_le_euclidean_mul_exp hn zero_le_one
    (show -((1 : ℝ) ^ 2) ≤ K by simpa using hKlo) hK zero_le_one
  simpa only [modelVolume_zero n 1 hn, one_pow, mul_one, one_mul, unitModelVolumeUpper]
    using hh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Unit-ball noncollapse transfers to an explicitly normalized real ratio.
No numerical identification of `v` with the volume-ratio lower bound is made. -/
theorem smoothVolumeRatio_one_lower_of_volume
    (g : SmoothRiemannianMetric I M) (p : M) {v K : ℝ} (hv : 0 ≤ v)
    (hKlo : -1 ≤ K) (hK : K ≤ 0)
    (hvol : v ≤ (riemannianVolumeMeasure I M g).real (riemannianBallOf g p 1)) :
    v / unitModelVolumeUpper (Module.finrank ℝ E) ≤ (smoothVolumeRatio g K p 1).toReal := by
  have hn : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hm : 0 < modelVolume K (Module.finrank ℝ E) 1 :=
    modelVolume_pos hn zero_lt_one ⟨zero_le_one, fun h => (not_lt_of_ge hK h).elim⟩
  rw [smoothVolumeRatio, ENNReal.toReal_div, ENNReal.toReal_ofReal hm.le]
  exact (div_le_div_of_nonneg_left hv hm (modelVolume_one_le_unitModelVolumeUpper hn hKlo hK)).trans
    (div_le_div_of_nonneg_right hvol hm.le)

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
