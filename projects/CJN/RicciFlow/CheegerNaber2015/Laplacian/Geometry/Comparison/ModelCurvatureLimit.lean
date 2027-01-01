/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Geometry.Comparison.Volume.Segment.Count

/-! Sharp Euclidean limits of hyperbolic model volumes as nonnegative curvature parameters vanish.
The bounds retain the exact Euclidean normalization, not only a coarse power constant. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

/-- The exact Euclidean model volume bounds the hyperbolic volume from below,
and an exponential multiple bounds it from above. -/
theorem hyperbolicRadialVolume_euclidean_bounds (d : ℕ) {q R : ℝ}
    (hq : 0 ≤ q) (hR : 0 ≤ R) :
    hyperbolicRadialVolume 0 d R ≤ hyperbolicRadialVolume q d R ∧
      hyperbolicRadialVolume q d R ≤
        hyperbolicRadialVolume 0 d R * Real.exp (q * (d : ℝ) * R) := by
  have hzero : hyperbolicRadialVolume 0 d R = ∫ t in (0 : ℝ)..R, t ^ d := by
    simp [hyperbolicRadialVolume, hyperbolicDensity, hyperbolicSn]
  constructor
  · rw [hzero]
    apply intervalIntegral.integral_mono_on hR
      ((continuous_id.pow d).intervalIntegrable _ _)
      ((hyperbolicDen_continuous q d).intervalIntegrable _ _)
    intro t ht
    exact pow_le_pow_left₀ ht.1 (hyperbolicSn_ge_self hq ht.1) d
  · calc
      hyperbolicRadialVolume q d R ≤
          ∫ t in (0 : ℝ)..R, t ^ d * Real.exp (q * (d : ℝ) * R) := by
        apply intervalIntegral.integral_mono_on hR
          ((hyperbolicDen_continuous q d).intervalIntegrable _ _)
          (((continuous_id.pow d).mul continuous_const).intervalIntegrable _ _)
        intro t ht
        exact (hyperbolicDen_le d hq ht.1).trans
          (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity)))
            (pow_nonneg ht.1 d))
      _ = hyperbolicRadialVolume 0 d R * Real.exp (q * (d : ℝ) * R) := by
        rw [intervalIntegral.integral_mul_const, ← hzero]

/-- Nonnegative curvature parameters tending to zero give the exact Euclidean model volume. -/
theorem tendsto_hyperbolicRadialVolume_zero {ι : Type*} {l : Filter ι}
    (d : ℕ) (R : ℝ) (hR : 0 ≤ R) (q : ι → ℝ)
    (hq : ∀ᶠ i in l, 0 ≤ q i) (hqlim : Tendsto q l (𝓝 0)) :
    Tendsto (fun i => hyperbolicRadialVolume (q i) d R) l
      (𝓝 (hyperbolicRadialVolume 0 d R)) := by
  have hu : Tendsto (fun i => hyperbolicRadialVolume 0 d R *
      Real.exp (q i * (d : ℝ) * R)) l (𝓝 (hyperbolicRadialVolume 0 d R)) := by
    have hexp : Tendsto (fun i => Real.exp (q i * (d : ℝ) * R)) l (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp
        ((hqlim.mul_const (d : ℝ)).mul_const R)
    simpa only [mul_one] using
      (tendsto_const_nhds : Tendsto (fun _ : ι => hyperbolicRadialVolume 0 d R) l
        (𝓝 (hyperbolicRadialVolume 0 d R))).mul hexp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [hq] with i hi
    exact (hyperbolicRadialVolume_euclidean_bounds d hi hR).1
  · filter_upwards [hq] with i hi
    exact (hyperbolicRadialVolume_euclidean_bounds d hi hR).2

/-- The sharp model ratio converges to the Euclidean power ratio. -/
theorem tendsto_hyperbolicRadialVolume_ratio_zero {ι : Type*} {l : Filter ι}
    (d : ℕ) {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (q : ι → ℝ)
    (hq : ∀ᶠ i in l, 0 ≤ q i) (hqlim : Tendsto q l (𝓝 0)) :
    Tendsto (fun i => hyperbolicRadialVolume (q i) d s /
      hyperbolicRadialVolume (q i) d r) l (𝓝 ((s / r) ^ (d + 1))) := by
  have hh := (tendsto_hyperbolicRadialVolume_zero d s hs q hq hqlim).div
    (tendsto_hyperbolicRadialVolume_zero d r hr.le q hq hqlim)
    (hyperbolicRadialVolume_pos (by norm_num : (0 : ℝ) ≤ 0) hr).ne'
  have heq : hyperbolicRadialVolume 0 d s / hyperbolicRadialVolume 0 d r =
      (s / r) ^ (d + 1) := by
    rw [hyperbolicRadialVolume_zero, hyperbolicRadialVolume_zero, div_pow]
    have hn : (d : ℝ) + 1 ≠ 0 := by positivity
    have hrn : r ^ (d + 1) ≠ 0 := pow_ne_zero _ hr.ne'
    field_simp
  rwa [heq] at hh
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
