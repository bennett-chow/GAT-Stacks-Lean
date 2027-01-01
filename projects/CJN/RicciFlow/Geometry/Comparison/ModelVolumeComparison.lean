/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.ModelCurvatureLimit
import DifferentialGeometry.Geometry.Comparison.Volume.Model

/-! Explicit model-curvature comparison, retaining Euclidean normalization. -/

noncomputable section
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

/-- A nonpositive-curvature model is between its Euclidean volume and the
explicit exponential multiple at every nonnegative radius. -/
theorem modelVolume_euclidean_bounds (n : ℕ) {K r : ℝ} (hK : K ≤ 0) (hr : 0 ≤ r) :
    modelVolume 0 n r ≤ modelVolume K n r ∧
      modelVolume K n r ≤ modelVolume 0 n r *
        Real.exp (Real.sqrt (-K) * ((n - 1 : ℕ) : ℝ) * r) := by
  have hc : 0 ≤ (n : ℝ) * euclideanUnitBallVolume n :=
    mul_nonneg (by positivity) (euclideanUnitBallVolume_pos n).le
  obtain ⟨hl, hu⟩ := hyperbolicRadialVolume_euclidean_bounds (n - 1)
    (Real.sqrt_nonneg (-K)) hr
  have hz : modelVolume 0 n r =
      (n : ℝ) * euclideanUnitBallVolume n * hyperbolicRadialVolume 0 (n - 1) r := by
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), neg_zero] using
      modelVolume_neg_sq 0 n r le_rfl
  rw [hz, modelVolume_eq_hypRadVol_of_nonpos K n r hK]
  exact ⟨mul_le_mul_of_nonneg_left hl hc,
    (mul_le_mul_of_nonneg_left hu hc).trans_eq (mul_assoc _ _ _).symm⟩

/-- The logarithmic model-volume loss is bounded linearly in curvature scale. -/
theorem modelVolume_log_bounds {n : ℕ} (hn : 1 ≤ n) {δ K r : ℝ}
    (hδ : 0 ≤ δ) (hKlo : -(δ ^ 2) ≤ K) (hK : K ≤ 0) (hr : 0 < r) :
    Real.log (modelVolume 0 n r) ≤ Real.log (modelVolume K n r) ∧
      Real.log (modelVolume K n r) ≤ Real.log (modelVolume 0 n r) +
        δ * ((n - 1 : ℕ) : ℝ) * r := by
  have hm0 : 0 < modelVolume 0 n r := modelVolume_pos hn hr ⟨hr.le, by norm_num⟩
  have hmK : 0 < modelVolume K n r :=
    modelVolume_pos hn hr ⟨hr.le, fun h => (not_lt_of_ge hK h).elim⟩
  have hq : Real.sqrt (-K) ≤ δ := by
    have hh := Real.sqrt_le_sqrt (show -K ≤ δ ^ 2 by linarith)
    simpa only [Real.sqrt_sq hδ] using hh
  obtain ⟨hl, hu⟩ := modelVolume_euclidean_bounds n hK hr.le
  have hlog := Real.log_le_log hmK hu
  rw [Real.log_mul hm0.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  exact ⟨Real.log_le_log hm0 hl, hlog.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq
      (show (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) by positivity)) hr.le))⟩

/-- Any two admissible nonpositive model choices have a uniformly controlled
logarithmic difference. No equality of their volume ratios is asserted. -/
theorem abs_log_modelVolume_sub_le {n : ℕ} (hn : 1 ≤ n) {δ K₁ K₂ r : ℝ}
    (hδ : 0 ≤ δ) (hK₁lo : -(δ ^ 2) ≤ K₁) (hK₁ : K₁ ≤ 0)
    (hK₂lo : -(δ ^ 2) ≤ K₂) (hK₂ : K₂ ≤ 0) (hr : 0 < r) :
    |Real.log (modelVolume K₁ n r) - Real.log (modelVolume K₂ n r)| ≤
      δ * ((n - 1 : ℕ) : ℝ) * r := by
  obtain ⟨hl₁, hu₁⟩ := modelVolume_log_bounds hn hδ hK₁lo hK₁ hr
  obtain ⟨hl₂, hu₂⟩ := modelVolume_log_bounds hn hδ hK₂lo hK₂ hr
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
