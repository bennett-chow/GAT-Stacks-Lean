/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.GaussianMass
import RicciFlow.Geometry.Metric.Family.CompactDistanceComparison

/-! # Gaussian comparison under distance control and increasing width -/
set_option autoImplicit false
noncomputable section
open DifferentialGeometry Manifold
open scoped ContDiff Manifold
namespace RicciFlow.Geometry.Metric.Family
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Increasing a positive Gaussian width increases its value at every pair. -/
theorem riemannianGaussian_mono_width (q : SmoothRiemannianMetric I M)
    {c d h : ℝ} (hc : 0 < c) (hcd : c ≤ d) (hh : 0 < h) (x y : M) :
    riemannianGaussian q c h x y ≤ riemannianGaussian q d h x y := by
  unfold riemannianGaussian
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hh.le _)
  apply Real.exp_le_exp.mpr
  apply (div_le_div_iff₀ (mul_pos hc hh) (mul_pos (hc.trans_le hcd) hh)).mpr
  nlinarith [mul_nonneg (sq_nonneg (riemannianEDistOf q x y).toReal)
    (mul_nonneg (sub_nonneg.mpr hcd) hh.le)]

/-- A squared-distance comparison changes only the width of the corresponding
Riemannian Gaussian; its dimension and time normalization are retained. -/
theorem riemannianGaussian_le_of_sq_distance_bound
    (q r : SmoothRiemannianMetric I M) {C c h : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hh : 0 < h) (x y : M)
    (hd : (riemannianEDistOf r x y).toReal ^ 2 ≤
      C * (riemannianEDistOf q x y).toReal ^ 2) :
    riemannianGaussian q c h x y ≤ riemannianGaussian r (c * C) h x y := by
  exact mul_le_mul_of_nonneg_left (exp_gaussian_le_of_sq_distance_bound hC hc hh hd)
    (Real.rpow_nonneg hh.le _)

end RicciFlow.Geometry.Metric.Family
