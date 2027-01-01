/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Comparison.SmoothVolumeRatio

/-! Absolute volume control at the inverse curvature scale, with a dimensional
model-volume constant and the exact scaling power. -/

noncomputable section
open Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Integral.Measure BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The model curvature scale contributes exactly δ⁻ⁿ. -/
theorem curvatureScaleBall_volume_le_model (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2)) (p : M) :
    (riemannianVolumeMeasure I M g).real (riemannianBallOf g p (R * δ⁻¹)) ≤
      (δ⁻¹) ^ Module.finrank ℝ E * modelVolume (-1) (Module.finrank ℝ E) R := by
  have hn : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hRic' : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(δ ^ 2))) := by
    simpa only [Nat.cast_sub hn, Nat.cast_one, mul_neg, neg_mul] using hRic
  have hk : -(δ ^ 2) ≤ 0 := neg_nonpos.mpr (sq_nonneg δ)
  have hr : 0 < R * δ⁻¹ := by positivity
  have hp := modelVolume_pos hn hr ⟨hr.le, fun h => (not_lt_of_ge hk h).elim⟩
  have hb := (smoothVolumeRatio_comparison g hg hk hRic' p).2.2 _ hr
  have hvol := (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp hb
  rw [one_mul] at hvol
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  rw [ENNReal.toReal_ofReal hp.le] at hreal
  have hs := modelVolume_neg_sq_scale 1 δ⁻¹ R (Module.finrank ℝ E)
    (by norm_num) (by positivity) hn
  simp only [one_div, inv_inv, one_pow, mul_comm δ⁻¹ R] at hs
  rw [hs] at hreal
  exact hreal

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
