/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness

/-! # Intrinsic distance under a relative perturbation of the metric -/

noncomputable section

namespace RicciFlow.MetricComparison

open DifferentialGeometry
open scoped ENNReal ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [PreconnectedSpace M]

/-- A uniform relative error of the metric tensors gives the two square-root
bounds for the ordinary finite distances between every pair of points. -/
theorem distances_between_square_roots (g h : SmoothRiemannianMetric I M) {ε : ℝ}
    (hε : 0 ≤ ε) (hε₁ : ε < 1)
    (herr : ∀ x v, |h.inner x v v - g.inner x v v| ≤ ε * g.inner x v v) (x y : M) :
    √(1 - ε) * (riemannianEDistOf g x y).toReal ≤ (riemannianEDistOf h x y).toReal ∧
      (riemannianEDistOf h x y).toReal ≤ √(1 + ε) * (riemannianEDistOf g x y).toReal := by
  have lo := le_edistOf_of_quad g h (sub_pos.mpr hε₁) (fun z v => by
    have := (abs_le.mp (herr z v)).1
    linarith) x y
  have hi := edistOf_le_of_quad g h (by linarith : (0 : ℝ) < 1 + ε) (fun z v => by
    have := (abs_le.mp (herr z v)).2
    linarith) x y
  have lo' := ENNReal.toReal_mono (riemannianEDistOf_ne_top h x y) lo
  have hi' := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (riemannianEDistOf_ne_top g x y)) hi
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using
    And.intro lo' hi'
-- End of distances_between_square_roots

/-- The same relative error bounds the absolute difference by the reference
distance times that error. Coincident endpoints are allowed. -/
theorem relative_distance_error (g h : SmoothRiemannianMetric I M) {ε : ℝ}
    (hε : 0 ≤ ε) (hε₁ : ε < 1)
    (herr : ∀ x v, |h.inner x v v - g.inner x v v| ≤ ε * g.inner x v v) (x y : M) :
    |(riemannianEDistOf h x y).toReal - (riemannianEDistOf g x y).toReal| ≤
      ε * (riemannianEDistOf g x y).toReal := by
  have ⟨lo, hi⟩ := distances_between_square_roots g h hε hε₁ herr x y
  have hs₀ : 1 - ε ≤ √(1 - ε) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_nonneg hε (sub_nonneg.mpr hε₁.le)]
  have hs₁ : √(1 + ε) ≤ 1 + ε := by
    exact (Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith [sq_nonneg ε]⟩
  have low := (mul_le_mul_of_nonneg_right hs₀ ENNReal.toReal_nonneg).trans lo
  have high := hi.trans (mul_le_mul_of_nonneg_right hs₁ ENNReal.toReal_nonneg)
  rw [abs_le]
  constructor <;> linarith
-- End of relative_distance_error

end RicciFlow.MetricComparison
