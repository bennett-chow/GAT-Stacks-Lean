/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Metric.PointPicking
import Mathlib.Tactic.Ring

/-!
# Point selection on a fixed ball

The weighted maximum construction supplies the point selection needed in both CFSZ
blow-up arguments. This is a metric lemma about a continuous function; its geometric
application uses the norm of the actual Riemann tensor.
-/

namespace Metric

variable {X : Type*} [PseudoMetricSpace X]

/-- Select a point with controlled nearby values while retaining a quantitative lower
bound for the value times the square of the available radius. -/
theorem exists_point_selection_on_fixed_ball {f : X → ℝ} {y : X} {R : ℝ}
    (hR : 0 < R) (hcompact : IsCompact (closedBall y R))
    (hf : ContinuousOn f (closedBall y R)) (hfy : 0 < f y) :
    ∃ x : X, ∃ r : ℝ,
      dist y x < R ∧ 0 < r ∧ r ≤ R / 2 ∧ f y ≤ f x ∧
      f y * R ^ 2 / 4 ≤ f x * r ^ 2 ∧
      ∀ z : X, dist x z ≤ r → dist y z < R ∧ f z ≤ 4 * f x := by
  obtain ⟨x, hx, hfx, hweight, hcontrol⟩ :=
    exists_weighted_point_selection hcompact hf
      (by simpa using hR : dist y y < R) hfy (by norm_num : (1 / 2 : ℝ) < 1)
  simp only [dist_self, sub_zero] at hweight
  let r := (R - dist y x) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hrR : r ≤ R / 2 := by dsimp [r]; linarith [dist_nonneg (x := y) (y := x)]
  have hsq : (R - dist y x) ^ 2 ≤ R ^ 2 := by
    nlinarith [dist_nonneg (x := y) (y := x)]
  have hvalue : f y ≤ f x := by
    have hb := mul_le_mul_of_nonneg_left hsq hfx.le
    exact (mul_le_mul_iff_left₀ (sq_pos_of_pos hR)).mp (hweight.trans hb)
  refine ⟨x, r, hx, hr, hrR, hvalue, ?_, ?_⟩
  · dsimp [r]
    nlinarith
  · intro z hz
    have hc := hcontrol z (by dsimp [r] at hz; linarith)
    norm_num at hc
    exact hc

end Metric
