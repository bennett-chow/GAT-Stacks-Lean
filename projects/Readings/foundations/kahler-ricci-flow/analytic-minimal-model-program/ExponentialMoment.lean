/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ResolutionRatio
import RicciFlow.Analysis.Elliptic.ExponentialComparison

/-! # Bounded weights and the input to continuity

Only a one-sided bound for the difference of the two potentials is
needed to control the density of the exponential equation.
-/

open Filter

namespace MeasureTheory

variable {Y : Type*} [MeasurableSpace Y] {σ θ : Measure Y} {u v : Y → ℝ}

/-- Multiplication by a bounded nonnegative weight preserves the
exponent, even if the weight approaches zero. -/
theorem HasHigherDensity.mul (vol : HasHigherDensity σ θ) {w : Y → ℝ} {B : ℝ}
    (mw : Measurable w) (pos : ∀ y, 0 ≤ w y) (hi : ∀ y, w y ≤ B) :
    HasHigherDensity (σ.withDensity (fun y => ENNReal.ofReal (w y))) θ := by
  obtain ⟨r, p, mr, hr, hp, int, rfl⟩ := vol
  refine ⟨fun y => r y * w y, p, mr.mul mw, fun y => mul_nonneg (hr y) (pos y), hp, ?_, ?_⟩
  · refine (int.mul_const (B ^ p)).mono'
      ((mr.mul mw).pow_const p).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg (hr y) (pos y)) _),
      Real.mul_rpow (hr y) (pos y)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (pos y) (hi y) (zero_le_one.trans hp.le)) (Real.rpow_nonneg (hr y) _)
  · rw [← withDensity_mul _ mr.ennreal_ofReal mw.ennreal_ofReal]
    congr 1
    funext y
    rw [Pi.mul_apply, ENNReal.ofReal_mul (hr y)]

/-- At a fixed positive step, the upper bound for the change of
potential gives the weight bound explicitly. It can depend on the step. -/
theorem HasHigherDensity.exponential (vol : HasHigherDensity σ θ) {h K : ℝ}
    (hh : 0 < h) (mu : Measurable u) (mv : Measurable v) (bound : ∀ y, u y - v y ≤ K) :
    HasHigherDensity (exponentialStep σ h v u) θ := by
  exact vol.mul ((mu.sub mv).div_const (2 * h)).exp (fun _ => (Real.exp_pos _).le)
    (B := Real.exp (K / (2 * h))) (fun y =>
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (bound y) (by positivity)))

end MeasureTheory
