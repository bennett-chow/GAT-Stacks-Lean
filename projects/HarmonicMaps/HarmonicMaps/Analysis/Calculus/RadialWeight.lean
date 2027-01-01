/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Smooth radial weights

The squared-norm profile has an explicit gradient. A profile supported below
`1/2` produces a spatial weight supported in the ball of radius `r > 0`.
These facts provide genuine compactly supported tests for weak stationarity.
-/

open scoped ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The gradient of a smooth profile of the rescaled squared distance. -/
theorem hasGradientAt_comp_norm_sq_div {φ : ℝ → ℝ} (a x : E) (r : ℝ)
    (hφ : DifferentiableAt ℝ φ (‖x - a‖ ^ 2 / (2 * r ^ 2))) :
    HasGradientAt (fun y => φ (‖y - a‖ ^ 2 / (2 * r ^ 2)))
      ((deriv φ (‖x - a‖ ^ 2 / (2 * r ^ 2)) / r ^ 2) • (x - a)) x := by
  have hn := ((hasFDerivAt_id x).sub_const a).norm_sq.mul_const (2 * r ^ 2)⁻¹
  have h := hφ.hasDerivAt.comp_hasFDerivAt x hn
  rw [hasGradientAt_iff_hasFDerivAt]
  simp only [← div_eq_mul_inv, id_eq] at h
  apply h.congr_fderiv
  ext v
  simp [InnerProductSpace.toDual_apply_apply, div_eq_mul_inv, mul_inv_rev]
  ring

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- A radial profile supported below `1/2` gives a weight supported in the open ball. -/
theorem tsupport_comp_norm_sq_div_subset_ball {φ : ℝ → ℝ}
    (hφs : tsupport φ ⊆ Set.Iio (1 / 2 : ℝ)) (a : E) {r : ℝ} (hr : 0 < r) :
    tsupport (fun y => φ (‖y - a‖ ^ 2 / (2 * r ^ 2))) ⊆ Metric.ball a r := by
  intro y hy
  have hc : Continuous (fun y : E => ‖y - a‖ ^ 2 / (2 * r ^ 2)) := by fun_prop
  have hq : ‖y - a‖ ^ 2 / (2 * r ^ 2) < 1 / 2 :=
    hφs (tsupport_comp_subset_preimage φ hc hy)
  have hsq := (div_lt_iff₀ (by positivity : 0 < 2 * r ^ 2)).mp hq
  rw [Metric.mem_ball, dist_eq_norm]
  nlinarith [norm_nonneg (y - a)]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- The radial weight has compact support in a proper normed space. -/
theorem hasCompactSupport_comp_norm_sq_div [ProperSpace E] {φ : ℝ → ℝ}
    (hφs : tsupport φ ⊆ Set.Iio (1 / 2 : ℝ)) (a : E) {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (fun y => φ (‖y - a‖ ^ 2 / (2 * r ^ 2))) :=
  (isCompact_closedBall a r).of_isClosed_subset (isClosed_tsupport _)
    ((tsupport_comp_norm_sq_div_subset_ball hφs a hr).trans Metric.ball_subset_closedBall)
