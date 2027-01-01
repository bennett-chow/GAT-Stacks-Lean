/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.MeanSquareIdentity
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Poincare.Convex

/-! # Mean-zero Poincare estimates on convex sets and balls

The pinned convex-set pairwise estimate supplies the segment integration and
change of variables. The exact variance identity recovers its factor one-half.
In particular the ball constant is `2^(d+1) * r^2`.
-/

noncomputable section
open Set MeasureTheory
namespace DifferentialGeometry.Analysis.Sobolev
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The exact pairwise variance identity improves the convex-set mean estimate
by a factor two. Empty and zero-volume sets are included. -/
theorem integral_norm_sub_average_sq_le_half_of_convex
    {Ω : Set E} (hΩ : MeasurableSet Ω) (hbΩ : Bornology.IsBounded Ω)
    (hcΩ : Convex ℝ Ω) {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    {D : ℝ} (hdiam : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ D) :
    (∫ x in Ω, ‖u x - ⨍ y in Ω, u y‖ ^ 2) ≤
      ((2 : ℝ) ^ d / 2) * D ^ 2 * ∫ z in Ω, ‖fderiv ℝ u z‖ ^ 2 := by
  by_cases hzero : volume Ω = 0
  · simp only [Measure.restrict_eq_zero.mpr hzero, integral_zero_measure, mul_zero, le_refl]
  let ν := volume.restrict Ω
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hbΩ.measure_lt_top.ne
  have hm : 0 < volume.real Ω := ENNReal.toReal_pos hzero hbΩ.measure_lt_top.ne
  have hum : MemLp u 2 ν := by
    obtain ⟨C, hC⟩ := (hbΩ.isCompact_closure.image hu.continuous).isBounded.exists_norm_le
    apply MemLp.of_bound hu.continuous.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem hΩ] with x hx
    exact hC _ (mem_image_of_mem u (subset_closure hx))
  have hp := integral_integral_norm_sub_sq_le_of_convex hΩ hbΩ hcΩ hu hdiam
  have he := integral_integral_norm_sub_sq_eq hum
  have hmeasure : ν.real univ = volume.real Ω := by simp [ν, Measure.real]
  rw [hmeasure] at he
  rw [he] at hp
  apply (mul_le_mul_iff_right₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hm)).mp
  exact hp.trans_eq (by ring)

/-- The explicit ball Poincare estimate used in the collapse-uniform scalar
gap. Its constant depends only on dimension and radius. -/
theorem integral_norm_sub_average_sq_ball_le
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) (c : E) (r : ℝ) :
    (∫ x in Metric.ball c r, ‖u x - ⨍ y in Metric.ball c r, u y‖ ^ 2) ≤
      (2 : ℝ) ^ (d + 1) * r ^ 2 * ∫ z in Metric.ball c r, ‖fderiv ℝ u z‖ ^ 2 := by
  have hp := integral_norm_sub_average_sq_le_half_of_convex measurableSet_ball
    Metric.isBounded_ball (convex_ball c r) hu (D := 2 * r) (fun x hx y hy => by
      have hx' : dist x c < r := hx
      have hy' : dist y c < r := hy
      simpa only [dist_eq_norm] using (dist_triangle_right x y c).trans
        (show dist x c + dist y c ≤ 2 * r from by linarith))
  apply hp.trans_eq
  rw [pow_succ]
  ring

end DifferentialGeometry.Analysis.Sobolev
