/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted passage from the scalar chart function to its analytic germ.
-/
import DerivativeGrowth
import ExpansionRadius
import LineExpansion

/-! # Scalar complex smoothness gives an analytic germ

First bound the norms of the multilinear Taylor coefficients. On a
possibly smaller ball, identify the sum by restriction to each line.
-/

open Filter Metric
open scoped ContDiff Topology ENNReal

namespace MMPCheck.Projective

/-- Complex smoothness at one point gives a power series on some ball
about that point. Only the first derivative needs a fixed neighborhood. -/
theorem analytic_germ_of_complex_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x : E} (hs : ContDiffAt ℂ ∞ f x) : ContDiffAt ℂ ω f x := by
  let C := ‖f x‖ + 1
  have hC : 0 ≤ C := by unfold C; positivity
  have he : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y ∧ ‖f y‖ < C := by
    have h1 : ContDiffAt ℂ 1 f x := hs.of_le (by simp)
    exact (h1.eventually (by simp) |>.mono fun _ hy => hy.differentiableAt (by simp)).and
      (hs.continuousAt.norm.eventually (gt_mem_nhds (by unfold C; simp)))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp he
  have hd : DifferentiableOn ℂ f (ball x r) := fun _ hy => (hsub hy).1.differentiableWithinAt
  have hb : ∀ y ∈ ball x r, ‖f y‖ ≤ C := fun _ hy => (hsub hy).2.le
  have hp := expansion_radius f x r C hr hC fun n a ha hna =>
    derivative_growth n f x r C a ha hC hna hd hb (hs.of_le (by simp))
  let ρ := min (ENNReal.ofReal (r / 2)) (complexTaylor f x).radius
  have hh : HasFPowerSeriesOnBall f (complexTaylor f x) x ρ := by
    refine ⟨min_le_right _ _, lt_min (ENNReal.ofReal_pos.mpr (half_pos hr)) hp, ?_⟩
    intro y hy
    have hy' : y ∈ Metric.eball (0 : E) (ENNReal.ofReal (r / 2)) :=
      Metric.eball_subset_eball (min_le_left _ _) hy
    rw [Metric.eball_ofReal, Metric.mem_ball, dist_zero_right] at hy'
    exact line_expansion f x r hr hd hs y hy'
  exact hh.analyticAt.contDiffAt

end MMPCheck.Projective
