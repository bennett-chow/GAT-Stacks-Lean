/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted estimate for translated holomorphic functions.
-/
import Mathlib.Analysis.Complex.Schwarz

/-! # Translated differences on an interior ball -/

open Metric Set

namespace MMPCheck.Projective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The difference under translation by `w` is holomorphic on the smaller ball.
Schwarz's lemma on the ball of radius `a` about each interior point bounds the
difference uniformly by `2 * C / a * ‖w‖`. -/
theorem shift_bound (f : E → ℂ) (x : E) (r C a : ℝ) (ha : 0 < a) (_har : a < r)
    (hd : DifferentiableOn ℂ f (ball x r)) (hb : ∀ y ∈ ball x r, ‖f y‖ ≤ C)
    (w : E) (hw : ‖w‖ < a) :
    DifferentiableOn ℂ (fun y => f (y + w) - f y) (ball x (r - a)) ∧
      ∀ y ∈ ball x (r - a), ‖f (y + w) - f y‖ ≤ 2 * C / a * ‖w‖ := by
  have h₀ : ball x (r - a) ⊆ ball x r := ball_subset_ball (sub_le_self r ha.le)
  have hsub (y : E) (hy : y ∈ ball x (r - a)) : ball y a ⊆ ball x r := by
    apply ball_subset_ball'
    rw [add_comm]
    exact le_sub_iff_add_le.mp (mem_ball.mp hy).le
  have hw' (y : E) : y + w ∈ ball y a := by
    rw [mem_ball, dist_eq_norm_sub, add_sub_cancel_left]
    exact hw
  constructor
  · have htr : Differentiable ℂ (fun y : E => y + w) :=
      differentiable_id.add (differentiable_const w)
    have hm : MapsTo (fun y => y + w) (ball x (r - a)) (ball x r) :=
      fun y hy => hsub y hy (hw' y)
    exact (hd.comp htr.differentiableOn hm).sub (hd.mono h₀)
  intro y hy
  have hmaps : MapsTo f (ball y a) (closedBall (f y) (2 * C)) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm_sub, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hb z (hsub y hy hz)) (hb y (h₀ hy)))
  simpa only [dist_eq_norm_sub, add_sub_cancel_left] using
    Complex.dist_le_div_mul_dist_of_mapsTo_ball (hd.mono (hsub y hy)) hmaps (hw' y)

end MMPCheck.Projective
