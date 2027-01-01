/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SupportedRadialIsotopy

/-! # Original balls and spheres under supported radial homeomorphisms

The actual supported radial map sends the original ball, closed ball and sphere
of its moving source radius to those of its prescribed target radius. The
inverse uses the swapped original radii. No existence of a sphere point or
positive dimension is assumed.
-/

public section
noncomputable section

open Set Metric

namespace Smoothability.SupportedRadial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Swapping the two original moving radii gives the actual inverse homeomorphism. -/
theorem homeomorph_symm (a b c d : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hbd : b < d) (hac : a < c) (hcd : c < d) :
    (homeomorph (E := E) a b c d ha hab hbd hac hcd).symm =
      homeomorph a c b d ha hac hcd hab hbd := by
  apply Homeomorph.ext
  intro x
  rfl

/-- Every original point of the moving closed ball maps into the prescribed closed ball. -/
theorem norm_homeomorph_le_of_norm_le (a b c d : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hbd : b < d) (hac : a < c) (hcd : c < d)
    (x : E) (hx : ‖x‖ ≤ b) : ‖homeomorph a b c d ha hab hbd hac hcd x‖ ≤ c := by
  change ‖map a b c d x‖ ≤ c
  rw [norm_map a b c d ha hab hbd hac hcd x]
  by_cases hs : ‖x‖ ≤ a
  · rw [radius_of_le a b c d ‖x‖ hab hbd hs]
    exact hs.trans hac.le
  · exact (radius_mem_left a b c d ‖x‖ hab hbd hac (le_of_not_ge hs) hx).2

/-- Exact image of the original moving closed ball, with its original norm. -/
theorem homeomorph_image_closedBall (a b c d : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hbd : b < d) (hac : a < c) (hcd : c < d) :
    homeomorph (E := E) a b c d ha hab hbd hac hcd '' closedBall (0 : E) b =
      closedBall (0 : E) c := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact mem_closedBall_zero_iff.mpr
      (norm_homeomorph_le_of_norm_le a b c d ha hab hbd hac hcd x
        (mem_closedBall_zero_iff.mp hx))
  · intro hy
    refine ⟨(homeomorph a b c d ha hab hbd hac hcd).symm y, ?_,
      (homeomorph a b c d ha hab hbd hac hcd).apply_symm_apply y⟩
    rw [homeomorph_symm]
    exact mem_closedBall_zero_iff.mpr
      (norm_homeomorph_le_of_norm_le a c b d ha hac hcd hab hbd y
        (mem_closedBall_zero_iff.mp hy))

/-- Interior points of the moving ball remain strictly inside the prescribed ball. -/
theorem norm_homeomorph_lt_of_norm_lt (a b c d : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hbd : b < d) (hac : a < c) (hcd : c < d)
    (x : E) (hx : ‖x‖ < b) : ‖homeomorph a b c d ha hab hbd hac hcd x‖ < c := by
  have hle := norm_homeomorph_le_of_norm_le a b c d ha hab hbd hac hcd x hx.le
  by_contra hn
  have heq : ‖homeomorph a b c d ha hab hbd hac hcd x‖ = c :=
    le_antisymm hle (le_of_not_gt hn)
  have hinv := norm_homeomorph_of_norm_eq a c b d ha hac hcd hab hbd
    (homeomorph a b c d ha hab hbd hac hcd x) heq
  rw [← homeomorph_symm a b c d ha hab hbd hac hcd,
    (homeomorph a b c d ha hab hbd hac hcd).symm_apply_apply] at hinv
  exact (ne_of_lt hx) hinv

/-- Exact image of the original moving open ball. -/
theorem homeomorph_image_ball (a b c d : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hbd : b < d) (hac : a < c) (hcd : c < d) :
    homeomorph (E := E) a b c d ha hab hbd hac hcd '' ball (0 : E) b =
      ball (0 : E) c := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [mem_ball, dist_zero_right] at hx ⊢
    exact norm_homeomorph_lt_of_norm_lt a b c d ha hab hbd hac hcd x hx
  · intro hy
    refine ⟨(homeomorph a b c d ha hab hbd hac hcd).symm y, ?_,
      (homeomorph a b c d ha hab hbd hac hcd).apply_symm_apply y⟩
    rw [homeomorph_symm]
    simp only [mem_ball, dist_zero_right] at hy ⊢
    exact norm_homeomorph_lt_of_norm_lt a c b d ha hac hcd hab hbd y hy

/-- Exact image of the original moving sphere, including models where it is empty. -/
theorem homeomorph_image_sphere (a b c d : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hbd : b < d) (hac : a < c) (hcd : c < d) :
    homeomorph (E := E) a b c d ha hab hbd hac hcd '' sphere (0 : E) b =
      sphere (0 : E) c := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [mem_sphere, dist_zero_right] at hx ⊢
    exact norm_homeomorph_of_norm_eq a b c d ha hab hbd hac hcd x hx
  · intro hy
    refine ⟨(homeomorph a b c d ha hab hbd hac hcd).symm y, ?_,
      (homeomorph a b c d ha hab hbd hac hcd).apply_symm_apply y⟩
    rw [homeomorph_symm]
    simp only [mem_sphere, dist_zero_right] at hy ⊢
    exact norm_homeomorph_of_norm_eq a c b d ha hac hcd hab hbd y hy

end Smoothability.SupportedRadial
