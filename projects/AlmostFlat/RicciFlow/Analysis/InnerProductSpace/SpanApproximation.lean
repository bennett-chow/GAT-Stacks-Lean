/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Linarith

/-! # A subspace approximating a sphere more closely than its radius is the whole space

An orthogonal vector on that sphere cannot be approximated this closely by
a proper subspace. This is the linear geometric step in the small-quotient
argument; it concerns all supplied approximating vectors, not one selected
logarithm for each group element.
-/

noncomputable section
namespace Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If every vector on one positive-radius sphere lies strictly less than
that radius from the subspace, the subspace is the whole space. -/
theorem eq_top_of_strict_sphere_approximation (S : Submodule ℝ E)
    [S.HasOrthogonalProjection] {r : ℝ} (hr : 0 < r)
    (happrox : ∀ x : E, ‖x‖ = r → ∃ y ∈ S, ‖x - y‖ < r) : S = ⊤ := by
  by_contra hS
  have horth : Sᗮ ≠ ⊥ := fun h => hS (S.orthogonal_eq_bot_iff.mp h)
  let : Nontrivial Sᗮ := Submodule.nontrivial_iff_ne_bot.mpr horth
  obtain ⟨x, hx⟩ := exists_norm_eq Sᗮ hr.le
  obtain ⟨y, hy, hdist⟩ := happrox x hx
  have hinner : inner ℝ (x : E) y = 0 := (S.mem_orthogonal' x).mp x.property y hy
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (x : E) (-y)
    (by simpa only [inner_neg_right, neg_eq_zero] using hinner)
  rw [← sub_eq_add_neg, norm_neg, show ‖(x : E)‖ = r from hx] at hpyth
  nlinarith [norm_nonneg ((x : E) - y), sq_nonneg ‖y‖]

end Submodule
