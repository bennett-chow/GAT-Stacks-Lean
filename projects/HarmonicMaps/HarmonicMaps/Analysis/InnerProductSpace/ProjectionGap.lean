/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projection gaps from normal components

Two bounds on the normal components of vectors in the opposite subspace
control the difference of the actual orthogonal projections. No ambient
completeness or equality of dimensions is needed.
-/
open ContinuousLinearMap
noncomputable section
namespace Submodule
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] (P Q : Submodule 𝕜 E)
  [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]

private theorem norm_projection_normal_le {b : ℝ} (hb : 0 ≤ b)
    (hQ : ∀ v ∈ Q, ‖Pᗮ.starProjection v‖ ≤ b * ‖v‖) (x : E) :
    ‖Q.starProjection (Pᗮ.starProjection x)‖ ≤ b * ‖x‖ := by
  let w := Q.starProjection (Pᗮ.starProjection x)
  have hw : w ∈ Q := Q.starProjection_apply_mem _
  have he : ‖w‖ ^ 2 = RCLike.re (inner 𝕜 x (Pᗮ.starProjection w)) := by
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜)]
    have hi : inner 𝕜 w w = inner 𝕜 x (Pᗮ.starProjection w) := by
      change inner 𝕜 (Q.starProjection (Pᗮ.starProjection x)) w = _
      rw [Q.inner_starProjection_left_eq_right,
        Q.starProjection_eq_self_iff.mpr hw, Pᗮ.inner_starProjection_left_eq_right]
    exact congrArg RCLike.re hi
  have hsq : ‖w‖ * ‖w‖ ≤ (b * ‖x‖) * ‖w‖ := by
    calc
      _ = RCLike.re (inner 𝕜 x (Pᗮ.starProjection w)) := by simpa only [pow_two] using he
      _ ≤ ‖x‖ * ‖Pᗮ.starProjection w‖ := re_inner_le_norm _ _
      _ ≤ ‖x‖ * (b * ‖w‖) := mul_le_mul_of_nonneg_left (hQ w hw) (norm_nonneg x)
      _ = _ := by ring
  by_cases hz : ‖w‖ = 0
  · change ‖w‖ ≤ _
    rw [hz]
    positivity
  · change ‖w‖ ≤ _
    have hp : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hz)
    nlinarith

/-- Bounds on the two normal components imply an operator-norm bound on the
orthogonal-projection gap, without a dimension hypothesis. -/
theorem norm_starProjection_sub_le_of_normal_bounds {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hP : ∀ v ∈ P, ‖Qᗮ.starProjection v‖ ≤ a * ‖v‖)
    (hQ : ∀ v ∈ Q, ‖Pᗮ.starProjection v‖ ≤ b * ‖v‖) :
    ‖P.starProjection - Q.starProjection‖ ≤ a + b := by
  apply opNorm_le_bound _ (add_nonneg ha hb)
  intro x
  have he : (P.starProjection - Q.starProjection) x =
      Qᗮ.starProjection (P.starProjection x) - Q.starProjection (Pᗮ.starProjection x) := by
    simp only [sub_apply, starProjection_orthogonal_val, map_sub]
    abel
  rw [he]
  calc
    _ ≤ ‖Qᗮ.starProjection (P.starProjection x)‖ +
        ‖Q.starProjection (Pᗮ.starProjection x)‖ := norm_sub_le _ _
    _ ≤ a * ‖P.starProjection x‖ + b * ‖x‖ :=
      add_le_add (hP _ (P.starProjection_apply_mem x)) (P.norm_projection_normal_le Q hb hQ x)
    _ ≤ a * ‖x‖ + b * ‖x‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (P.norm_starProjection_apply_le x) ha) le_rfl
    _ = _ := by ring

end Submodule
