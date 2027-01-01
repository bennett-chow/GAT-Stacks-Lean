/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Ring

/-!
# Energy variation under orthogonal projection

The quadratic projection energy is Lipschitz in the
actual operator-norm gap with constant one, using self-adjoint idempotence.
This supplies the pointwise bound needed to pass varying planes through energy
integrals; it does not assume convergence of the maps or their derivatives.
-/

noncomputable section
namespace Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (P Q : Submodule ℝ E) [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]

/-- Squared projection lengths vary by at most the operator gap times the
squared length. The bound needs no equality of dimensions. -/
theorem abs_norm_starProjection_sq_sub_le (v : E) :
    |‖P.starProjection v‖ ^ 2 - ‖Q.starProjection v‖ ^ 2| ≤
      ‖P.starProjection - Q.starProjection‖ * ‖v‖ ^ 2 := by
  have hP : inner ℝ (P.starProjection v) v = ‖P.starProjection v‖ ^ 2 := by
    simpa using P.re_inner_starProjection_eq_normSq v
  have hQ : inner ℝ (Q.starProjection v) v = ‖Q.starProjection v‖ ^ 2 := by
    simpa using Q.re_inner_starProjection_eq_normSq v
  calc
    _ = |inner ℝ ((P.starProjection - Q.starProjection) v) v| := by
      rw [sub_apply, inner_sub_left, hP, hQ]
    _ ≤ ‖(P.starProjection - Q.starProjection) v‖ * ‖v‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ (‖P.starProjection - Q.starProjection‖ * ‖v‖) * ‖v‖ :=
      mul_le_mul_of_nonneg_right
        ((P.starProjection - Q.starProjection).le_opNorm v) (norm_nonneg v)
    _ = _ := by ring

end Submodule
