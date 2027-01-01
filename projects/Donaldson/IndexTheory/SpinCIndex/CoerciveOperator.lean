import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Coercive operators on real or complex Hilbert spaces

A bounded operator with a strictly positive lower bound on the real part of its
quadratic form is a continuous linear equivalence. This is the operator form of
Lax--Milgram over either `ℝ` or `ℂ`; symmetry is not needed. For the spinor form
resolvent it will be applied to `i† i + D† D` on the Hilbert form domain.

These are abstract Hilbert-space results, not a construction of geometric H¹
spinors or a claim that the geometric elliptic estimate has been proved.
-/

noncomputable section

open RCLike InnerProductSpace
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]

/-- A coercive quadratic-form bound gives the corresponding operator lower bound. -/
theorem norm_lower_bound_of_re_inner (T : E →L[𝕜] E) {c : ℝ}
    (h : ∀ x, c * ‖x‖ ^ 2 ≤ re (inner 𝕜 (T x) x)) (x : E) :
    c * ‖x‖ ≤ ‖T x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hx)).mp
    calc
      c * ‖x‖ * ‖x‖ = c * ‖x‖ ^ 2 := by ring
      _ ≤ re (inner 𝕜 (T x) x) := h x
      _ ≤ ‖T x‖ * ‖x‖ := re_inner_le_norm _ _

variable [CompleteSpace E]

/-- Coercivity of the real part implies bijectivity over the original scalar field. -/
theorem bijective_of_re_inner_coercive (T : E →L[𝕜] E)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ^ 2 ≤ re (inner 𝕜 (T x) x)) :
    Function.Bijective T := by
  obtain ⟨c, hc, hbound⟩ := h
  rw [← isUnit_iff_bijective]
  apply T.isUnit_of_forall_le_norm_inner_map (c := ⟨c, hc.le⟩) hc
  intro x
  change ‖x‖ ^ 2 * c ≤ _
  rw [mul_comm]
  exact (hbound x).trans (re_le_norm _)

/-- The continuous linear equivalence whose forward operator is the coercive map. -/
def equivOfReInnerCoercive (T : E →L[𝕜] E)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ^ 2 ≤ re (inner 𝕜 (T x) x)) :
    E ≃L[𝕜] E :=
  ContinuousLinearEquiv.ofBijective T
    (LinearMap.ker_eq_bot.mpr (T.bijective_of_re_inner_coercive h).injective)
    (LinearMap.range_eq_top.mpr (T.bijective_of_re_inner_coercive h).surjective)

@[simp]
theorem equivOfReInnerCoercive_apply (T : E →L[𝕜] E)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ^ 2 ≤ re (inner 𝕜 (T x) x)) (x : E) :
    T.equivOfReInnerCoercive h x = T x :=
  rfl

end ContinuousLinearMap
