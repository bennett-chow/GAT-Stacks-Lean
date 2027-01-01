/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Frequency and a possible first zero

A comparison for differentiable energies with a moving frequency, and two model
calculations. The differential inequalities are inputs to the comparison.
-/

open Set
open scoped RealInnerProductSpace

namespace RicciFlow.BackwardFrequency

-- BEGIN READER residual_bound
/-- The part of the frequency derivative containing the centered vector. -/
theorem residual_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V F : H) : -2 * ‖V‖ ^ 2 + 2 * ⟪V, F⟫ ≤ ‖F‖ ^ 2 / 2 := by
  have h := real_inner_le_norm V F
  nlinarith [sq_nonneg (2 * ‖V‖ - ‖F‖)]
-- END READER residual_bound

-- BEGIN READER two_modes
/-- Four times the fast mode and once the slow mode in the Dirichlet integral. -/
theorem two_modes {a b : ℝ} (h : 0 < a + b) :
    ((-2 * a - 32 * b) * (a + b) - (a + 4 * b) * (-2 * a - 8 * b)) /
      (a + b) ^ 2 = -18 * (b / (a + b)) * (1 - b / (a + b)) := by
  field_simp
  ring
-- END READER two_modes

-- BEGIN READER frequency_control
/-- The bound is uniform up to the possible first zero, where N may be undefined. -/
theorem frequency_control {N : ℝ → ℝ} {a b C t : ℝ}
    (hc : ContinuousOn N (Ico a b))
    (hd : ∀ s ∈ Ioo a b, DifferentiableAt ℝ N s)
    (hu : ∀ s ∈ Ioo a b, deriv N s ≤ C * (N s + 1))
    (ht : t ∈ Ico a b) :
    N t + 1 ≤ Real.exp (C * (t - a)) * (N a + 1) := by
  let w := fun s : ℝ => Real.exp (-(C * (s - a)))
  have hw (s : ℝ) : HasDerivAt w (w s * (-C)) s := by
    simpa [w] using (((hasDerivAt_id' s).sub_const a).const_mul C).neg.exp
  have hp (s : ℝ) (hs : s ∈ Ioo a b) :=
    (hw s).mul ((hd s hs).hasDerivAt.add_const 1)
  have hanti : AntitoneOn (fun s => w s * (N s + 1)) (Ico a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico a b)
    · exact (show Continuous w by unfold w; fun_prop).continuousOn.mul (hc.add continuousOn_const)
    · rw [interior_Ico]
      exact fun s hs => (hp s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro s hs
      change deriv (w * fun x => N x + 1) s ≤ 0
      rw [(hp s hs).deriv]
      have hws : 0 ≤ w s := (Real.exp_pos _).le
      linarith only [mul_le_mul_of_nonneg_left (hu s hs) hws]
  have h := hanti (left_mem_Ico.mpr (ht.1.trans_lt ht.2)) ht ht.1
  simp only [w, sub_self, mul_zero, inv_one, Real.exp_zero, one_mul, Real.exp_neg] at h
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).mp h
-- END READER frequency_control

-- BEGIN READER no_first_zero
/-- The energy stays positive even at the endpoint. Only interior derivatives enter. -/
theorem no_first_zero {E N : ℝ → ℝ} {a b C : ℝ} (hab : a < b) (hC : 0 ≤ C)
    (hE : ContinuousOn E (Icc a b)) (ha : 0 < E a)
    (hpos : ∀ s ∈ Ioo a b, 0 ≤ E s)
    (he : ∀ s ∈ Ioo a b, DifferentiableAt ℝ E s)
    (hl : ∀ s ∈ Ioo a b, -(C * (N s + 1)) * E s ≤ deriv E s)
    (hc : ContinuousOn N (Ico a b)) (hN : 0 ≤ N a)
    (hd : ∀ s ∈ Ioo a b, DifferentiableAt ℝ N s)
    (hu : ∀ s ∈ Ioo a b, deriv N s ≤ C * (N s + 1)) :
    0 < E b := by
  let K := C * (Real.exp (C * (b - a)) * (N a + 1))
  let w := fun s : ℝ => Real.exp (K * s)
  have hw (s : ℝ) : HasDerivAt w (w s * K) s := by
    simpa [w] using ((hasDerivAt_id' s).const_mul K).exp
  have hp (s : ℝ) (hs : s ∈ Ioo a b) := (hw s).mul (he s hs).hasDerivAt
  have hm : MonotoneOn (fun s => w s * E s) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact (show Continuous w by unfold w; fun_prop).continuousOn.mul hE
    · rw [interior_Icc]
      exact fun s hs => (hp s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      have h1 := frequency_control hc hd hu (show s ∈ Ico a b from ⟨hs.1.le, hs.2⟩)
      have h2 : C * (N s + 1) ≤ K := by
        apply mul_le_mul_of_nonneg_left (h1.trans _) hC
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2.le a) hC)
      have h3 : 0 ≤ K * E s + deriv E s := by
        linarith only [hl s hs, mul_le_mul_of_nonneg_right h2 (hpos s hs)]
      change 0 ≤ deriv (w * E) s
      rw [(hp s hs).deriv, mul_assoc, ← mul_add]
      exact mul_nonneg (Real.exp_pos _).le h3
  have h := hm (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  exact pos_of_mul_pos_right ((mul_pos (Real.exp_pos _) ha).trans_le h) (Real.exp_pos _).le
-- END READER no_first_zero

-- BEGIN READER annulus_scale
/-- Dilate a radius and rescale the curvature bound, with τ = 1 / λ². -/
theorem annulus_scale {r l K : ℝ} (hl : 0 < l) :
    l ^ 2 * (K / (l * r) ^ 2) = K / r ^ 2 ∧ l ^ 2 * (1 / l ^ 2) = 1 := by
  rw [mul_pow, div_mul_eq_div_div, ← mul_div_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 hl.ne')]
  exact ⟨rfl, mul_one_div_cancel (pow_ne_zero 2 hl.ne')⟩
-- END READER annulus_scale

end RicciFlow.BackwardFrequency
