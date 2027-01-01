/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Calculations for local nilpotent symmetry and smoothing

The Heisenberg length comparison uses the integrated speed and area bounds.
The statements about short motions use a subadditive symmetric displacement.
The final calculations are scalar identities used in the flow estimates.
The geometric hypotheses and the construction of the structures are treated
in the written chapter.
-/

namespace RicciFlow.NilpotentCharts

/-- Horizontal and vertical accumulated lengths cannot realize a unit central
turn for cost at most c unless there is no horizontal motion.
The last hypothesis is the area inequality with denominators cleared. -/
theorem central_turn (a c L H V : ℝ) (hc : 0 < c) (hs : 2 * c * c < a * a)
    (hL : L ≤ c) (hl : 0 ≤ L)
    (hcost : H ^ 2 + V ^ 2 ≤ L ^ 2)
    (harea : a * a * (c - V) ≤ c * H ^ 2) :
    L = c ∧ H = 0 := by
  have hvL : V ≤ L := by nlinarith [sq_nonneg H]
  have hvC : V ≤ c := hvL.trans hL
  have hbound : H ^ 2 ≤ 2 * c * (c - V) := by
    nlinarith [sq_nonneg (c - V)]
  have he : V = c := by
    by_contra hn
    have ht := mul_lt_mul_of_pos_right hs (sub_pos.mpr (lt_of_le_of_ne hvC hn))
    nlinarith [mul_le_mul_of_nonneg_left hbound hc.le]
  have e : L = c := by linarith
  exact ⟨e, by nlinarith [sq_nonneg (H - 1), sq_nonneg (H + 1)]⟩

/-- Evaluating a left invariant one-form after a Heisenberg translation. -/
theorem invariant_form (a x dy dz : ℝ) :
    dz + a * dy - (a + x) * dy = dz - x * dy := by
  ring

/-- The bracket coefficient in the scaled frame is unchanged by a simultaneous
horizontal dilation and the corresponding quadratic central dilation. -/
theorem dilation (a c r : ℝ) (hr : r ≠ 0) :
    (r ^ 2 * c) / (r * a) ^ 2 = c / a ^ 2 := by
  rw [mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hr)]

/-- Two moving points account for the displacement of a conjugate. -/
theorem conjugate_cost {G : Type*} [Group G] (b : G → ℝ)
    (hprod : ∀ u v, b (u * v) ≤ b u + b v) (hinv : ∀ u, b u⁻¹ = b u)
    (x y : G) : b (x * y * x⁻¹) ≤ 2 * b x + b y := by
  linarith [hprod (x * y) x⁻¹, hprod x y, hinv x]

/-- If two representatives are near the origin, an element carrying one to
the other is a short motion. -/
theorem identify_cost {G : Type*} [Group G] (b : G → ℝ)
    (hprod : ∀ u v, b (u * v) ≤ b u + b v) (hinv : ∀ u, b u⁻¹ = b u)
    (x y z : G) (r : ℝ) (hx : b x < r) (hy : b y < r)
    (hz : z * x = y) : b z < 2 * r := by
  have h := hprod y x⁻¹
  rw [← hz, mul_inv_cancel_right, hinv, hz] at h
  linarith

/-- Two short representatives in one patch have a short relative displacement
when the number of representatives exceeds the number of patches. -/
theorem repeated_patch {G ι κ : Type*} [Group G] [Fintype ι] [Fintype κ]
    (b : G → ℝ) (hprod : ∀ u v, b (u * v) ≤ b u + b v) (hinv : ∀ u, b u⁻¹ = b u)
    (r : ℝ) (u : ι → G) (hc : ∀ i, b (u i) ≤ r) (patch : ι → κ)
    (h : Fintype.card κ < Fintype.card ι) :
    ∃ i j, i ≠ j ∧ patch i = patch j ∧ b ((u i)⁻¹ * u j) ≤ 2 * r := by
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt patch h
  exact ⟨i, j, hij, he, by linarith [hprod (u i)⁻¹ (u j), hinv (u i), hc i, hc j]⟩

/-- Any strictly increasing string of dimensions uses up at least one dimension
at each step. This is the gap in the list of logarithmic subalgebras. -/
theorem stable_step (d : ℕ) (f : ℕ → ℕ)
    (h : ∀ i, i ≤ d → f i ≤ f (i + 1)) (hmax : f (d + 1) ≤ d) :
    ∃ i ≤ d, f i = f (i + 1) := by
  by_contra hn
  have inc : ∀ i ≤ d + 1, i ≤ f i := by
    intro i
    induction i with
    | zero => exact fun _ => Nat.zero_le _
    | succ i ih =>
      intro hi
      have hle : i ≤ d := by omega
      have hne : f i ≠ f (i + 1) := fun e => hn ⟨i, hle, e⟩
      have h₁ := h i hle
      have h₂ := ih (by omega)
      omega
  exact (Nat.not_succ_le_self d) ((inc (d + 1) le_rfl).trans hmax)

/-- In the mixed torus test at least one of two lengths lies below the threshold. -/
theorem switch_cost (x y δ : ℝ) (hd : 0 < δ) (hp : x * y < δ ^ 2) :
    x < δ ∨ y < δ := by
  by_contra hn
  have hx : δ ≤ x := le_of_not_gt (fun h => hn (.inl h))
  have hy : δ ≤ y := le_of_not_gt (fun h => hn (.inr h))
  nlinarith [mul_le_mul hx hy hd.le (hd.le.trans hx)]

/-- The budget left over after the two cutoff cross terms and the flux term. -/
theorem flux_error (x u y : ℝ) :
    -2 * (x + 2 * y) * (x + u) ≤ -x^2 + u^2 + 4 * y^2 := by
  nlinarith [sq_nonneg (x + u + 2 * y)]

/-- Control initial speed from the endpoint length given a Jacobi error bound. -/
theorem jacobi_lower (u w e : ℝ) (hw : 0 ≤ w) (he : e ≤ w / 199)
    (h : w - u ≤ e) : w ≤ 2 * u := by
  linarith

/-- The exact cancellation used when differentiating a normalized average.
The entries may be components of a tensor in a fixed frame. -/
theorem weight_cancellation {ι : Type*} (s : Finset ι) (w dw h dh : ι → ℝ)
    (m dm : ℝ)
    (he : (∑ i ∈ s, dw i) * m + (∑ i ∈ s, w i) * dm =
      ∑ i ∈ s, (dw i * h i + w i * dh i)) :
    (∑ i ∈ s, w i) * dm = ∑ i ∈ s, (w i * dh i + dw i * (h i - m)) := by
  rw [Finset.sum_mul, Finset.sum_add_distrib] at he
  simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith

end RicciFlow.NilpotentCharts
