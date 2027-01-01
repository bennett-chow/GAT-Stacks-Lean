/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Calculations for invariant metrics on an affine fibration

The geometric inputs, including the existence of the local affine charts
and the metric estimates on the paths used for the marking, are separate.
-/

namespace RicciFlow.InvariantTranslations

/-- A map commuting with all left translations is a right translation. -/
theorem right_translation {G : Type*} [Group G] (f : G → G)
    (h : ∀ a x, f (a * x) = a * f x) (x : G) : f x = x * f 1 := by
  simpa only [mul_one] using h x 1

/-- A right translation commutes with a given affine map exactly when
its translating parameter is fixed by the linear part. -/
theorem affine_centralizer {G : Type*} [Group G] (A : G → G)
    (hm : ∀ x y, A (x * y) = A x * A y) (a b : G) :
    (∀ x, a * A (x * b) = a * A x * b) ↔ A b = b := by
  constructor
  · intro h
    have h₁ := h 1
    rw [hm, mul_assoc a (A 1) b] at h₁
    exact mul_left_cancel (mul_left_cancel h₁)
  · intro h x
    rw [hm, h, mul_assoc]

/-- Coordinates on the two sides of a slit are in the same open strip
after applying the glide identification to the translated point. -/
theorem slit_crossing (s : ℝ) (hs : 0 < s) (hs' : s < 1 / 2) :
    (0 < 1 - s / 2 ∧ 1 - s / 2 < 1) ∧ (0 < s / 2 ∧ s / 2 < 1) ∧
    1 - s / 2 + s - 1 = s / 2 := by
  constructor
  · constructor <;> linarith
  · constructor
    · constructor <;> linarith
    · ring

/-- A fixed positive multiple of the reciprocal scale cannot stay below
a fixed positive bound for all small positive scales. -/
theorem cone_loss (r K C : ℝ) (hr : 0 < r) (hk : 0 < K) (hc : 0 < C) :
    ∃ l : ℝ, 0 < l ∧ l < r ∧ C * (K * l) < 1 := by
  let l := min (r / 2) (1 / (2 * (C * K)))
  have hp := mul_pos hc hk
  have hq : 0 < 2 * (C * K) := mul_pos (by norm_num) hp
  refine ⟨l, lt_min (half_pos hr) (div_pos one_pos hq), ?_, ?_⟩
  · exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  · have h : l ≤ 1 / (2 * (C * K)) := min_le_right _ _
    have h₁ := (le_div_iff₀ hq).mp h
    nlinarith

/-- A lower bound for a linear map perturbed from a positive scalar.
The reverse triangle estimate and the error bound are given explicitly. -/
theorem marked_basis (K d v w e : ℝ) (hk : 0 < K) (hd : 0 < d) (hv : 0 ≤ v)
    (h₁ : K * d * v ≤ w + e) (h₂ : e ≤ K * d * v / 4) :
    K * d * v / 2 ≤ w := by
  linarith [mul_nonneg (mul_pos hk hd).le hv]

/-- Multiplying by the inverse of the initial matrix loses exactly
the diameter factor in a bound for the columns. -/
theorem matrix_loss (d C K M I : ℝ) (hd : 0 < d) (hm : 0 ≤ M)
    (hi : 0 ≤ I) (hM : M ≤ C * d) (hI : I * d ≤ K) : M * I ≤ C * K := by
  have hc : 0 ≤ C := by
    apply nonneg_of_mul_nonneg_left (hm.trans hM) hd
  nlinarith [mul_le_mul_of_nonneg_right hM hi, mul_le_mul_of_nonneg_left hI hc]

/-- Two representatives of a right coset give the same value of a
deck-invariant observation of the translated point. -/
theorem right_coset {G X Y : Type*} [Group G] (T : G → X → X)
    (action : ∀ a b x, T (a * b) x = T a (T b x)) (f : X → Y) (l a : G)
    (invariant : ∀ x, f (T l x) = f x) (x : X) :
    f (T (l * a) x) = f (T a x) := by
  rw [action, invariant]

/-- A single-parameter translation has constant parameter in its own
moving frame, since it commutes with the rest of that subgroup. -/
theorem one_parameter {G : Type*} [Group G] (u : ℝ → G)
    (h : ∀ a b, u (a + b) = u a * u b) (s t : ℝ) :
    (u s)⁻¹ * (u t * u s) = u t := by
  rw [← h, add_comm, h, inv_mul_cancel_left]

/-- Changing length units in the metric error restores the stated
power of the scale after multiplication by one more length. -/
theorem metric_units (e d l C : ℝ) (i : ℕ) (hl : 0 < l) (h : l ^ i * e ≤ C * (d / l)) :
    l ^ (i + 1) * e ≤ C * d := by
  have hh := mul_le_mul_of_nonneg_right h hl.le
  rw [mul_assoc C, div_mul_cancel₀ d hl.ne'] at hh
  rw [pow_succ]
  linarith

/-- The two vertical weights do not introduce a negative power in
a component lying at or below the bracket level. -/
theorem layer_cost (i j k : ℕ) (h : i + j ≤ k) (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) :
    s ^ k / (s ^ i * s ^ j) ≤ 1 := by
  rw [← pow_add, div_le_iff₀ (pow_pos hs _), one_mul]
  exact pow_le_pow_of_le_one hs.le hs' h

/-- The common comparison metric converts a controlled contraction
of a short loop into a homotopy inside the exponential lifting budget. -/
theorem loop_budget (r D b L L₁ L₂ L₃ : ℝ) (hd : 0 ≤ D) (h : 16 * D ^ 2 * r < b / 2)
    (h₀ : L ≤ 4 * r) (h₁ : L₁ ≤ D * L) (h₂ : L₂ ≤ 4 * L₁) (h₃ : L₃ ≤ D * L₂) :
    L₃ < b / 2 := by
  have h₄ : L₂ ≤ 16 * D * r := by linarith [mul_le_mul_of_nonneg_left h₀ hd]
  linarith [mul_le_mul_of_nonneg_left h₄ hd]

end RicciFlow.InvariantTranslations
