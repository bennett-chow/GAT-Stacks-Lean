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

/-! # Volume, short words and changes of projection

These are discrete or numerical steps in the appendix and screw arguments. The manifold
constructions, volume comparison and estimates for the maps are separate.
-/

namespace RicciFlow.NilpotentVolume

/-- Write an integer as a string of digits with the indicated length. -/
theorem digit_expansion (L : ℕ) (pos : 0 < L) (j m : ℕ) (small : m < L ^ j) :
    ∃ a : ℕ → ℕ, (∀ i, a i < L) ∧ m = ∑ i ∈ Finset.range j, a i * L ^ i := by
  induction j generalizing m with
  | zero =>
    rw [pow_zero] at small
    exact ⟨fun _ => 0, fun _ => pos,
      by simpa using Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ small)⟩
  | succ j ih =>
    have q : m / L < L ^ j := (Nat.div_lt_iff_lt_mul pos).2 (by rwa [pow_succ] at small)
    obtain ⟨a, ha, eq⟩ := ih (m / L) q
    refine ⟨fun i => Nat.casesOn i (m % L) a, ?_, ?_⟩
    · intro i
      cases i with
      | zero => exact Nat.mod_lt m pos
      | succ i => exact ha i
    rw [Finset.sum_range_succ', pow_zero, mul_one]
    have key := Nat.mod_add_div m L
    rw [eq, Finset.mul_sum] at key
    conv_lhs => rw [← key, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change L * (a i * L ^ i) = a i * L ^ (i + 1)
    rw [pow_succ]
    ring

/-- The cost of one bracket word when its two entries have the given lengths. -/
theorem bracket_cost (L a b c : ℕ) (ha : a ≤ L) (hb : b ≤ c * L) :
    a + b + a + b ≤ 2 * (1 + c) * L := by
  have h := Nat.add_le_add ha hb
  calc
    _ = (a + b) + (a + b) := by ring
    _ ≤ (L + c * L) + (L + c * L) := Nat.add_le_add h h
    _ = _ := by ring

/-- Project to the current layer and cancel the actual word already read. -/
theorem read_layer {G A V : Type*} [Group G] (p : G → V) (w : A → G)
    (sep : Function.Injective (p ∘ w)) (i j : A) (x y : G)
    (hx : p (w i * x) = p (w i)) (hy : p (w j * y) = p (w j))
    (eq : w i * x = w j * y) : i = j ∧ x = y := by
  have e : i = j := sep (hx.symm.trans ((congrArg p eq).trans hy))
  subst j
  exact ⟨rfl, mul_left_cancel eq⟩

/-- The number of choices in successive layers with the indicated ranks. -/
theorem layer_count (L : ℕ) (s : Finset ℕ) (r : ℕ → ℕ) :
    ∏ j ∈ s, (L ^ j) ^ r j = L ^ (∑ j ∈ s, j * r j) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ => (pow_mul L i (r i)).symm

/-- A telescoping calculation for the dimensions of successive quotients. -/
theorem degree_sum (b : ℕ → ℤ) (c : ℕ) :
    (∑ j ∈ Finset.range c, (j + 1 : ℤ) * (b j - b (j + 1))) =
      (∑ j ∈ Finset.range c, b j) - c * b c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

/-- Divide an upper volume bound by a count of distinct lifts. -/
theorem lifted_volume (V A D C : ℝ) (d : ℕ) (pos : 0 < D) (hv : 0 ≤ V)
    (count : 1 ≤ D ^ d * A) (bound : A * V ≤ C) :
    V ≤ C * D ^ d := by
  calc
    V = 1 * V := (one_mul V).symm
    _ ≤ (D ^ d * A) * V := mul_le_mul_of_nonneg_right count hv
    _ = (A * V) * D ^ d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right bound (pow_nonneg pos.le d)

/-- The decay needed to absorb a scale dependent comparison factor. -/
theorem absorb_factor (C δ ε : ℝ) (d : ℕ) (hd : 1 ≤ d)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (h : C * δ ≤ ε) (small : δ ≤ ε) :
    C * δ ^ d ≤ ε ^ d := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hd
  rw [hm, add_comm 1 m, pow_succ, pow_succ, mul_left_comm, mul_comm (δ ^ m), mul_comm (ε ^ m)]
  exact mul_le_mul h (pow_le_pow_left₀ hδ small m) (pow_nonneg hδ m) hε

/-- The abelian criterion after cancelling the common volume scale. -/
theorem degree_gap (c C ε V : ℝ) (r d : ℕ) (hc : 0 ≤ C) (he : 0 < ε)
    (hs : ε ≤ 1) (tol : C * ε < c) (lo : c * ε ^ r ≤ V) (hi : V ≤ C * ε ^ d) :
    d ≤ r := by
  by_contra h
  have lt : r + 1 ≤ d := Nat.lt_of_not_ge h
  have cmp := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he.le hs lt) hc
  have strict := mul_lt_mul_of_pos_right tol (pow_pos he r)
  rw [pow_succ] at cmp
  linarith

/-- A scaled product with rank four and a nonzero bracket. -/
theorem rotation_volume (C c ε : ℝ) (he : 0 < ε) (small : C * ε < c) :
    C * ε ^ 5 < c * ε ^ 4 := by
  have h := mul_lt_mul_of_pos_right small (pow_pos he 4)
  linarith

/-- Weights of a possible bracket coefficient in a decreasing filtration. -/
theorem filtered_bracket (ε : ℝ) (he : 0 < ε) (hs : ε ≤ 1)
    (i j k : ℕ) (depth : i + j ≤ k) :
    ε ^ k / (ε ^ i * ε ^ j) ≤ 1 := by
  rw [← pow_add, div_le_iff₀ (pow_pos he (i + j)), one_mul]
  exact pow_le_pow_of_le_one he.le hs depth

/-- The screw generator on a cyclic quotient of degree one modulo the order. -/
theorem coprime_turn {G : Type*} [Group G] (γ : G) (m a : ℕ)
    (loop : γ ^ (m * a + 1) = 1) : γ = ((γ ^ m) ^ a)⁻¹ := by
  rw [pow_succ, pow_mul] at loop
  exact eq_inv_of_mul_eq_one_right loop

/-- The degree and the turn order give a necessary divisibility. -/
theorem residual_order (m L j d : ℕ) (closed : m ∣ d + j * L) : Nat.gcd m L ∣ d := by
  have one := dvd_trans (Nat.gcd_dvd_left m L) closed
  have two := dvd_mul_of_dvd_right (Nat.gcd_dvd_right m L) j
  exact (Nat.dvd_add_iff_left two).mpr one

/-- A linear term and a quadratic error cannot both vanish at all small radii. -/
theorem linear_term (a b r K : ℝ) (pos : 0 < r)
    (leading : b ≤ a * r + K * r ^ 2) (rest : -(K * r ^ 2) ≤ b) :
    -(2 * K * r) ≤ a := by
  apply le_of_mul_le_mul_right _ pos
  linarith

/-- A normal displacement can have a large derivative at the edge of its support. -/
theorem edge_loss (C ε η B : ℝ) (he : 0 < ε) (hs : C * η < 1)
    (pos : 0 < η) (rise : ε ≤ B * η) : C * ε < B := by
  apply lt_of_mul_lt_mul_right _ pos.le
  linarith [mul_lt_mul_of_pos_right hs he]

/-- A displacement estimate for an approximate right inverse. -/
theorem solve_size (v e q : ℝ) (err : |q| ≤ |v| / 2) (sol : v + q = e) :
    |v| ≤ 2 * |e| := by
  have h := abs_add_le e (-q)
  rw [abs_neg, ← sub_eq_add_neg, ← sol, add_sub_cancel_right, sol] at h
  linarith

/-- Transport of the equation along a family of bijections. -/
theorem change_map {X Y : Type*} (f g : X → Y) (ψ : X ≃ X) (x : X)
    (eq : ∀ z, g (ψ z) = f z) : g x = f (ψ.symm x) := by
  simpa only [Equiv.apply_symm_apply] using eq (ψ.symm x)

/-- If two adjusted lifts commute with both corrections, a nonzero first
correction in the first direction forces the adjusted horizontal lift to vanish. -/
theorem kernel_area (d e a b c f : ℤ) (ha : a ≠ 0) (he : e ≠ 0)
    (cross : a * (e + f) - b * c = 0)
    (first : (d + a) * b - b * a = 0)
    (second : (d + a) * f - b * c = 0) :
    a = -d ∧ b = 0 := by
  have hdet : a * f - b * c ≠ 0 := by
    intro h
    exact mul_ne_zero ha he (by linarith)
  have hp : (d + a) * (a * f - b * c) = 0 := by
    calc
      _ = a * ((d + a) * f - b * c) - c * ((d + a) * b - b * a) := by ring
      _ = 0 := by rw [second, first]; ring
  have hx := (mul_eq_zero.mp hp).resolve_right hdet
  have hb : b * a = 0 := by rw [hx, zero_mul] at first; linarith
  exact ⟨by linarith, (mul_eq_zero.mp hb).resolve_right ha⟩

/-- An abstract kernel test. A horizontal correction in K produces a central
return in C by commuting with the second generator. The listed lift relations
then produce a nontrivial central return shorter than the assumed threshold. -/
theorem forced_return (K : ℤ → ℤ → Prop) (C : ℤ → Prop)
    (normal : ∀ i j, K i j → C i)
    (m d e a b c f : ℤ) (hd : 0 < d) (small : d < m) (he : 0 < e)
    (correction : K a b) (turn : m ∣ d + a)
    (cross : a * (e + f) - b * c = 0)
    (first : (d + a) * b - b * a = 0)
    (second : (d + a) * f - b * c = 0) :
    ∃ n : ℤ, 0 < n ∧ n < m ∧ C (-n) := by
  have ha : a ≠ 0 := by
    intro h
    rw [h, add_zero] at turn
    exact (not_le_of_gt small) (Int.le_of_dvd hd turn)
  have hx := (kernel_area d e a b c f ha he.ne' cross first second).1
  exact ⟨d, hd, small, hx ▸ normal a b correction⟩

end RicciFlow.NilpotentVolume
