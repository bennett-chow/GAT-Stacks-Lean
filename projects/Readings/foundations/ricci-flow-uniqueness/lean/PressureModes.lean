/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The highest frequency of a pressure coefficient

Use an injective real linear ordering of the frequency lattice. At order n
the last possible frequency is n * p + q, with p and q the two largest
frequencies at the start. This file proves the discrete obstruction, given
the convolution identity and the growth of its kernel on the indicated pairs.
-/

noncomputable section

namespace RicciFlow.PressureModes

/-- A contribution with one of the two time orders and one frequency specified. -/
def entry (a : ℕ → ℝ → ℂ) (K : ℝ → ℝ → ℝ) (n : ℕ) (x : ℝ) (b : ℕ × ℝ) : ℂ :=
  (K b.2 (x - b.2) : ℂ) * a b.1 b.2 * a (n - b.1) (x - b.2)

/-- Finite lists may include extra zero terms. In the application one can take
all sums of i + 1 initial frequencies at level i for each i ≤ n. -/
structure Rule (a : ℕ → ℝ → ℂ) (K : ℝ → ℝ → ℝ)
    (T : ℕ → Finset (ℕ × ℝ)) (p q : ℝ) : Prop where
  lt : q < p
  initial : ∀ x, a 0 x ≠ 0 → x ≤ q ∨ x = p
  diag : K p p = 0
  symm : ∀ x y, K x y = K y x
  valid : ∀ n b, b ∈ T n → b.1 ≤ n
  left : ∀ n, (0, p) ∈ T n
  right : ∀ n, (n, n * p + q) ∈ T n
  equation : ∀ n x, ((n + 1 : ℕ) : ℂ) * a (n + 1) x =
    ∑ b ∈ T n, entry a K n x b

variable {a : ℕ → ℝ → ℂ} {K : ℝ → ℝ → ℝ} {T : ℕ → Finset (ℕ × ℝ)} {p q : ℝ}

/-- The exceptional frequency p can only occur outside the bound at order zero. -/
def Below (p q : ℝ) (n : ℕ) (x : ℝ) : Prop :=
  x ≤ n * p + q ∨ (n = 0 ∧ x = p)

-- BEGIN READER upper_pair
/-- Above or on the proposed boundary only the two extreme pairs can contribute. -/
theorem upper_pair (h : Rule a K T p q) {n : ℕ}
    (prev : ∀ i ≤ n, ∀ y, a i y ≠ 0 → Below p q i y)
    {x : ℝ} (hx : n * p + q + p ≤ x) {b : ℕ × ℝ} (hb : b ∈ T n)
    (hn : entry a K n x b ≠ 0) :
    x = n * p + q + p ∧ (b = (0, p) ∨ b = (n, n * p + q)) := by
  obtain ⟨i, y⟩ := b
  change (K y (x - y) : ℂ) * a i y * a (n - i) (x - y) ≠ 0 at hn
  have hi : i ≤ n := h.valid n (i, y) hb
  have hs : ((n - i : ℕ) : ℝ) = n - (i : ℝ) := Nat.cast_sub hi
  have hu : a i y ≠ 0 := by
    intro u
    simp [u] at hn
  have hv : a (n - i) (x - y) ≠ 0 := by
    intro v
    simp [v] at hn
  rcases prev i hi y hu with h₁ | ⟨rfl, rfl⟩
  · rcases prev (n - i) (Nat.sub_le _ _) (x - y) hv with h₂ | ⟨hz, hy⟩
    · rw [hs] at h₂
      linarith only [h₁, h₂, hx, h.lt]
    · have heq : n = i := le_antisymm (Nat.sub_eq_zero_iff_le.mp hz) hi
      subst i
      have eq : x = n * p + q + p := by linarith only [h₁, hy, hx]
      exact ⟨eq, Or.inr (Prod.ext rfl (by dsimp; linarith only [eq, hy]))⟩
  · rcases prev (n - 0) (Nat.sub_le _ _) (x - y) hv with h₂ | ⟨_, hy⟩
    · rw [Nat.sub_zero] at h₂
      exact ⟨by linarith only [h₂, hx], Or.inl rfl⟩
    · rw [hy, h.diag] at hn
      simp at hn
-- END READER upper_pair

-- BEGIN READER support_bound
/-- The upper bound for every nonzero coefficient. -/
theorem support_bound (h : Rule a K T p q) (m : ℕ) (x : ℝ) (hn : a m x ≠ 0) :
    Below p q m x := by
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    cases m with
    | zero =>
      rcases h.initial x hn with hx | hx
      · exact Or.inl (by simpa using hx)
      · exact Or.inr ⟨rfl, hx⟩
    | succ n =>
      left
      rw [Nat.cast_succ, add_mul, one_mul]
      by_contra! hx
      have H : (∑ b ∈ T n, entry a K n x b) = 0 := by
        apply Finset.sum_eq_zero
        intro b hb
        by_contra he
        have heq := (upper_pair h
          (fun i hi => ih i (Nat.lt_succ_of_le hi)) (by linarith only [hx] : n * p + q + p ≤ x)
          hb he).1
        linarith only [hx, heq]
      rw [← h.equation] at H
      exact (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) hn) H
-- END READER support_bound

-- BEGIN READER edge_coefficient
/-- The two surviving contributions have the same phase, even for complex data. -/
theorem edge_coefficient (h : Rule a K T p q) (n : ℕ) :
    ((n + 1 : ℕ) : ℂ) * a (n + 1) ((n + 1 : ℕ) * p + q) =
      (2 : ℂ) * K p (n * p + q) * a 0 p * a n (n * p + q) := by
  classical
  let u : ℕ × ℝ := (0, p)
  let v : ℕ × ℝ := (n, n * p + q)
  let x : ℝ := n * p + q + p
  have ne : u ≠ v := by
    intro H
    have ht : 0 = n := congrArg Prod.fst H
    have hs : p = n * p + q := congrArg Prod.snd H
    rw [← ht, Nat.cast_zero, zero_mul, zero_add] at hs
    exact h.lt.ne hs.symm
  have sub : ({u, v} : Finset (ℕ × ℝ)) ⊆ T n := by
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact h.left n
    · exact h.right n
  have eql : ((n + 1 : ℕ) : ℝ) * p + q = x := by
    dsimp [x]
    push_cast
    ring
  rw [h.equation, eql]
  have eq : (∑ b ∈ ({u, v} : Finset (ℕ × ℝ)), entry a K n x b) =
      ∑ b ∈ T n, entry a K n x b := by
    apply Finset.sum_subset sub
    intro b hb hnot
    by_contra he
    have pair := (upper_pair h (fun i _ => support_bound h i) (le_refl x) hb he).2
    exact hnot (by simpa only [Finset.mem_insert, Finset.mem_singleton] using pair)
  rw [← eq, Finset.sum_pair ne]
  have hu : x - p = n * p + q := by dsimp [x]; ring
  have hv : x - (n * p + q) = p := by dsimp [x]; ring
  simp only [u, v, entry, hu, hv, Nat.sub_zero, Nat.sub_self]
  rw [h.symm (n * p + q) p]
  ring
-- END READER edge_coefficient

-- BEGIN READER escapes
/-- An eventually large ratio rules out any fixed geometric upper bound. -/
theorem escapes (u : ℕ → ℝ) (h₀ : 0 < u 0) {c : ℝ} (hc : 0 < c)
    (step : ∀ n : ℕ, c * (n + 1 : ℝ) * u n ≤ u (n + 1))
    {A B : ℝ} (hB : 0 < B) : ∃ n : ℕ, A * B ^ n < u n := by
  have pos (n : ℕ) : 0 < u n := by
    induction n with
    | zero => exact h₀
    | succ n ih => exact lt_of_lt_of_le (by positivity) (step n)
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * B / c)
  have lim : 2 * B < k * c := (div_lt_iff₀ hc).mp hk
  have grow (m : ℕ) : 2 ^ m * B ^ m * u k ≤ u (k + m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hl : 2 * B ≤ c * ((↑(k + m) : ℝ) + 1) := by
        rw [Nat.cast_add]
        have hp := mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) m)
        linarith only [lim, hp, hc]
      calc
        _ = 2 * B * (2 ^ m * B ^ m * u k) := by ring
        _ ≤ 2 * B * u (k + m) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ ≤ c * ((↑(k + m) : ℝ) + 1) * u (k + m) :=
          mul_le_mul_of_nonneg_right hl (pos _).le
        _ ≤ u (k + m.succ) := step (k + m)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (A * B ^ k / u k) (by norm_num : (1 : ℝ) < 2)
  have hx := (div_lt_iff₀ (pos k)).mp hm
  refine ⟨k + m, lt_of_lt_of_le ?_ (grow m)⟩
  rw [pow_add]
  calc
    _ = A * B ^ k * B ^ m := by ring
    _ < 2 ^ m * u k * B ^ m := mul_lt_mul_of_pos_right hx (by positivity)
    _ = _ := by ring
-- END READER escapes

-- BEGIN READER obstruction
/-- With a quadratic lower bound along the outer chain of pairs there
are coefficients larger in norm than any proposed exponential envelope. -/
theorem obstruction (h : Rule a K T p q) (hp : a 0 p ≠ 0) (hq : a 0 q ≠ 0)
    {d : ℝ} (hd : 0 < d) (hK : ∀ n : ℕ, d * (n + 1 : ℝ) ^ 2 ≤ K p (n * p + q))
    {A B : ℝ} (hB : 0 < B) :
    ∃ n : ℕ, A * B ^ n < ‖a n (n * p + q)‖ := by
  let u (n : ℕ) := ‖a n (n * p + q)‖
  have h₀ : 0 < u 0 := by simpa [u] using norm_pos_iff.mpr hq
  have hc : 0 < 2 * d * ‖a 0 p‖ := mul_pos (by positivity) (norm_pos_iff.mpr hp)
  refine escapes u h₀ hc ?_ hB
  intro n
  have hkn : 0 ≤ K p (n * p + q) := le_trans (by positivity) (hK n)
  have e := congrArg norm (edge_coefficient h n)
  rw [norm_mul, Complex.norm_natCast, Nat.cast_add, Nat.cast_one, norm_mul, norm_mul, norm_mul,
    Complex.norm_of_nonneg hkn] at e
  have ht : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [ht] at e
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n : ℝ) + 1)
  unfold u
  rw [Nat.cast_add, Nat.cast_one, e]
  calc
    _ = 2 * (d * (n + 1 : ℝ) ^ 2) * ‖a 0 p‖ * ‖a n (n * p + q)‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK n) (by positivity))
        (norm_nonneg _)) (norm_nonneg _)
-- END READER obstruction

end RicciFlow.PressureModes

end
